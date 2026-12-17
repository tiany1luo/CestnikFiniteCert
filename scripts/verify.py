#!/usr/bin/env python3
"""
Resumable, resource-bounded cold verifier for CestnikFiniteCert (`F37CloseAudit`).

Compiles all 1,225 modules in exact topological dependency order (`BUILD_ORDER.txt`)
one module at a time (`-j 1 -s 32768`), enforcing per-module wall timeout (default 89 s)
and memory caps (default 4096 MiB) via Win32 Job Objects on Windows or RLIMIT_AS on POSIX.
After building `F37CloseAudit`, verifies `#print axioms` output contains no `sorryAx`
or unexpected axioms.

Supports `--dry-run` for offline validation without invoking Lean.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple

PACKAGE_ROOT = Path(__file__).resolve().parent.parent
MANIFEST_PATH = PACKAGE_ROOT / "manifests" / "SOURCE_HASHES.json"
EXPECTED_PATH = PACKAGE_ROOT / "manifests" / "EXPECTED_ARTIFACTS.json"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


class ProcessResult:
    def __init__(self, returncode: int, stdout: str, stderr: str, timed_out: bool, elapsed_s: float) -> None:
        self.returncode = returncode
        self.stdout = stdout
        self.stderr = stderr
        self.timed_out = timed_out
        self.elapsed_s = elapsed_s


def _run_posix_bounded(
    cmd: List[str],
    cwd: Path,
    env: Dict[str, str],
    timeout_s: float,
    mem_mib: int,
    stdin_text: Optional[str] = None,
) -> ProcessResult:
    import resource
    import signal

    mem_bytes = mem_mib * 1024 * 1024

    def _limits() -> None:
        resource.setrlimit(resource.RLIMIT_AS, (mem_bytes, mem_bytes))

    t0 = time.monotonic()
    proc = subprocess.Popen(
        cmd,
        cwd=str(cwd),
        env=env,
        stdin=subprocess.PIPE if stdin_text is not None else subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        encoding="utf-8",
        errors="replace",
        start_new_session=True,
        preexec_fn=_limits,
    )
    try:
        stdout, stderr = proc.communicate(input=stdin_text, timeout=timeout_s)
        return ProcessResult(proc.returncode, stdout, stderr, False, time.monotonic() - t0)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        stdout, stderr = proc.communicate()
        return ProcessResult(124, stdout, stderr, True, time.monotonic() - t0)


def run_bounded(
    cmd: List[str],
    cwd: Path,
    env: Dict[str, str],
    timeout_s: float,
    mem_mib: int,
    stdin_text: Optional[str] = None,
) -> ProcessResult:
    if sys.platform == "win32":
        raise RuntimeError("On Windows use scripts/verify_bounded.ps1 for pre-resume Job enforcement.")
    return _run_posix_bounded(cmd, cwd, env, timeout_s, mem_mib, stdin_text=stdin_text)


def parse_axioms_output(text: str, theorem_names: List[str]) -> Dict[str, List[str]]:
    found: Dict[str, List[str]] = {}
    for line in text.splitlines():
        s = line.strip()
        for name in theorem_names:
            prefix = f"'{name}' depends on axioms:"
            if s.startswith(prefix):
                rhs = s[len(prefix) :].strip()
                if rhs.startswith("[") and rhs.endswith("]"):
                    rhs = rhs[1:-1]
                axioms = [a.strip() for a in rhs.split(",") if a.strip()]
                found[name] = axioms
    return found


def build_lean_env(lib_dir: Path, lean_path_extra: Optional[str]) -> Dict[str, str]:
    env = dict(os.environ)
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_GITHASH", "PYTHONPATH", "PYTHONHOME"):
        env.pop(key, None)
    parts = [str(lib_dir)]
    if lean_path_extra:
        parts.append(lean_path_extra)
    env["LEAN_PATH"] = os.pathsep.join(parts)
    return env


def run_dry_plan(
    manifest: dict,
    expected: dict,
    src_dir: Path,
    lib_dir: Path,
    state_path: Path,
    args: argparse.Namespace,
) -> int:
    modules = manifest["modules"]
    done_cache: Dict[str, dict] = {}
    if args.resume and state_path.exists():
        done_cache = json.loads(state_path.read_text(encoding="utf-8")).get("modules", {})

    pending: List[str] = []
    skipped = 0
    for entry in modules:
        mod = entry["module"]
        olean = lib_dir / f"{mod}.olean"
        cached = done_cache.get(mod)
        if (
            args.resume
            and not args.clean
            and olean.exists()
            and cached
            and cached.get("status") == "ok"
            and cached.get("src_sha256") == entry["sha256"]
        ):
            skipped += 1
        else:
            pending.append(mod)

    print(json.dumps({
        "ok": True,
        "mode": "dry-run",
        "total_modules": len(modules),
        "skipped_cached": skipped,
        "to_compile": len(pending),
        "first_five": pending[:5],
        "last_five": pending[-5:],
        "src_dir": str(src_dir),
        "lib_dir": str(lib_dir),
        "jobs": args.jobs,
        "stack_kib": args.stack_kib,
        "max_seconds": args.max_seconds,
        "max_mem_mib": args.max_mem_mib,
        "expected_theorems": [t["name"] for t in expected["theorems"]],
        "note": "Dry-run validated build plan only; Lean kernel was NOT invoked.",
    }, indent=2))
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Cold Lean 4 verifier for CestnikFiniteCert.")
    ap.add_argument("--src-dir", type=Path, default=PACKAGE_ROOT / "build" / "src")
    ap.add_argument("--lib-dir", type=Path, default=PACKAGE_ROOT / ".lake" / "build" / "lib" / "lean")
    ap.add_argument("--state-path", type=Path, default=PACKAGE_ROOT / "build" / "verify_state.json")
    ap.add_argument("--log-path", type=Path, default=PACKAGE_ROOT / "build" / "verify_log.jsonl")
    ap.add_argument("--skip-generate", action="store_true", help="Skip running scripts/generate.py before verifying")
    ap.add_argument("--clean", action="store_true", help="Ignore existing .olean cache and rebuild from scratch")
    ap.add_argument("--no-resume", dest="resume", action="store_false", default=True, help="Recompile every module even if cached")
    ap.add_argument("--with-reject-tests", action="store_true", help="Also compile PilotTests and SeedBatchRejectTests")
    ap.add_argument("--use-lake-env", action="store_true", default=False, help="Invoke Lean via `lake env lean` (default)")
    ap.add_argument("--direct-lean", dest="use_lake_env", action="store_false", help="Invoke `lean` binary directly")
    ap.add_argument("--jobs", type=int, default=1, help="Lean worker threads (-j), default 1")
    ap.add_argument("--stack-kib", type=int, default=32768, help="Lean thread stack size in KiB (-s), default 32768")
    ap.add_argument("--max-seconds", type=float, default=89.0, help="Per-module wall timeout in seconds, default 89")
    ap.add_argument("--max-mem-mib", type=int, default=4096, help="Per-module memory limit in MiB, default 4096")
    ap.add_argument("--start-index", type=int, default=0, help="0-based module index to start from in BUILD_ORDER")
    ap.add_argument("--max-modules", type=int, default=None, help="Compile at most N modules in this invocation")
    ap.add_argument("--dry-run", action="store_true", help="Print verification plan without invoking Lean")
    args = ap.parse_args()

    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    expected = json.loads(EXPECTED_PATH.read_text(encoding="utf-8"))

    if args.dry_run:
        return run_dry_plan(manifest, expected, args.src_dir, args.lib_dir, args.state_path, args)

    if sys.platform == "win32":
        ap.error("On Windows use scripts/verify_bounded.ps1 for pre-resume Job enforcement.")
    if args.jobs != 1 or not (0 < args.max_seconds <= 89) or not (0 < args.max_mem_mib <= 4096):
        ap.error("Use one Lean thread, 0 < timeout <= 89 s, and 0 < memory <= 4096 MiB.")
    if not args.skip_generate:
        gen_cmd = [
            sys.executable,
            str(PACKAGE_ROOT / "scripts" / "generate.py"),
            "--out-dir",
            str(args.src_dir),
        ]
        if args.with_reject_tests:
            gen_cmd.append("--with-tests")
        subprocess.run(gen_cmd, check=True)
    else:
        chk_cmd = [
            sys.executable,
            str(PACKAGE_ROOT / "scripts" / "generate.py"),
            "--check-existing",
            "--out-dir",
            str(args.src_dir),
        ]
        subprocess.run(chk_cmd, check=True)

    args.lib_dir.mkdir(parents=True, exist_ok=True)
    args.state_path.parent.mkdir(parents=True, exist_ok=True)

    state: Dict[str, dict] = {"modules": {}}
    if args.resume and not args.clean and args.state_path.exists():
        state = json.loads(args.state_path.read_text(encoding="utf-8"))
    done_map: Dict[str, dict] = state.setdefault("modules", {})

    base_lean_cmd = ["lake", "env", "lean"] if args.use_lake_env else ["lean"]
    env = build_lean_env(args.lib_dir, lean_path_extra=None)

    modules = manifest["modules"]
    stop_index = len(modules) if args.max_modules is None else min(len(modules), args.start_index + args.max_modules)
    total_wall = 0.0
    compiled = 0
    skipped = 0

    for idx in range(args.start_index, stop_index):
        entry = modules[idx]
        mod = entry["module"]
        lean_file = args.src_dir / f"{mod}.lean"
        olean_file = args.lib_dir / f"{mod}.olean"
        if not lean_file.exists():
            raise FileNotFoundError(f"Missing Lean source {lean_file}")
        if sha256_file(lean_file) != entry["sha256"]:
            raise AssertionError(f"Source SHA-256 tamper detected before compile: {lean_file}")

        cached = done_map.get(mod)
        if (
            args.resume
            and not args.clean
            and olean_file.exists()
            and cached
            and cached.get("status") == "ok"
            and cached.get("src_sha256") == entry["sha256"]
            and sha256_file(olean_file) == cached.get("olean_sha256")
        ):
            skipped += 1
            continue

        cmd = base_lean_cmd + [f"-j{args.jobs}", f"-s{args.stack_kib}", "-o", str(olean_file), str(lean_file)]
        res = run_bounded(cmd, PACKAGE_ROOT, env, args.max_seconds, args.max_mem_mib)
        total_wall += res.elapsed_s
        rec: Dict[str, object] = {
            "index": idx,
            "module": mod,
            "status": "ok" if (not res.timed_out and res.returncode == 0 and olean_file.exists()) else "failed",
            "elapsed_s": round(res.elapsed_s, 3),
            "returncode": res.returncode,
            "timed_out": res.timed_out,
            "src_sha256": entry["sha256"],
            "olean_sha256": sha256_file(olean_file) if olean_file.exists() else None,
        }
        with args.log_path.open("a", encoding="utf-8") as lf:
            lf.write(json.dumps(rec) + "\n")
        if rec["status"] != "ok":
            sys.stderr.write(f"FAILED [{idx + 1}/{len(modules)}] {mod}: rc={res.returncode} timeout={res.timed_out}\n")
            if res.stdout:
                sys.stderr.write(res.stdout + "\n")
            if res.stderr:
                sys.stderr.write(res.stderr + "\n")
            args.state_path.write_text(json.dumps(state, indent=2) + "\n", encoding="utf-8")
            return 1

        done_map[mod] = rec
        compiled += 1
        if compiled % 25 == 0 or mod == "F37CloseAudit":
            args.state_path.write_text(json.dumps(state, indent=2) + "\n", encoding="utf-8")
            print(f"[{idx + 1}/{len(modules)}] ok {mod} ({res.elapsed_s:.2f}s)")

    args.state_path.write_text(json.dumps(state, indent=2) + "\n", encoding="utf-8")

    if stop_index == len(modules):
        # Mandatory independent #print axioms audit via --stdin
        theorem_names = [t["name"] for t in expected["theorems"]]
        probe = "import F37CloseAudit\n" + "\n".join(f"#print axioms {n}" for n in theorem_names) + "\n"
        ax_res = run_bounded(
            base_lean_cmd + [f"-j{args.jobs}", f"-s{args.stack_kib}", "--stdin"],
            PACKAGE_ROOT,
            env,
            args.max_seconds,
            args.max_mem_mib,
            stdin_text=probe,
        )
        if ax_res.timed_out or ax_res.returncode != 0:
            sys.stderr.write(f"Axiom probe failed: rc={ax_res.returncode}\n{ax_res.stdout}\n{ax_res.stderr}\n")
            return 1
        parsed = parse_axioms_output(ax_res.stdout + "\n" + ax_res.stderr, theorem_names)
        for thm_spec in expected["theorems"]:
            name = thm_spec["name"]
            if name not in parsed:
                sys.stderr.write(f"Missing #print axioms line for {name}\n{ax_res.stdout}\n")
                return 1
            deps = parsed[name]
            disallowed = [a for a in deps if a not in thm_spec["allowed_axioms"]]
            if disallowed:
                sys.stderr.write(f"Disallowed axioms on {name}: {disallowed}\n")
                return 1
        print(json.dumps({
            "ok": True,
            "compiled": compiled,
            "skipped_cached": skipped,
            "total_wall_s": round(total_wall, 3),
            "axioms": parsed,
        }, indent=2))

    if args.with_reject_tests:
        for test_mod in ("PilotTests", "SeedBatchRejectTests"):
            tf = args.src_dir / f"{test_mod}.lean"
            if not tf.exists():
                raise FileNotFoundError(f"Missing test source {tf} (re-run generate.py --with-tests)")
            res = run_bounded(
                base_lean_cmd + [f"-j{args.jobs}", f"-s{args.stack_kib}", str(tf)],
                PACKAGE_ROOT,
                env,
                args.max_seconds,
                args.max_mem_mib,
            )
            if res.timed_out or res.returncode != 0:
                sys.stderr.write(f"Reject test {test_mod} failed: {res.stdout}\n{res.stderr}\n")
                return 1
            print(f"TEST_OK {test_mod} ({res.elapsed_s:.2f}s)")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
