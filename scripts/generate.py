#!/usr/bin/env python3
"""
Deterministic certificate source materializer for the Cestnik finite Lean proof.

Assembles all 1,225 Lean modules in dependency order (52 static modules in `src/`
plus 1,173 deterministically generated modules from `generators/`), together with
`cand47_S3.8M_9of9.json`, and verifies every artifact's LF SHA-256 against
`manifests/SOURCE_HASHES.json` without executing Lean.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path
from typing import Dict, Tuple

PACKAGE_ROOT = Path(__file__).resolve().parent.parent
GENERATORS_DIR = PACKAGE_ROOT / "generators"
MANIFEST_PATH = PACKAGE_ROOT / "manifests" / "SOURCE_HASHES.json"
EXPECTED_JSON_SHA256 = "649defe22336d6689302a0df690f7c95b943d3153c75d2c82c7c7c05f6c48a49"
EXPECTED_JSON_BYTES = 1123738


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def load_static_sources(manifest: dict) -> Dict[str, bytes]:
    out: Dict[str, bytes] = {}
    for entry in manifest["modules"]:
        if entry["kind"] != "static":
            continue
        mod = entry["module"]
        path = PACKAGE_ROOT / "src" / f"{mod}.lean"
        raw = path.read_bytes().replace(b"\r\n", b"\n")
        got = sha256_bytes(raw)
        if got != entry["sha256"]:
            raise AssertionError(
                f"Static source SHA-256 mismatch for {mod}: got {got}, expected {entry['sha256']}"
            )
        out[mod] = raw
    return out


def build_all_sources() -> Tuple[dict, Dict[str, bytes], bytes]:
    if str(GENERATORS_DIR) not in sys.path:
        sys.path.insert(0, str(GENERATORS_DIR))

    import emit_seed23  # noqa: E402
    import emit_seed23_batches  # noqa: E402
    import emit_cand47_seed  # noqa: E402
    import emit_cand47_geom  # noqa: E402

    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    sources = load_static_sources(manifest)

    generated_texts: Dict[str, str] = {"Seed23": emit_seed23.render_seed23()}
    generated_texts.update(
        emit_seed23_batches.generate_final_seed23_batches(
            GENERATORS_DIR / "seed23_manifest.json",
            GENERATORS_DIR / "seed_build_plan.tsv",
        )
    )
    generated_texts.update(emit_cand47_seed.generate_final_cand47_seed())
    cgeom_mods, json_bytes = emit_cand47_geom.generate_final_cand47_geom(
        GENERATORS_DIR / "geom_bundles.json"
    )
    generated_texts.update(cgeom_mods)

    json_sha = sha256_bytes(json_bytes)
    if len(json_bytes) != EXPECTED_JSON_BYTES or json_sha != EXPECTED_JSON_SHA256:
        raise AssertionError(
            f"Candidate JSON mismatch: bytes={len(json_bytes)} sha256={json_sha}"
        )

    expected_gen = {m["module"]: m for m in manifest["modules"] if m["kind"] != "static"}
    if set(generated_texts) != set(expected_gen):
        extra = sorted(set(generated_texts) - set(expected_gen))
        missing = sorted(set(expected_gen) - set(generated_texts))
        raise AssertionError(f"Generated module set mismatch: extra={extra[:5]} missing={missing[:5]}")

    for mod, entry in expected_gen.items():
        raw = generated_texts[mod].encode("utf-8")
        if b"\r\n" in raw:
            raise AssertionError(f"Generated module {mod} contains CRLF")
        got = sha256_bytes(raw)
        if got != entry["sha256"] or len(raw) != entry["bytes"]:
            raise AssertionError(
                f"Generated SHA-256/byte mismatch for {mod}: bytes={len(raw)}/{entry['bytes']} sha={got}/{entry['sha256']}"
            )
        sources[mod] = raw

    if len(sources) != manifest["totalModules"]:
        raise AssertionError(f"Module count mismatch: {len(sources)} != {manifest['totalModules']}")
    return manifest, sources, json_bytes


def write_bytes_if_changed(path: Path, raw: bytes) -> str:
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        old = path.read_bytes()
        if old == raw:
            return "unchanged"
    path.write_bytes(raw)
    return "written"


def main() -> None:
    ap = argparse.ArgumentParser(description="Materialize and SHA-256 verify all 1,225 Lean certificate sources.")
    ap.add_argument("--out-dir", type=Path, default=PACKAGE_ROOT / "build" / "src", help="Target directory for .lean sources")
    ap.add_argument("--json-out", type=Path, default=PACKAGE_ROOT / "build" / "data" / "cand47_S3.8M_9of9.json", help="Output path for cand47 JSON")
    ap.add_argument("--verify-only", action="store_true", help="Verify all 1,225 module SHAs and JSON in memory without writing files")
    ap.add_argument("--check-existing", action="store_true", help="Verify that existing files on disk in --out-dir match manifests/SOURCE_HASHES.json")
    ap.add_argument("--with-tests", action="store_true", help="Also copy optional Lean rejection/pilot test modules into --out-dir")
    ap.add_argument("--stdout-jsonl", action="store_true", help="Stream all verified files as JSONL records to stdout")
    args = ap.parse_args()

    manifest, sources, json_bytes = build_all_sources()

    if args.verify_only:
        print(json.dumps({
            "ok": True,
            "mode": "verify-only",
            "total_modules": len(sources),
            "static_modules": manifest["staticModules"],
            "generated_modules": manifest["generatedModules"],
            "cand47_json_sha256": EXPECTED_JSON_SHA256,
        }, indent=2))
        return

    if args.check_existing:
        missing = []
        mismatched = []
        for entry in manifest["modules"]:
            mod = entry["module"]
            p = args.out_dir / f"{mod}.lean"
            if not p.exists():
                missing.append(mod)
                continue
            if sha256_bytes(p.read_bytes()) != entry["sha256"]:
                mismatched.append(mod)
        if not args.json_out.exists() or sha256_bytes(args.json_out.read_bytes()) != EXPECTED_JSON_SHA256:
            mismatched.append("cand47_S3.8M_9of9.json")
        if missing or mismatched:
            raise SystemExit(json.dumps({"ok": False, "missing": missing[:20], "mismatched": mismatched[:20]}, indent=2))
        print(json.dumps({"ok": True, "mode": "check-existing", "checked_modules": len(sources)}, indent=2))
        return

    optional_tests: Dict[str, bytes] = {}
    if args.with_tests:
        for tp in sorted((PACKAGE_ROOT / "tests" / "lean").glob("*.lean")):
            optional_tests[tp.stem] = tp.read_bytes().replace(b"\r\n", b"\n")

    if args.stdout_jsonl:
        for entry in manifest["modules"]:
            mod = entry["module"]
            raw = sources[mod]
            print(json.dumps({
                "kind": "lean",
                "module": mod,
                "relpath": f"src/{mod}.lean",
                "sha256": entry["sha256"],
                "content": raw.decode("utf-8"),
            }, ensure_ascii=True, separators=(",", ":")))
        for tmod, raw in optional_tests.items():
            print(json.dumps({
                "kind": "lean_test",
                "module": tmod,
                "relpath": f"src/{tmod}.lean",
                "sha256": sha256_bytes(raw),
                "content": raw.decode("utf-8"),
            }, ensure_ascii=True, separators=(",", ":")))
        print(json.dumps({
            "kind": "data",
            "relpath": "data/cand47_S3.8M_9of9.json",
            "sha256": EXPECTED_JSON_SHA256,
            "content": json_bytes.decode("utf-8"),
        }, ensure_ascii=True, separators=(",", ":")))
        return

    written = 0
    unchanged = 0
    for entry in manifest["modules"]:
        mod = entry["module"]
        st = write_bytes_if_changed(args.out_dir / f"{mod}.lean", sources[mod])
        written += st == "written"
        unchanged += st == "unchanged"
    for tmod, raw in optional_tests.items():
        st = write_bytes_if_changed(args.out_dir / f"{tmod}.lean", raw)
        written += st == "written"
        unchanged += st == "unchanged"
    json_state = write_bytes_if_changed(args.json_out, json_bytes)
    print(json.dumps({
        "ok": True,
        "mode": "materialize",
        "out_dir": str(args.out_dir),
        "total_modules": len(sources),
        "written": written,
        "unchanged": unchanged,
        "tests_included": sorted(optional_tests),
        "json_out": str(args.json_out),
        "json_state": json_state,
        "cand47_json_sha256": EXPECTED_JSON_SHA256,
    }, indent=2))


if __name__ == "__main__":
    main()
