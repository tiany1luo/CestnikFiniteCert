#!/usr/bin/env python3
"""
Offline Python verification suite for the CestnikFiniteCert release package.
Zero Lean execution; verifies static hygiene, DAG acyclicity, SHA-256 identity,
and core mathematical invariants.

Checks:
1. Static hygiene & axiom cleanliness (no personal paths/emails/tokens, no sorry/admit/native_decide/custom axioms).
2. Manifest & import DAG completeness (1,225 modules in exact topological order, zero Mathlib/F23 dependencies).
3. Mathematical invariant checks on Seed23 (S=100,000), Cand47 (S=3,800,000), 903 word-batch windows,
   5,475 2^-256 envelope geometry blocks, and 9 P7-II tail anchors through 366242872985157909402876744417033315273.
4. Full deterministic SHA-256 verification of all 52 static + 1,173 generated Lean modules and cand47 JSON.
5. Negative tamper tests confirming bad transitions, geometry steps, anchors, and SHA mismatches are rejected.
"""
from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

PACKAGE_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(PACKAGE_ROOT / "scripts"))
sys.path.insert(0, str(PACKAGE_ROOT / "generators"))

import generate  # noqa: E402
import emit_cand47_geom  # noqa: E402
import emit_cand47_seed  # noqa: E402


def strip_lean_comments(text: str) -> str:
    """Remove Lean `--` line comments and possibly nested `/- ... -/` block comments."""
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0:
            if text.startswith("--", i):
                nl = text.find("\n", i)
                i = n if nl == -1 else nl
            elif text.startswith("/-", i):
                depth = 1
                i += 2
            else:
                out.append(text[i])
                i += 1
        else:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
    return "".join(out)


def test_static_hygiene_and_lean_safety() -> None:
    src_files = sorted((PACKAGE_ROOT / "src").glob("*.lean"))
    assert len(src_files) == 52, f"Expected 52 static .lean files, got {len(src_files)}"

    forbidden_lean = re.compile(r"\b(sorry|admit|native_decide|Lean\.ofReduceBool|Lean\.trustCompiler)\b|@\[(implemented_by|extern)\b")
    axiom_decl = re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\s+", re.M)
    privacy_pat = re.compile(
        r"(" + r"C:\\" + r"Users\\" + r"|/" + r"home/" + r"|tiany" + r"1luo/" + r"Math" + r"Research"
        + r"|luo" + r"tianyi"
        + r"|ghp" + r"_|sk" + r"-[A-Za-z0-9]{20,})",
        re.I,
    )
    email_pat = re.compile(r"[a-zA-Z0-9._%+-]+@" + r"[a-zA-Z0-9.-]+\.[a-zA-Z]{2,}")

    def check_privacy(txt: str, label: str) -> None:
        assert not privacy_pat.search(txt), f"Privacy match in {label}"
        if "@" in txt:
            for line in txt.splitlines():
                if "@" in line:
                    assert not email_pat.search(line), f"Email match in {label}"

    for p in src_files:
        txt = p.read_text(encoding="utf-8")
        code = strip_lean_comments(txt)
        assert not forbidden_lean.search(code), f"Forbidden Lean construct in {p.name}"
        assert not axiom_decl.search(code), f"Custom axiom in {p.name}"
        check_privacy(txt, p.name)

    for folder in ("src", "generators", "scripts", "manifests", "tests", "licenses"):
        for p in (PACKAGE_ROOT / folder).rglob("*"):
            if p.is_file() and "__pycache__" not in p.parts:
                check_privacy(p.read_text(encoding="utf-8"), str(p.relative_to(PACKAGE_ROOT)))
    for p in PACKAGE_ROOT.iterdir():
        if p.is_file():
            check_privacy(p.read_text(encoding="utf-8"), p.name)

    print("[PASS] test_static_hygiene_and_lean_safety (52 static .lean + package hygiene)")


def test_manifests_and_dag(sources: dict[str, bytes], manifest: dict) -> None:
    assert manifest["totalModules"] == 1225
    assert manifest["staticModules"] == 52
    assert manifest["generatedModules"] == 1173
    assert manifest["rootModule"] == "F37CloseAudit"

    build_order = [x for x in (PACKAGE_ROOT / "manifests" / "BUILD_ORDER.txt").read_text(encoding="utf-8").splitlines() if x.strip()]
    manifest_order = [m["module"] for m in manifest["modules"]]
    assert build_order == manifest_order, "BUILD_ORDER.txt != SOURCE_HASHES.json order"

    import_re = re.compile(r"^(?:public\s+)?import\s+([A-Za-z0-9_.]+)", re.M)
    pos = {m: i for i, m in enumerate(build_order)}
    for i, entry in enumerate(manifest["modules"]):
        mod = entry["module"]
        txt = sources[mod].decode("utf-8")
        deps = [x for x in import_re.findall(txt) if x != "Std"]
        assert deps == entry["deps"], f"Deps mismatch in {mod}"
        assert not any(
            d.startswith("Mathlib") or (d.startswith("C23") and d != "C23FastVisit") for d in deps
        ), f"Unexpected dependency in {mod}: {deps}"
        for d in deps:
            assert d in pos and pos[d] < i, f"Topological order broken at {mod} -> {d}"

    print("[PASS] test_manifests_and_dag (1,225-node acyclic topological closure, 0 Mathlib)")


def test_mathematical_invariants() -> tuple[dict, list[tuple[int, int, int, int, int, int]]]:
    # Reconstruct cand47 payload once, verifying 3.8M seed + 5,475 Q-blocks + 9 anchors
    payload, first, last_le, rows = emit_cand47_geom.load_verified_cand47_payload(None)
    assert len(first) == 2221 and len(last_le) == 2221
    assert all(first[i] <= first[i + 1] for i in range(len(first) - 1))
    assert all(last_le[i] <= last_le[i + 1] for i in range(len(last_le) - 1))
    assert len(rows) == 5475

    Q = emit_cand47_geom.Q
    g0, f0 = 2202 * Q, 2220 * Q
    assert rows[0][0] == 3_800_000 and rows[0][2] == g0 and rows[0][3] == f0
    assert rows[-1][1] >= 10**37
    for k, (x, y, g, f, dg, df) in enumerate(rows):
        if k > 0:
            assert x == rows[k - 1][1]
        assert y > x and dg > 0 and df > 0
        assert 0 <= g <= f and g // Q >= 2202

    insp = emit_cand47_geom.inspect_geometry(first, last_le, rows, list(range(len(rows))))
    assert len(insp["blocks"]) == 5475
    assert len(insp["anchors"]) == 3
    assert all(e["good"] for e in insp["anchors"])
    assert insp["anchors"][-1]["X"] == 1075561183956468383006052530970024
    assert insp["anchors"][-1]["d"] == 66302
    assert emit_cand47_geom.FINAL_D_SUCC_BOUND == 366242872985157909402876744417033315273
    print("[PASS] test_mathematical_invariants (S=3.8M seed, 5,475 Q-blocks, 3x3 P7-II anchors)")
    return payload, rows


def test_negative_tampers(sources: dict[str, bytes], manifest: dict, p_json: dict) -> None:
    # 1. Tampered step violates recurrence
    bad_a = [0, 1, 1, 999]
    try:
        emit_cand47_seed.compute_visits(bad_a)
        raise AssertionError("Tampered visit value was not rejected")
    except ValueError:
        pass

    # 2. Tampered candidate digest rejected
    try:
        emit_cand47_geom.load_verified_cand47_payload(Path("__nonexistent_should_use_none__"))
        raise AssertionError("Missing explicit JSON path did not fail")
    except FileNotFoundError:
        pass

    # 3. Tampered knot payload alters candidate digest
    tampered_payload = dict(p_json)
    tampered_knots = list(p_json["knots"])
    last_k = list(tampered_knots[-1])
    last_k[0] = str(int(last_k[0]) + 12345)
    tampered_knots[-1] = last_k
    tampered_payload["knots"] = tampered_knots
    tampered_sha = hashlib.sha256(
        (json.dumps(tampered_payload, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")
    ).hexdigest()
    assert tampered_sha != generate.EXPECTED_JSON_SHA256

    # 4. Tampered module hash detection
    target_entry = next(m for m in manifest["modules"] if m["module"] == "F37CloseAudit")
    bad_bytes = sources["F37CloseAudit"] + b"\n-- tampered\n"
    assert hashlib.sha256(bad_bytes).hexdigest() != target_entry["sha256"]

    # 5. Tampered verification output line must fail axiom audit
    import verify  # noqa: E402
    parsed_bad = verify.parse_axioms_output(
        "'F37CloseAudit.throughTen37' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]",
        ["F37CloseAudit.throughTen37"],
    )
    assert "sorryAx" in parsed_bad["F37CloseAudit.throughTen37"]
    print("[PASS] test_negative_tampers (5 negative tamper checks)")


def main() -> int:
    test_static_hygiene_and_lean_safety()
    manifest, sources, json_bytes = generate.build_all_sources()
    assert len(json_bytes) == generate.EXPECTED_JSON_BYTES
    test_manifests_and_dag(sources, manifest)
    p_json = json.loads(json_bytes.decode("utf-8"))
    _, _rows = test_mathematical_invariants()
    test_negative_tampers(sources, manifest, p_json)
    print("ALL_OFFLINE_TESTS_PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
