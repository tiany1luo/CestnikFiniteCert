#!/usr/bin/env python3
"""
Deterministic Lean 4.37.0-rc2 5475-block geometry and 9-anchor emitter for fixed `cand47_S3.8M_9of9`.

Extends Seed23 bounds with:
  S = 3,800,000, H = 2220, endVal = 2219, g0_floor = 2202,
  target B = 10^37, Cand47Summary.fstA / Cand47Summary.lastA,
  Cand47SeedClose, and Cand47F37Bridge.cand47Envelope.

Zero Lean execution, zero third-party packages.
"""
from __future__ import annotations

import argparse
import bisect
import hashlib
import json
import struct
import sys
from pathlib import Path
from typing import Callable, Dict, List, Optional, Sequence, Tuple

CLOSE_H_DIR = Path(__file__).resolve().parent
if str(CLOSE_H_DIR) not in sys.path:
    sys.path.insert(0, str(CLOSE_H_DIR))

import emit_cand47_seed as ecs  # noqa: E402

Q = 1 << 256
B = 10**37
EXPECTED_BLOCKS = 5475
EXPECTED_FLOOR = 2202
FINAL_D_SUCC_BOUND = 366242872985157909402876744417033315273

ANCHORS: List[Tuple[int, int, int, int]] = [
    (2261620896770683540397549, 3871252630, 937869268697135, 53141),
    (49320499281651297477828163730, 6081095308, 11359649350956027721, 66110),
    (1075561183956468383006052530970024, 6119213718, 244671287553446487554921, 66302),
]


def ceil_div(y: int) -> int:
    return (y + Q - 1) // Q


def sched_cand47(x: int) -> int:
    if x < 10**14:
        return 160
    if x < 10**24:
        return 85
    return 25


def reconstruct_cand47_knots(a: Sequence[int], first: Sequence[int], last_le: Sequence[int]) -> List[List[str]]:
    """Exact deterministic 5475-knot geometric envelope reconstruction."""
    S = ecs.CAND47_S
    g0_floor = EXPECTED_FLOOR
    f0_ceil = len(first) - 1
    assert f0_ceil == ecs.CAND47_H and a[S] == ecs.CAND47_END_VAL
    X: List[int] = [S]
    G: List[int] = [g0_floor * Q]
    F: List[int] = [f0_ceil * Q]
    dg: List[int] = []
    df: List[int] = []

    def query(t: int, u: bool) -> int:
        assert 0 <= t <= X[-1]
        if t <= S:
            return bisect.bisect_right(first, t) - 1 if u else min(g0_floor, bisect.bisect_left(last_le, t))
        j = bisect.bisect_left(X, t)
        ys, sl = (F, df) if u else (G, dg)
        y = ys[j] if X[j] == t else ys[j - 1] + (t - X[j - 1]) * sl[j - 1]
        return ceil_div(y) if u else y // Q

    while X[-1] < B:
        d = 1 + query(G[-1] // Q, False) ** 2
        up = (Q + d - 1) // d
        s0, f0 = X[-1], F[-1]
        div0 = sched_cand47(s0)
        l_est = 1 + query(ceil_div(f0), True) ** 2
        span = max(s0 // div0, 2 + 3 * l_est)
        s1, f1 = s0 + span, f0 + span * up

        def pu(t: int) -> int:
            return query(t, True) if t <= s0 else ceil_div(f0 + (t - s0) * up)

        cf1 = ceil_div(f1)
        l_cur = 1 + pu(cf1) ** 2
        if l_cur >= span and s1 < B:
            span = l_cur + max(2, l_cur // 5)
            s1, f1 = s0 + span, f0 + span * up
            cf1 = ceil_div(f1)

        if s1 < B:
            div1 = sched_cand47(s1)
            w1 = max(s1 // div1, 2 + 3 * pu(cf1) ** 2)
            extent = min(w1, B - s1)
            z = f1 + (extent - 1) * up
        else:
            z = f1 - up
        cap = 1 + pu(ceil_div(z)) ** 2
        assert not (cap > s1 + 1 and s1 < B)
        down = Q // cap if not dg else min(dg[-1], Q // cap)
        assert down > 0
        X.append(s1)
        G.append(G[-1] + span * down)
        F.append(f1)
        dg.append(down)
        df.append(up)

    knots = [[str(x), str(g), str(f)] for x, g, f in zip(X, G, F)]
    return knots


def load_verified_cand47_payload(cand47_json: Optional[Path] = None) -> Tuple[dict, List[int], List[int], List[Tuple[int, int, int, int, int, int]]]:
    a, first, last_le = ecs.load_verified_cand47_seed(cand47_json)
    if cand47_json is not None:
        raw = cand47_json.read_bytes()
        if ecs.sha256_bytes(raw) != ecs.CAND47_JSON_SHA256:
            raise ValueError(f"JSON sha256 mismatch on {cand47_json}")
        J = json.loads(raw.decode("utf-8"))
    else:
        knots = reconstruct_cand47_knots(a, first, last_le)
        payload = {
            "version": 1,
            "preset": "cand47_S3.8M_9of9",
            "seed_end": str(ecs.CAND47_S),
            "target": str(B),
            "scale": str(Q),
            "seed_value": str(ecs.CAND47_END_VAL),
            "max_seed_val": str(ecs.CAND47_H),
            "g0_floor": str(EXPECTED_FLOOR),
            "seed_sha256_le32": ecs.CAND47_SEED_LE32_SHA256,
            "first": first,
            "lastLe": last_le,
            "knots": knots,
        }
        raw = (json.dumps(payload, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")
        actual_sha = ecs.sha256_bytes(raw)
        if actual_sha != ecs.CAND47_JSON_SHA256:
            raise ValueError(f"reconstructed cand47 JSON sha256 mismatch: {actual_sha} != {ecs.CAND47_JSON_SHA256}")
        J = payload

    S, T = int(J["seed_end"]), int(J["target"])
    assert S == ecs.CAND47_S and T == B and int(J["scale"]) == Q
    assert int(J["seed_value"]) == ecs.CAND47_END_VAL and len(first) == ecs.CAND47_N_VIS
    K = [tuple(map(int, r)) for r in J["knots"]]
    assert K[0][0] == S and K[-2][0] < T <= K[-1][0]
    rows: List[Tuple[int, int, int, int, int, int]] = []
    for (x, g, f), (y, h, e) in zip(K, K[1:]):
        w = y - x
        assert w > 0 and 0 <= g <= f and h <= e and g < h and f < e
        assert (h - g) % w == 0 and (e - f) % w == 0
        rows.append((x, y, g, f, (h - g) // w, (e - f) // w))
    assert len(rows) == EXPECTED_BLOCKS
    assert rows[0][2] // Q == EXPECTED_FLOOR
    return J, first, last_le, rows


def inspect_geometry(first: Sequence[int], last_le: Sequence[int], rows: Sequence[Tuple[int, int, int, int, int, int]], block_indices: Optional[Sequence[int]] = None) -> dict:
    """Compute exact proof witnesses matching `classify_f37.py`."""
    S, T = ecs.CAND47_S, B
    xs = [r[0] for r in rows]

    def val(k: int, t: int, u: bool) -> int:
        x, y, g, f, d, e = rows[k]
        assert x <= t <= y
        return (f + (t - x) * e) if u else (g + (t - x) * d)

    def query(t: int, u: bool) -> Tuple[int, int]:
        assert S <= t <= T
        k = bisect.bisect_right(xs, t) - 1
        return k, ceil_div(val(k, t, u)) if u else val(k, t, u) // Q

    def ref(t: int, u: bool) -> Tuple[Optional[int], int]:
        if t <= S:
            return None, (bisect.bisect_right(first, t) - 1 if u else min(bisect.bisect_left(last_le, t), rows[0][2] // Q))
        return query(t, u)

    def binary(t: int) -> Tuple[int, List[List[object]]]:
        lo, hi = 0, len(rows)
        out: List[List[object]] = []
        while lo < hi:
            k = (lo + hi) // 2
            x, y, *_ = rows[k]
            way = "left" if t < x else "right" if y < t else "hit"
            out.append([lo, hi, k, way])
            if way == "hit":
                return k, out
            if way == "left":
                hi = k
            else:
                lo = k + 1
        raise ValueError(f"uncovered parent {t}")

    def shift(j: int, l: int, r: int, d: int, upper: bool) -> dict:
        s = max(l, S + d)
        junc: dict = {}
        if l < S + d:
            if upper:
                junc = {"u": l}
                assert len(first) <= ceil_div(val(j, l, True))
            else:
                e = min(r, S + d - 1)
                junc = {"l": e}
                assert val(j, e, False) // Q <= min(bisect.bisect_left(last_le, l - d), rows[0][2] // Q) + 1
        if s > r:
            return {"junction": junc, "walk": [], "begin": s, "ordinary": False}
        k, path = binary(s - d)
        start = k + 1 if s < r and s - d == rows[k][1] else k
        walk = []
        cur = s
        for i in range(start, len(rows)):
            stop = min(r, rows[i][1] + d)
            assert cur <= stop
            for t in (cur, stop):
                x, y = val(j, t, upper), val(i, t - d, upper)
                assert (y + Q <= x if upper else x <= y + Q), (j, upper, t)
            walk.append([i, cur, stop])
            if stop == r:
                break
            cur = stop
        assert walk and walk[-1][2] == r
        strict = (not junc) and len(walk) == 2 and start + 1 == j and rows[start][0] < l - d < rows[start][1]
        return {"junction": junc, "walk": walk, "begin": s, "binary": path, "k": k, "start": start, "ordinary": strict}

    target_js = list(range(len(rows))) if block_indices is None else list(block_indices)
    blocks: Dict[int, dict] = {}
    for j in target_js:
        x, y, g, f, *_ = rows[j]
        l, r = x + 1, min(T, y)
        lo, hi = g // Q, ceil_div(val(j, r - 1, True))
        a_ref, lv = ref(lo, False)
        b_ref, uv = ref(hi, True)
        d, D = 1 + lv * lv, 1 + uv * uv
        assert lo <= hi <= x and 1 <= d <= D <= l
        gside = shift(j, l, r, D, False)
        fside = shift(j, l, r, d, True)
        blocks[j] = {
            "j": j, "lo": lo, "hi": hi, "l": l, "r": r, "d": d, "D": D,
            "loRef": [a_ref, lv], "hiRef": [b_ref, uv],
            "G": gside, "F": fside,
            "ordinary": bool(gside.get("ordinary") and fside.get("ordinary")),
        }

    anchors = []
    for X, L0, U, d in ANCHORS:
        assert S <= L0 <= T and S <= X <= T
        f_q, g_q, l_q = query(X, True), query(X, False), query(L0, False)
        good = (f_q[1] <= U) and (L0 <= g_q[1]) and (d <= l_q[1])
        assert good, f"Anchor failure at X={X}"
        anchors.append({
            "X": X, "L": L0, "U": U, "d": d,
            "F": f_q, "G": g_q, "inner": l_q,
            "slack": [U - f_q[1], g_q[1] - L0, l_q[1] - d],
            "good": good,
        })
    return {"blocks": blocks, "anchors": anchors}


def literal(row: Tuple[int, int, int, int, int, int]) -> str:
    return "{ " + ", ".join(f"{k} := {v}" for k, v in zip(("leftX", "rightX", "g0", "f0", "slopeG", "slopeF"), row)) + " }"


def tree_reduce(items: Sequence[str], comb: str = "checkAllBlocks_append") -> str:
    if len(items) == 1:
        return items[0]
    m = len(items) // 2
    return f"({comb} {tree_reduce(items[:m], comb)} {tree_reduce(items[m:], comb)})"


def wrap_module(name: str, imports: Sequence[str], opens: Sequence[str], body: str, extra_opts: Sequence[str] = ()) -> Tuple[str, str]:
    lines = [f"import {m}" for m in imports]
    lines += ["", f"namespace {name}"]
    if opens:
        lines.append("open " + " ".join(opens))
    lines.append("set_option autoImplicit false")
    lines.append("set_option maxRecDepth 32768")
    for o in extra_opts:
        lines.append(o)
    lines.append(body.rstrip())
    lines.append(f"end {name}")
    lines.append("")
    return name, "\n".join(lines)


def build_master_tree(rows: Sequence[Tuple[int, int, int, int, int, int]], leaf: int = 256):
    N = len(rows)
    leaves = [(i, min(i + leaf, N), f"F37GeomL{i}_{min(i + leaf, N)}", None, None) for i in range(0, N, leaf)]

    def join_nodes(nodes):
        if len(nodes) == 1:
            return nodes[0]
        l_n = join_nodes(nodes[: len(nodes) // 2])
        r_n = join_nodes(nodes[len(nodes) // 2 :])
        l, m, L, _, _ = l_n
        ml, r, R, _, _ = r_n
        assert m == ml
        return (l, r, f"F37GeomJ{l}_{r}", l_n, r_n)

    rt = join_nodes(leaves)
    return leaves, rt


def path_to_leaf(node, i: int) -> str:
    l, r, nm, left, right = node
    if left is None:
        return ""
    m = left[1]
    L, R = left[2], right[2]
    expr = f"({i - l} + k)"
    base = f"  rw [show {nm}.rows = {L}.rows ++ {R}.rows from rfl,\n"
    bound = f"(by rw [{L}.info.size_eq]; omega)"
    if i < m:
        return (
            base
            + f"      getBang_append_left {L}.rows {R}.rows {expr} {bound}]\n"
            + f"  change {L}.rows[{i - l}+k]! = _\n"
            + path_to_leaf(left, i)
        )
    return (
        base
        + f"      getBang_append_right {L}.rows {R}.rows {expr}\n"
        + f"        (by rw [{L}.info.size_eq]; omega)\n"
        + f"        (by rw [{L}.info.size_eq, {R}.info.size_eq]; omega), {L}.info.size_eq]\n"
        + f"  have h{l}_{m} : {i - l}+k-{m - l} = {i - m}+k := by omega\n"
        + f"  rw [h{l}_{m}]\n"
        + f"  change {R}.rows[{i - m}+k]! = _\n"
        + path_to_leaf(right, i)
    )


def emit_master_modules(rows: Sequence[Tuple[int, int, int, int, int, int]], leaf: int = 256) -> List[Tuple[str, str]]:
    out: List[Tuple[str, str]] = []
    N = len(rows)
    leaves, rt = build_master_tree(rows, leaf)

    for l, r, nm, _, _ in leaves:
        body = "def rows : Array Segment := #[\n" + ",\n".join("  " + literal(x) for x in rows[l:r]) + "\n]\n"
        body += f"def first : Segment := {literal(rows[l])}\ndef last : Segment := {literal(rows[r - 1])}\n"
        body += f"""theorem info : Chunk rows {r - l} first last := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · apply shapes_of_scan
    rfl"""
        out.append(wrap_module(nm, ["ShapeScan"], ["Mr002FormalF1.FiniteChecker", "Mr002F23Master", "Mr002F23ChunkLookup"], body))

    def emit_joins(node) -> None:
        l, r, nm, left, right = node
        if left is None:
            return
        emit_joins(left)
        emit_joins(right)
        L, R = left[2], right[2]
        body = f"""def rows := {L}.rows ++ {R}.rows
def first := {L}.first
def last := {R}.last
theorem info : Chunk rows {r - l} first last :=
  Chunk.join {L}.info {R}.info (by decide +kernel)"""
        out.append(wrap_module(nm, [L, R], ["Mr002FormalF1.FiniteChecker", "Mr002F23Master", "Mr002F23ChunkLookup"], body))

    emit_joins(rt)
    root_mod = rt[2]
    m_body = f"""def master := {root_mod}.rows
theorem chunk : Chunk master {N} {root_mod}.first {root_mod}.last := {root_mod}.info
theorem masterSize : master.size = {N} := chunk.size_eq
theorem masterValid : ValidSegs {ecs.CAND47_S} {B} {ecs.CAND47_H} {ecs.CAND47_END_VAL} master :=
  valid_of_chunk chunk (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem initialFloor : floorDiv master[0]!.g0 = {EXPECTED_FLOOR} := by
  rw [chunk.head_eq]
  decide +kernel
#print axioms masterValid"""
    out.append(wrap_module("F37GeomMaster", [root_mod], ["Mr002FormalF1.FiniteChecker", "Mr002F23Master", "Mr002F23ChunkLookup"], m_body))

    acc_body = ""
    for l, r, knm, _, _ in leaves:
        acc_body += f"""theorem at{l} (k : Nat) (_hk : k < {r - l}) :
    F37GeomMaster.master[{l}+k]! = {knm}.rows[k]! := by
  change {root_mod}.rows[{l}+k]! = _
{path_to_leaf(rt, l)}  simp only [Nat.zero_add]
"""
    out.append(wrap_module("F37GeomAccess", ["F37GeomMaster"], ["Mr002FormalF1.FiniteChecker", "Mr002F23Master", "Mr002F23ChunkLookup"], acc_body))

    base_body = f"""abbrev S : Nat := {ecs.CAND47_S}
abbrev target : Nat := {B}
abbrev master := F37GeomMaster.master
abbrev first := Cand47Summary.fstA
abbrev lastLe := Cand47Summary.lastA
theorem singletonBlock {{j : Nat}}
    (h : checkSingleBlock S target first lastLe master j = .ok ()) :
    checkAllBlocks S target first lastLe master j 1 = .ok () := by
  apply checkAllBlocks_complete
  intro k h1 h2
  have hk : k = j := by omega
  simpa only [hk] using h"""
    out.append(wrap_module(
        "F37GeomBase",
        ["F37GeomMaster", "F37GeomAccess", "HistoricalBlock", "Cand47Summary", "GeomJoin", "F37Walk"],
        ["Mr002FormalF1.FiniteChecker", "Mr002F23Master", "Mr002F23ChunkLookup", "Mr002TrillionShards"],
        base_body,
    ))
    return out


def ids_for(b: dict) -> set:
    ids = {b["j"]}
    for k, _ in (b["loRef"], b["hiRef"]):
        if k is not None:
            ids.add(k)
    if b["ordinary"]:
        return ids | {b["j"] - 1}
    ids.add(0)
    for s in (b["G"], b["F"]):
        ids.update(k for k, _, _ in s["walk"])
        ids.update(k for _, _, k, _ in s.get("binary", []))
    return ids


def emit_block_batch_module(rows: Sequence[Tuple[int, int, int, int, int, int]], block_map: Dict[int, dict], l: int, h: int, leaf: int = 256) -> Tuple[str, str]:
    N = len(rows)
    S = ecs.CAND47_S
    floor = EXPECTED_FLOOR
    bs = [block_map[j] for j in range(l, h)]
    used_ids = sorted(set().union(*(ids_for(b) for b in bs)))

    def named_and_proj(i: int) -> str:
        s_leaf = (i // leaf) * leaf
        return (
            f"private def row{i} : Segment := {literal(rows[i])}\n"
            f"private theorem proj{i} : master[{i}]! = row{i} :=\n"
            f"  (F37GeomAccess.at{s_leaf} {i - s_leaf} (by decide)).trans (by rfl)\n"
        )

    def term(k, v) -> str:
        return f".inSeed {v}" if k is None else f".inRow {k} row{k}"

    def proof(k, v) -> str:
        return "True.intro" if k is None else f"(show {k} < master.size ∧ master[{k}]! = row{k} from ⟨by rw [F37GeomMaster.masterSize]; decide, proj{k}⟩)"

    def emit_ordinary(b: dict) -> str:
        j = b["j"]
        g_ref, f_ref = b["loRef"], b["hiRef"]
        return f"""private def data{j} : HistoricalBlockData :=
  {{prev := row{j - 1}, cur := row{j}, loRef := {term(*g_ref)}, hiRef := {term(*f_ref)}}}
private theorem num{j} : data{j}.ok S target {floor} first lastLe := by decide +kernel
private theorem verify{j} : checkSingleBlock S target first lastLe master {j} = .ok () :=
  HistoricalBlockData.realize (b := data{j}) (k := {j - 1}) F37GeomMaster.masterValid
    (by rw [F37GeomMaster.masterSize]; decide) F37GeomMaster.initialFloor proj{j - 1} proj{j}
    {proof(*g_ref)} {proof(*f_ref)} num{j}
"""

    def emit_shift(j: int, b: dict, key: str, u: str) -> str:
        l_pt, r_pt, d_val = b["l"], b["r"], b["d" if u == "true" else "D"]
        s = b[key]
        a_begin = s["begin"]
        walk = s["walk"]
        out_s = f"  have shift{key} : checkShiftSegment {u} S first lastLe rows {j} {l_pt} {r_pt} {d_val} = .ok () := by\n"
        out_s += f"    have junc : Junction {u} S first lastLe rows {l_pt} {r_pt} {d_val} := by\n      intro h\n"
        if not s["junction"]:
            out_s += f"      exact False.elim ((by decide : ¬ ({l_pt} < S+{d_val})) h)\n"
        elif u == "true":
            out_s += f"""      change first.size ≤ ceilDiv (evalPoly true rows {l_pt})
      rw [read{j} true {l_pt} (by decide) (by decide)]
      decide +kernel
"""
        else:
            t_j = s["junction"]["l"]
            out_s += f"""      change floorDiv (evalPoly false rows {t_j}) ≤
        min (bisectLeft lastLe {l_pt - d_val}) (floorDiv rows[0]!.g0) + 1
      rw [read{j} false {t_j} (by decide) (by decide), p0]
      decide +kernel
"""
        if not walk:
            return out_s + "    exact shift_junction_only junc (by decide)\n"
        k_hit = s["k"]
        start = s["start"]
        t_find = a_begin - d_val
        for idx, (lo_b, hi_b, m_b, w_b) in reversed(list(enumerate(s["binary"]))):
            args = f"(rows:=rows) (t:={t_find}) (lo:={lo_b}) (hi:={hi_b})"
            go = f"(by rw [p{m_b}]; decide)"
            endp = f" {go}" if w_b != "left" else ""
            body_b = f"bin_{w_b} {args} (by decide) {go}{endp}" + (f" bn{idx + 1}" if w_b != "hit" else "")
            out_s += f"    have bn{idx} : findSegBinAux rows {t_find} {lo_b} {hi_b} = some {k_hit} :=\n      {body_b}\n"
        out_s += f"""    have hfind : findSeg rows {t_find} = some {k_hit} :=
      find_from_bin (by rw [hsize]; exact bn0) k{k_hit} (by rw [p{k_hit}]; decide) (by rw [p{k_hit}]; decide)
"""
        for q, (i_w, c_w, e_w) in reversed(list(enumerate(walk))):
            ps = f"p{j}" if i_w == j else f"p{j}, p{i_w}"
            terms = []
            for endp in (c_w, e_w):
                terms.append(
                    f"""(checkShiftAt_of_rows (segs:=rows) hv {u} (cur:={j}) (par:={i_w}) (shift:={d_val}) (t:={endp}) k{j} k{i_w}
          (by rw [p{j}]; decide) (by rw [p{j}]; decide)
          (by rw [p{i_w}]; decide) (by rw [p{i_w}]; decide)
          (by simp only [{ps}]; decide +kernel))"""
                )
            out_s += f"    have walk{q} : checkShiftWalk {u} rows {j} {d_val} {r_pt} {i_w} {c_w} = .ok () :=\n"
            if e_w == r_pt:
                out_s += f"      walk_last k{i_w} (by rw [p{i_w}]; decide)\n        " + "\n        ".join(terms) + "\n"
            else:
                out_s += f"      walk_next (u:={e_w}) k{i_w} (by rw [p{i_w}]; decide) (by decide)\n        " + "\n        ".join(terms) + f" walk{q + 1}\n"
        out_s += f"""    refine shift_from_walk (a:={a_begin}) (k:={k_hit}) junc (by decide) (by decide) hfind ?_
    rw [p{k_hit}]
    have hstart : (if {a_begin} < {r_pt} && {a_begin}-{d_val} == row{k_hit}.rightX then {k_hit}+1 else {k_hit}) = {start} := by decide +kernel
    rw [hstart]
    exact walk0
"""
        return out_s

    def emit_exceptional(b: dict) -> str:
        j = b["j"]
        l_pt, r_pt, lo, hi, d_val, D_val = (b[k] for k in ("l", "r", "lo", "hi", "d", "D"))
        inds = sorted(ids_for(b))
        args = " ".join(f"(p{i} : rows[{i}]! = row{i})" for i in inds)
        base = f"""private theorem abstract{j} (rows : Array Segment) (hv : ValidSegs S target {ecs.CAND47_H} {ecs.CAND47_END_VAL} rows)
    (hsize : rows.size = {N}) (hf : floorDiv rows[0]!.g0 = {floor})
    {args} :
    checkSingleBlock S target first lastLe rows {j} = .ok () := by
"""
        for i in inds:
            base += f"  have k{i} : {i} < rows.size := by rw [hsize]; decide\n"
        base += f"""  have read{j} (side : Bool) (t : Nat) (hL : row{j}.leftX ≤ t) (hR : t ≤ row{j}.rightX) :
      evalPoly side rows t = evalSegSide side row{j} t := by
    have he := evalPoly_eq_evalSegSide hv side (k:={j}) (t:=t) k{j} (by rw [p{j}]; exact hL) (by rw [p{j}]; exact hR)
    simpa only [p{j}] using he
"""
        for nm_s, color, t_s, ref_s, expr_s in (("long", "true", hi, b["hiRef"], D_val), ("short", "false", lo, b["loRef"], d_val)):
            k_r, _ = ref_s
            fn = "highValue" if color == "true" else "lowValue"
            base += f"  have {nm_s} : 1 + {fn} S {'first' if color == 'true' else 'lastLe'} rows {t_s} ^ 2 = {expr_s} := by\n"
            if k_r is None:
                if color == "true":
                    base += f"""    unfold highValue
    rw [ite_eq_left (by decide : {t_s} ≤ S)]
    decide +kernel
"""
                else:
                    base += f"""    unfold lowValue
    rw [ite_eq_left (by decide : {t_s} ≤ S), hf]
    decide +kernel
"""
            else:
                base += f"""    have he := evalPoly_eq_evalSegSide hv {color} (k:={k_r}) (t:={t_s}) k{k_r}
      (by rw [p{k_r}]; decide) (by rw [p{k_r}]; decide)
    rw [p{k_r}] at he
    unfold {fn}
    rw [ite_eq_right (by decide : ¬ {t_s} ≤ S), he]
    decide +kernel
"""
        pre = base[: base.index("  have long")]
        common = pre[pre.index("  have k") :]
        parts = ""
        for s_k, u_k in (("G", "false"), ("F", "true")):
            q = emit_shift(j, b, s_k, u_k)
            header, body_s = q.split("\n", 1)
            sig = header.split(" : ", 1)[1]
            parts += (
                f"private theorem abstractShift{s_k}{j} (rows : Array Segment) (hv : ValidSegs S target {ecs.CAND47_H} {ecs.CAND47_END_VAL} rows)\n"
                f"    (hsize : rows.size = {N}) {args} :\n    {sig}\n"
                + common
                + "".join(line[2:] if line.startswith("  ") else line for line in body_s.splitlines(keepends=True))
            )
            base += f"  have shift{s_k} := abstractShift{s_k}{j} rows hv hsize " + " ".join(f"p{i}" for i in inds) + "\n"
        base = parts + base
        base += f"""  refine checkSingleBlock_rewrite (S:=S) (target:=target) (segs:=rows) (c:=row{j})
    (lo:={lo}) (hi:={hi}) (d:={d_val}) (D:={D_val}) (j:={j})
    p{j} (by decide +kernel) ?_ long short (by decide) (by decide) (by decide)
    (by decide) (by decide) shiftG shiftF
  change ceilDiv (evalPoly true rows {r_pt - 1}) = {hi}
  rw [read{j} true {r_pt - 1} (by decide) (by decide)]
  decide +kernel
private theorem verify{j} : checkSingleBlock S target first lastLe master {j} = .ok () :=
  abstract{j} master F37GeomMaster.masterValid F37GeomMaster.masterSize F37GeomMaster.initialFloor {" ".join("proj" + str(i) for i in inds)}
"""
        return base

    body = "".join(named_and_proj(i) for i in used_ids)
    body += "".join(emit_ordinary(b) if b["ordinary"] else emit_exceptional(b) for b in bs)
    for j in range(l, h):
        body += f"""private theorem span{j} : checkAllBlocks S target first lastLe master {j} 1 = .ok () :=
  singletonBlock verify{j}
"""
    body += f"""theorem verified : checkAllBlocks S target first lastLe master {l} {h - l} = .ok () :=
  {tree_reduce([f"span{j}" for j in range(l, h)])}
#print axioms verified"""
    return wrap_module(
        f"F37GeomB{l}_{h}",
        ["F37GeomBase"],
        ["F37GeomBase", "Mr002FormalF1.FiniteChecker", "Mr002F23Master", "Mr002F23ChunkLookup", "Mr002TrillionShards", "Mr002FormalF1.F37"],
        body,
        extra_opts=("set_option maxHeartbeats 5000000",),
    )


def default_geom_batches(in_seed_width: int = 16, in_row_width: int = 32, in_seed_cutoff: int = 2465) -> List[Tuple[int, int]]:
    batches: List[Tuple[int, int]] = [(0, 1)]
    cur = 1
    while cur < in_seed_cutoff:
        nxt = min(cur + in_seed_width, in_seed_cutoff)
        batches.append((cur, nxt))
        cur = nxt
    while cur < EXPECTED_BLOCKS:
        nxt = min(cur + in_row_width, EXPECTED_BLOCKS)
        batches.append((cur, nxt))
        cur = nxt
    return batches


def emit_geom_join_modules(batches: Sequence[Tuple[int, int]], sector_fanin: int = 32) -> List[Tuple[str, str]]:
    out: List[Tuple[str, str]] = []
    ord_batches = [b for b in batches if b[0] >= 1]
    sectors = [ord_batches[i : i + sector_fanin] for i in range(0, len(ord_batches), sector_fanin)]
    sec_names: List[str] = []
    for idx, sb in enumerate(sectors):
        sl, sr = sb[0][0], sb[-1][1]
        snm = f"F37GeomSec{idx}_{sl}_{sr}"
        deps = [f"F37GeomB{l}_{r}" for l, r in sb]
        body = f"""theorem verified : checkAllBlocks S target first lastLe master {sl} {sr - sl} = .ok () :=
  {tree_reduce([d + ".verified" for d in deps])}
#print axioms verified"""
        out.append(wrap_module(snm, ["F37GeomBase"] + deps, ["F37GeomBase", "Mr002TrillionShards"], body))
        sec_names.append(snm)

    all_deps = ["F37GeomB0_1"] + sec_names
    all_body = f"""theorem allBlocks : checkAllBlocks S target first lastLe master 0 {EXPECTED_BLOCKS} = .ok () :=
  {tree_reduce([d + ".verified" for d in all_deps])}
theorem pointwise : ∀ j < master.size, checkSingleBlock S target first lastLe master j = .ok () := by
  intro j hj
  rw [F37GeomMaster.masterSize] at hj
  exact checkAllBlocks_sound S target first lastLe master 0 {EXPECTED_BLOCKS} allBlocks j (Nat.zero_le _) hj
#print axioms pointwise"""
    out.append(wrap_module("F37GeomAll", ["F37GeomBase"] + all_deps, ["F37GeomBase", "Mr002FormalF1.FiniteChecker", "Mr002TrillionShards"], all_body))
    return out


def emit_anchors_module(rows: Sequence[Tuple[int, int, int, int, int, int]], anchors: Sequence[dict], leaf: int = 256) -> Tuple[str, str]:
    indices = sorted({e[k][0] for e in anchors for k in ("F", "G", "inner")})
    body = ""
    for i in indices:
        s_leaf = (i // leaf) * leaf
        body += (
            f"private def row{i} : Segment := {literal(rows[i])}\n"
            f"private theorem proj{i} : master[{i}]! = row{i} :=\n"
            f"  (F37GeomAccess.at{s_leaf} {i - s_leaf} (by decide)).trans (by rfl)\n"
        )
    body += "theorem p7ii : P7IIAnchors master := by\n  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩\n"
    for aw, (X, L, U, d) in zip(anchors, ANCHORS):
        assert aw["good"]
        for x, v, arg in ((X, "true", U), (X, "false", L), (L, "false", d)):
            k = (aw["F"] if v == "true" else aw["G"] if x == X else aw["inner"])[0]
            assert rows[k][0] <= x <= rows[k][1]
            goal = f"ceilDiv (evalPoly true master {x}) ≤ {arg}" if v == "true" else f"{arg} ≤ floorDiv (evalPoly false master {x})"
            op = "anchorCeil" if v == "true" else "anchorFloor"
            bound = "U" if v == "true" else "L"
            body += f"""  · change {goal}
    exact Mr002FormalF1.F37.{op} (rows:=master) (k:={k}) (t:={x}) ({bound}:={arg})
      F37GeomMaster.masterValid (by rw [F37GeomMaster.masterSize]; decide) proj{k}
      (by decide) (by decide) (by decide +kernel)
"""
    body += "#print axioms p7ii"
    return wrap_module("F37GeomAnchors", ["F37GeomBase", "F37Anchor"], ["F37GeomBase", "Mr002FormalF1.FiniteChecker", "Mr002FormalF1.TailContinuation"], body)


def emit_final_theorem_module() -> Tuple[str, str]:
    body = f"""theorem envelope_B :
    ∃ a : Nat → Nat, Prefix a MR002.Tail.B ∧
      (∀ t, 3800000 ≤ t → t ≤ MR002.Tail.B →
        floorDiv (evalPoly false F37GeomMaster.master t) ≤ a t ∧
          a t ≤ ceilDiv (evalPoly true F37GeomMaster.master t)) :=
  Cand47F37Bridge.cand47Envelope
    Cand47SeedClose.seed_prefix (by decide) Cand47SeedClose.seed_end Cand47SeedClose.seed_visits
    F37GeomMaster.masterValid F37GeomAll.pointwise

theorem all_defined_1e37 :
    ∀ n : Nat, n ≤ MR002.Tail.B → ∃ v, Mr002FormalF1.OptionMirror.a n = some v := by
  intro n hn
  obtain ⟨a, ha, _⟩ := envelope_B
  exact ⟨a n, Mr002FormalF1.OptionMirror.a_eq_some_of_Prefix ha hn⟩

theorem all_defined_final :
    ∀ n : Nat, n ≤ {FINAL_D_SUCC_BOUND} → ∃ v, Mr002FormalF1.OptionMirror.a n = some v := by
  obtain ⟨a, ha, henv⟩ := envelope_B
  exact extendEnvelope (by decide : 3800000 ≤ L1Seed)
    F37GeomMaster.masterValid ha henv F37GeomAnchors.p7ii

#print axioms envelope_B
#print axioms all_defined_1e37
#print axioms all_defined_final"""
    return wrap_module(
        "Cand47F37Final",
        ["Cand47SeedClose", "Cand47F37Bridge", "F37GeomAll", "F37GeomAnchors"],
        ["Mr002FormalF1.Core", "Mr002FormalF1.FiniteChecker", "Mr002FormalF1.TailContinuation", "Mr002FormalF1.F37"],
        body,
    )


def build_geom_plan(in_seed_width: int = 16, in_row_width: int = 32, leaf: int = 256, sector_fanin: int = 32) -> dict:
    batches = default_geom_batches(in_seed_width, in_row_width)
    ord_batches = [b for b in batches if b[0] >= 1]
    sectors = [ord_batches[i : i + sector_fanin] for i in range(0, len(ord_batches), sector_fanin)]
    return {
        "schema": "cestnik-cand47-geom-plan/v1",
        "candidate": "cand47_S3.8M_9of9",
        "S": ecs.CAND47_S,
        "H": ecs.CAND47_H,
        "end_val": ecs.CAND47_END_VAL,
        "g0_floor": EXPECTED_FLOOR,
        "target_B": str(B),
        "final_D_succ": str(FINAL_D_SUCC_BOUND),
        "json_sha256": ecs.CAND47_JSON_SHA256,
        "total_blocks": EXPECTED_BLOCKS,
        "ordinary_blocks": EXPECTED_BLOCKS - 1,
        "exceptional_blocks": [0],
        "leaf_size": leaf,
        "in_seed_width": in_seed_width,
        "in_row_width": in_row_width,
        "batches": [{"name": f"F37GeomB{l}_{r}", "start": l, "stop": r, "count": r - l} for l, r in batches],
        "sectors": [{"name": f"F37GeomSec{i}_{sb[0][0]}_{sb[-1][1]}", "start": sb[0][0], "stop": sb[-1][1], "batch_count": len(sb)} for i, sb in enumerate(sectors)],
        "final_modules": ["F37GeomAll", "F37GeomAnchors", "Cand47F37Final"],
    }


F37_GEOM_SEED_REF_HELPERS = "open Mr002FormalF1.Core Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay\n\nprivate theorem headerParts {f l : Array Nat} (h : checkVisitHeader f l = .ok ()) :\n    checkMonotoneArray f 0 f.size \"first_monotone\" = .ok () \u2227\n    checkMonotoneArray l 0 l.size \"lastLe_monotone\" = .ok () := by\n  unfold checkVisitHeader at h\n  dsimp only [Bind.bind, Except.bind] at h\n  split at h\n  \u00b7 contradiction\n  \u00b7 split at h\n    \u00b7 contradiction\n    \u00b7 generalize hf : checkMonotoneArray f 0 f.size \"first_monotone\" = w at h\n      cases w with\n      | error _ => contradiction\n      | ok u => cases u; exact \u27e8rfl, h\u27e9\n\nprivate theorem toMono {ar : Array Nat} {s : String}\n    (h : checkMonotoneArray ar 0 ar.size s = .ok ()) :\n    \u2200 {i j : Nat}, i \u2264 j \u2192 j < ar.size \u2192 ar[i]! \u2264 ar[j]! :=\n  monotone_of_adj (fun k hk => checkMonotoneArray_sound ar s 0 ar.size h k\n    (Nat.zero_le k) (by omega) hk)\n\nprivate theorem seedLowLocal {t v : Nat} (hv : v \u2264 2202)\n    (hPrev : v = 0 \u2228 Cand47FastVisit.lTree.get (v-1) 12 < t)\n    (hNext : 2202 \u2264 v \u2228 t \u2264 Cand47FastVisit.lTree.get v 12) :\n    min (bisectLeft Cand47Summary.lastA t) 2202 = v := by\n  have hs := bisectLeft_spec t (toMono (headerParts Cand47Summary.headerOK).2)\n  have hvle : v \u2264 bisectLeft Cand47Summary.lastA t := by\n    apply Nat.le_of_not_lt\n    intro h\n    have hi : v-1 < 2221 := by omega\n    have ht := hs.2.2 (v-1) (by omega) (by rw [Cand47Summary.lastA_size]; exact hi)\n    rw [Cand47FastVisit.lst_eq _ hi] at ht\n    exact Nat.not_le_of_lt (hPrev.resolve_left (by omega)) ht\n  by_cases h : v = 2202\n  \u00b7 rw [h]; exact Nat.min_eq_right (by omega)\n  \u00b7 have hle : bisectLeft Cand47Summary.lastA t \u2264 v := by\n      apply Nat.le_of_not_lt\n      intro hh\n      have q := hs.2.1 v hh\n      rw [Cand47FastVisit.lst_eq _ (by omega)] at q\n      exact Nat.not_le_of_lt q (hNext.resolve_left (by omega))\n    rw [Nat.min_eq_left (by omega)]; omega\n\nprivate theorem seedHighLocal {t v : Nat} (hv : v < 2221)\n    (hHere : Cand47FastVisit.fTree.get v 12 \u2264 t)\n    (hNext : 2221 \u2264 v+1 \u2228 t < Cand47FastVisit.fTree.get (v+1) 12) :\n    bisectRight Cand47Summary.fstA t - 1 = v := by\n  have hs := bisectRight_spec t (toMono (headerParts Cand47Summary.headerOK).1)\n  have hsize := hs.1\n  rw [Cand47Summary.fstA_size] at hsize\n  have hlt : v < bisectRight Cand47Summary.fstA t := by\n    apply Nat.lt_of_not_le\n    intro hh\n    have q := hs.2.2 v hh (by simpa only [Cand47Summary.fstA_size] using hv)\n    rw [Cand47FastVisit.fst_eq _ hv] at q\n    omega\n  have hle : bisectRight Cand47Summary.fstA t \u2264 v+1 := by\n    apply Nat.le_of_not_lt\n    intro hh\n    have q := hs.2.1 (v+1) hh\n    rw [Cand47FastVisit.fst_eq _ (by omega)] at q\n    omega\n  omega"


def normalize_and_bundle_geom(raw_mods: Dict[str, str], bundles: Sequence[dict]) -> Dict[str, str]:
    """Apply Lean 4.37.0-rc2 geometry batch normalizations and shard bundling."""
    import re as _re

    work = dict(raw_mods)
    for name, s in list(work.items()):
        if name.startswith("F37GeomSec"):
            work[name] = s.replace(
                "open F37GeomBase Mr002TrillionShards",
                "open F37GeomBase Mr002FormalF1.FiniteChecker Mr002TrillionShards",
            )

    if "F37GeomB2081_2097" in work:
        s2081 = work["F37GeomB2081_2097"]
        def _repl_num(m):
            k = m.group(1)
            rm = _re.search(rf"(?m)^  \{{prev := row\d+, cur := row{k}, loRef := (.*?)?, hiRef := (.*?)\}}\r?$", s2081)
            lo, hi = rm.group(1) or "", rm.group(2)
            if not _re.match(r"^\.inSeed \d+$", lo) and not _re.match(r"^\.inSeed \d+$", hi):
                return m.group(0)
            lp = "exact ⟨by decide +kernel, seedLowLocal (by decide) (by decide +kernel) (by decide +kernel)⟩" if _re.match(r"^\.inSeed \d+$", lo) else "decide +kernel"
            hp = "exact ⟨by decide +kernel, seedHighLocal (by decide) (by decide +kernel) (by decide +kernel)⟩" if _re.match(r"^\.inSeed \d+$", hi) else "decide +kernel"
            return f"private theorem num{k} : data{k}.ok S target 2202 first lastLe := by\n  unfold HistoricalBlockData.ok\n  refine ⟨by decide +kernel, ?_, ?_, by decide +kernel⟩\n  · {lp}\n  · {hp}"
        s2081_p = _re.sub(r"(?m)^private theorem num(\d+) : data\1\.ok S target 2202 first lastLe := by decide \+kernel\r?$", _repl_num, s2081)
        ix = s2081_p.index("private def row")
        work["F37GeomB2081_2097"] = "import Cand47FastVisit\n" + s2081_p[:ix] + F37_GEOM_SEED_REF_HELPERS + "\n\n" + s2081_p[ix:]

    if "F37GeomB2129_2145" in work:
        s2129_p = _re.sub(
            r"(?m)^private theorem proj(\d+) : master\[\1\]! = row\1 :=\r?\n  \(F37GeomAccess\.at(\d+) (\d+) \(by decide\)\)\.trans \(by rfl\)",
            lambda m: f"private theorem proj{m.group(1)} : master[{m.group(1)}]! = row{m.group(1)} := by\n  have he := F37GeomAccess.at{m.group(2)} {m.group(3)} (by decide)\n  rw [show ({m.group(2)} + {m.group(3)} : Nat) = {m.group(1)} from rfl] at he\n  exact he.trans (by rfl)",
            work["F37GeomB2129_2145"],
        )
        s2129_p = _re.sub(
            r"(?m)^private theorem verify(\d+) : checkSingleBlock S target first lastLe master \1 = \.ok \(\) :=\r?\n  HistoricalBlockData\.realize \(b := data\1\) \(k := (\d+)\) F37GeomMaster\.masterValid\r?\n    \(by rw \[F37GeomMaster\.masterSize\]; decide\) F37GeomMaster\.initialFloor proj\2 proj\1\r?\n    ([^\r\n]+) num\1",
            lambda m: (
                f"private theorem verifyAbstract{m.group(1)} (rs : Array Segment) (hv : ValidSegs S target 2220 2219 rs)\n"
                f"    (hk : {m.group(1)} < rs.size) (hf : floorDiv rs[0]!.g0 = 2202)\n"
                f"    (hp : rs[{m.group(2)}]! = row{m.group(2)}) (hc : rs[{m.group(1)}]! = row{m.group(1)})\n"
                f"    (hl : data{m.group(1)}.loRef.boundTo rs) (hh : data{m.group(1)}.hiRef.boundTo rs) :\n"
                f"    checkSingleBlock S target first lastLe rs {m.group(1)} = .ok () :=\n"
                f"  HistoricalBlockData.realize (b := data{m.group(1)}) (k := {m.group(2)}) hv hk hf hp hc hl hh num{m.group(1)}\n"
                f"private theorem verify{m.group(1)} : checkSingleBlock S target first lastLe master {m.group(1)} = .ok () :=\n"
                f"  verifyAbstract{m.group(1)} master F37GeomMaster.masterValid (by rw [F37GeomMaster.masterSize]; decide)\n"
                f"    F37GeomMaster.initialFloor proj{m.group(2)} proj{m.group(1)} {m.group(3)}"
            ),
            s2129_p,
        )
        work["F37GeomB2129_2145"] = s2129_p

    if "F37GeomB2193_2209" in work:
        work["F37GeomB2193_2209"] = work["F37GeomB2193_2209"].replace(
            "set_option maxHeartbeats 5000000",
            "set_option maxHeartbeats 5000000\nset_option profiler true\nset_option profiler.threshold 500",
        )

    if "F37GeomB2241_2257" in work:
        s2241 = work["F37GeomB2241_2257"]
        i2 = s2241.index("private theorem span2241 :")
        j2 = s2241.index("#print axioms verified")
        nums = list(range(2241, 2257))
        work["F37GeomB2241_2257"] = (
            s2241[:i2]
            + f"theorem verified : checkAllBlocks S target first lastLe master 2241 16 = .ok () := by\n  apply checkAllBlocks_complete\n  intro k h₁ h₂\n  have hk : {' ∨ '.join(f'k = {k}' for k in nums)} := by omega\n  rcases hk with {' | '.join(['rfl']*len(nums))}\n"
            + "\n".join(f"  · exact verify{k}" for k in nums)
            + "\n"
            + s2241[j2:]
        )

    bundled_originals = set()
    for b in bundles:
        imports: List[str] = []
        parts: List[str] = []
        for mod in b["originals"]:
            bundled_originals.add(mod)
            s = work[mod]
            for m in _re.finditer(r"(?m)^import [\w.]+\r?$", s):
                imp = m.group(0).rstrip()
                if imp not in imports:
                    imports.append(imp)
            parts.append(_re.sub(r"(?m)^import [\w.]+\r?\n", "", s).strip())
        bs = "\n".join(imports) + "\n\n" + "\n\n".join(parts) + "\n"
        got = ecs.sha256_bytes(bs.encode("utf-8"))
        if got != b["sha256"]:
            raise AssertionError(f"Bundle sha mismatch for {b['name']}: {got} != {b['sha256']}")
        work[b["name"]] = bs

    for mod in bundled_originals:
        work.pop(mod, None)
    # Superseded by static F37GeomPartial (imports 5 early bundles) and static F37GeomAll (imports 17 final bundles + B5473_5475)
    for mod in ("F37GeomAll", "F37GeomSec5_2657_3681", "F37GeomSec6_3681_4705", "F37GeomSec7_4705_5475"):
        work.pop(mod, None)
    return work


def generate_final_cand47_geom(
    bundles_path: Path,
    cand47_json: Optional[Path] = None,
    in_seed_width: int = 16,
    in_row_width: int = 32,
    leaf: int = 256,
) -> Tuple[Dict[str, str], bytes]:
    """Generate the 236 closed F37Geom modules and candidate JSON bytes."""
    J, first, last_le, rows = load_verified_cand47_payload(cand47_json)
    json_bytes = (json.dumps(J, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")
    batches = default_geom_batches(in_seed_width, in_row_width)
    raw_mods: Dict[str, str] = {}
    for mod, text in emit_master_modules(rows, leaf):
        raw_mods[mod] = text
    all_js = [j for l, r in batches for j in range(l, r)]
    insp = inspect_geometry(first, last_le, rows, all_js)
    for l, r in batches:
        mod, text = emit_block_batch_module(rows, insp["blocks"], l, r, leaf)
        raw_mods[mod] = text
    for mod, text in emit_geom_join_modules(batches):
        raw_mods[mod] = text
    mod_a, text_a = emit_anchors_module(rows, insp["anchors"], leaf)
    raw_mods[mod_a] = text_a
    bundles = json.loads(bundles_path.read_text(encoding="utf-8"))
    final_mods = normalize_and_bundle_geom(raw_mods, bundles)
    return final_mods, json_bytes


def write_or_stream(out_dir: Optional[Path], stdout_jsonl: bool, name: str, lean: str, emitted: Dict[str, dict]) -> None:
    raw = lean.encode("utf-8")
    digest = ecs.sha256_bytes(raw)
    emitted[name] = {"bytes": len(raw), "sha256": digest}
    if stdout_jsonl:
        print(json.dumps({"name": name, "sha256": digest, "lean": lean}, ensure_ascii=True, separators=(",", ":")))
    elif out_dir is not None:
        out_dir.mkdir(parents=True, exist_ok=True)
        path = out_dir / f"{name}.lean"
        if path.exists() and path.read_bytes() != raw:
            raise FileExistsError(f"Refusing to overwrite {path} with differing bytes")
        path.write_bytes(raw)


def main() -> None:
    ap = argparse.ArgumentParser(description="Deterministic Cand47 5475-block geometry Lean emitter")
    ap.add_argument("--mode", choices=("plan", "master", "blocks", "join", "anchors", "final", "all", "emit-json"), required=True)
    ap.add_argument("--cand47-json", type=Path, default=None, help="Optional pinned cand47_S3.8M_9of9.json")
    ap.add_argument("--out-dir", type=Path, default=None)
    ap.add_argument("--plan-out", type=Path, default=None)
    ap.add_argument("--manifest-out", type=Path, default=None)
    ap.add_argument("--json-out", type=Path, default=None, help="Used with --mode emit-json to write cand47_S3.8M_9of9.json")
    ap.add_argument("--stdout-jsonl", action="store_true")
    ap.add_argument("--start-batch", type=int, default=0)
    ap.add_argument("--stop-batch", type=int, default=None)
    ap.add_argument("--in-seed-width", type=int, default=16)
    ap.add_argument("--in-row-width", type=int, default=32)
    ap.add_argument("--leaf", type=int, default=256)
    args = ap.parse_args()

    plan = build_geom_plan(args.in_seed_width, args.in_row_width, args.leaf)
    if args.plan_out is not None:
        args.plan_out.parent.mkdir(parents=True, exist_ok=True)
        args.plan_out.write_bytes((json.dumps(plan, indent=2) + "\n").encode("utf-8"))
    if args.mode == "plan":
        if args.plan_out is None:
            print(json.dumps(plan, indent=2))
        return

    J, first, last_le, rows = load_verified_cand47_payload(args.cand47_json)
    if args.mode == "emit-json":
        assert args.json_out is not None
        raw = (json.dumps(J, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_bytes(raw)
        print(json.dumps({"written": str(args.json_out), "bytes": len(raw), "sha256": ecs.sha256_bytes(raw)}))
        return

    emitted: Dict[str, dict] = {}
    batches = default_geom_batches(args.in_seed_width, args.in_row_width)

    if args.mode in ("master", "all"):
        for mod, text in emit_master_modules(rows, args.leaf):
            write_or_stream(args.out_dir, args.stdout_jsonl, mod, text, emitted)

    if args.mode in ("blocks", "all"):
        stop_b = len(batches) if args.stop_batch is None else min(args.stop_batch, len(batches))
        sel_batches = batches[args.start_batch : stop_b]
        sel_js = [j for l, r in sel_batches for j in range(l, r)]
        insp = inspect_geometry(first, last_le, rows, sel_js)
        for l, r in sel_batches:
            mod, text = emit_block_batch_module(rows, insp["blocks"], l, r, args.leaf)
            write_or_stream(args.out_dir, args.stdout_jsonl, mod, text, emitted)

    if args.mode in ("join", "all"):
        for mod, text in emit_geom_join_modules(batches):
            write_or_stream(args.out_dir, args.stdout_jsonl, mod, text, emitted)

    if args.mode in ("anchors", "all"):
        insp_a = inspect_geometry(first, last_le, rows, [])
        mod, text = emit_anchors_module(rows, insp_a["anchors"], args.leaf)
        write_or_stream(args.out_dir, args.stdout_jsonl, mod, text, emitted)

    if args.mode in ("final", "all"):
        mod, text = emit_final_theorem_module()
        write_or_stream(args.out_dir, args.stdout_jsonl, mod, text, emitted)

    if args.manifest_out is not None:
        args.manifest_out.parent.mkdir(parents=True, exist_ok=True)
        args.manifest_out.write_bytes((json.dumps({
            "mode": args.mode,
            "module_count": len(emitted),
            "total_bytes": sum(v["bytes"] for v in emitted.values()),
            "modules": emitted,
        }, indent=2) + "\n").encode("utf-8"))


if __name__ == "__main__":
    main()
