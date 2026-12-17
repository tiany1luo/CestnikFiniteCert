#!/usr/bin/env python3
"""
Deterministic Lean 4.37.0-rc2 seed/master/batch source generator for `cand47_S3.8M_9of9`.

Target architecture: word-batch 16-lane page-tree certificate
(`WordBatchCore`, `WBSound`, `WBCandidate.candidateGroup16`, `WBTreeBridge.packedMaster_page`).

Zero Lean execution, zero third-party packages. Does NOT hardcode trusted masks
(all masks are generated on the fly inside Lean via `candidateGroup16` and checked by
the verified `checkWordBatchWindow` theorem `WBEnv.window_sound`).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import struct
from itertools import accumulate
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

CAND47_S = 3_800_000
CAND47_H = 2220
CAND47_END_VAL = 2219
CAND47_N_VIS = 2221
CAND47_JSON_SHA256 = "649defe22336d6689302a0df690f7c95b943d3153c75d2c82c7c7c05f6c48a49"
CAND47_SEED_LE32_SHA256 = "51234861553c505fd64bcd205a6b700e9c45824ac6960eb8550bc8d5a548162f"
CAND47_FIRST_SHA256 = "b76e7ec776b1b32909037483e5a627e851f328a2d14cb2a85c1fac3694832335"
CAND47_LASTLE_SHA256 = "e4217ad8b0854a4326ed2b1acf7f2f71ed3d7eb39e9be3c8b624d91791cc7215"
SEED23_S = 100_000
SEED23_LE32_SHA256 = "0fa3f3aeddd99c740fb6d0c5c0e4fd1fc3eb418cca4061997242b505ecb0e985"

WORD_BITS = 16
PAGE_EXP = 12
PAGE_LEN = 1 << PAGE_EXP  # 4096
TREE_PAGE_EXP = 10  # 1024 page slots -> total height 22
NUM_PAGES = (CAND47_S + 1 + PAGE_LEN - 1) // PAGE_LEN  # 928 (pages 0..927)
TOTAL_SLOTS = 1 << TREE_PAGE_EXP  # 1024

def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def le32_sha256(vals: Sequence[int]) -> str:
    return hashlib.sha256(struct.pack(f"<{len(vals)}I", *vals)).hexdigest()


def compute_cestnik_seed(S: int = CAND47_S) -> List[int]:
    a = [0]
    for n in range(S):
        cur = a[n]
        if not (0 <= cur <= n):
            raise ValueError(f"inner index out of bounds at n={n}: {cur}")
        sq = a[cur] * a[cur]
        if sq > n:
            raise ValueError(f"negative jump at n={n}: sq={sq}")
        a.append(1 + a[n - sq])
    return a


def compute_visits(a: Sequence[int]) -> Tuple[List[int], List[int]]:
    first: List[int] = []
    last: List[int] = []
    for t, v in enumerate(a):
        if v < 0 or v > len(first):
            raise ValueError(f"non-contiguous value {v} at {t}")
        if v == len(first):
            first.append(t)
            last.append(t)
        else:
            last[v] = t
    return first, list(accumulate(last, max))


def load_verified_cand47_seed(cand47_json: Optional[Path] = None) -> Tuple[List[int], List[int], List[int]]:
    a = compute_cestnik_seed(CAND47_S)
    first, last_le = compute_visits(a)
    if len(a) != CAND47_S + 1 or a[-1] != CAND47_END_VAL:
        raise ValueError("unexpected seed length or terminal value")
    if len(first) != CAND47_N_VIS or len(last_le) != CAND47_N_VIS:
        raise ValueError("unexpected visit summary size")
    if le32_sha256(a) != CAND47_SEED_LE32_SHA256:
        raise ValueError("seed LE32 SHA-256 mismatch")
    f_sha = sha256_bytes(json.dumps(first, separators=(",", ":")).encode("utf-8"))
    l_sha = sha256_bytes(json.dumps(last_le, separators=(",", ":")).encode("utf-8"))
    if f_sha != CAND47_FIRST_SHA256 or l_sha != CAND47_LASTLE_SHA256:
        raise ValueError("summary array SHA-256 mismatch")
    if le32_sha256(a[: SEED23_S + 1]) != SEED23_LE32_SHA256:
        raise ValueError("Seed23 prefix SHA-256 mismatch")
    if cand47_json is not None:
        raw = cand47_json.read_bytes()
        if sha256_bytes(raw) != CAND47_JSON_SHA256:
            raise ValueError(f"{cand47_json} SHA-256 mismatch against {CAND47_JSON_SHA256}")
        j = json.loads(raw.decode("utf-8"))
        if int(j["seed_end"]) != CAND47_S or j["first"] != first or j["lastLe"] != last_le:
            raise ValueError("cand47 JSON summary mismatch")
    return a, first, last_le


def pack_page_word(vals: Sequence[int]) -> int:
    if len(vals) > PAGE_LEN:
        raise ValueError(f"too many page entries: {len(vals)}")
    padded = list(vals) + [0] * (PAGE_LEN - len(vals))
    acc = 0
    for j, v in enumerate(padded):
        if v < 0 or v >= (1 << WORD_BITS):
            raise ValueError(f"value {v} out of {WORD_BITS}-bit range")
        acc |= int(v) << (WORD_BITS * j)
    return acc


def balanced_tree_expr(items: Sequence[str], comb_fn) -> str:
    if len(items) == 1:
        return items[0]
    mid = len(items) // 2
    return comb_fn(balanced_tree_expr(items[:mid], comb_fn), balanced_tree_expr(items[mid:], comb_fn))


def build_zero_collapsing_ntree(slot_exprs: Sequence[Optional[str]], leaf_h: int) -> str:
    """
    Build balanced NTree over `2^d` slots where `None` means `zeroTree leaf_h`.
    Adjacent zero subtrees collapse cleanly to `(zeroTree (leaf_h + lvl))`.
    Active paths remain strictly `NTree.node` constructors.
    """
    n = len(slot_exprs)
    assert n > 0 and (n & (n - 1)) == 0
    cur: List[Optional[str]] = list(slot_exprs)
    depth = 0
    while len(cur) > 1:
        nxt: List[Optional[str]] = []
        sub_h = leaf_h + depth
        for l_s, r_s in zip(cur[0::2], cur[1::2]):
            if l_s is None and r_s is None:
                nxt.append(None)
            else:
                ls = l_s if l_s is not None else f"(zeroTree {sub_h})"
                rs = r_s if r_s is not None else f"(zeroTree {sub_h})"
                nxt.append(f"(NTree.node {ls} {rs})")
        cur = nxt
        depth += 1
    return cur[0] if cur[0] is not None else f"(zeroTree {leaf_h + depth})"


def batch_ranges(batch_pages: int = 16) -> List[Tuple[int, int]]:
    """
    Partition pages `[25, 928)` (`[102400, 3800000)` steps, `[102400, 3800001)` visits).
    First batch aligns at page `32` (`[25, 32)` when `batch_pages >= 7`) so chunk boundaries
    `32*c` minimize cross-chunk imports for all subsequent batches.
    """
    if not (1 <= batch_pages <= 64):
        raise ValueError("batch_pages must be in [1, 64]")
    ranges: List[Tuple[int, int]] = []
    if 25 < 32 and batch_pages >= 7:
        ranges.append((25, 32))
        cur = 32
    else:
        cur = 25
    while cur < NUM_PAGES:
        nxt = min(cur + batch_pages, NUM_PAGES)
        ranges.append((cur, nxt))
        cur = nxt
    return ranges


def chunk_for_page(k: int, chunk_pages: int = 32) -> int:
    return k // chunk_pages


def page_step_range(k: int) -> Tuple[int, int]:
    base = k * PAGE_LEN
    if k == 24:
        return SEED23_S, 25 * PAGE_LEN
    if k == 927:
        return base, CAND47_S
    return base, base + PAGE_LEN


def page_visit_range(k: int) -> Tuple[int, int]:
    base = k * PAGE_LEN
    if k == 24:
        return SEED23_S + 1, 25 * PAGE_LEN
    if k == 927:
        return base, CAND47_S + 1
    return base, base + PAGE_LEN


def emit_chunk_module(a: Sequence[int], cc: int, chunk_pages: int = 32) -> Tuple[str, str]:
    assert chunk_pages == 32, "32 pages per chunk keeps height 5 + band height 3 + master height 2 = 10"
    mod = f"Cand47Chunk{cc:02d}"
    start_p = cc * chunk_pages
    stop_p = min(start_p + chunk_pages, NUM_PAGES)
    active_pages = [k for k in range(start_p, stop_p) if k >= 24]
    lines = [
        "import WordBatchCore",
        "",
        f"namespace {mod}",
        "open Mr002F37SeedPilot Mr002F37WordBatch",
        "set_option autoImplicit false",
        "",
    ]
    slot_exprs: List[Optional[str]] = [None] * chunk_pages
    for k in active_pages:
        lo = k * PAGE_LEN
        hi = min(lo + PAGE_LEN, CAND47_S + 1)
        word = pack_page_word(a[lo:hi])
        lines.append(f"def d{k} : Nat := {word:#x}")
        lines.append(f"def p{k} : NTree := packedBits 16 d{k} 12")
        lines.append(f"theorem head{k} : laneAt 16 d{k} 0 = {a[lo]} := by decide +kernel")
        if k == 927:
            lines.append("theorem tailVal927 : laneAt 16 d927 3008 = 2219 := by decide +kernel")
        slot_exprs[k - start_p] = f"p{k}"
    chunk_expr = build_zero_collapsing_ntree(slot_exprs, PAGE_EXP)
    lines += [
        f"def chunkTree : NTree := {chunk_expr}",
        f"end {mod}",
        "",
    ]
    return mod, "\n".join(lines)


def emit_band_module(b: int) -> Tuple[str, str]:
    """Each Band covers 8 Chunks = 256 pages (height 20)."""
    mod = f"Cand47Band{b}"
    chunks = [8 * b + r for r in range(8)]
    active_chunks = [c for c in chunks if c * 32 < NUM_PAGES]
    imports = [f"import Cand47Chunk{c:02d}" for c in active_chunks]
    slots: List[Optional[str]] = [
        f"Cand47Chunk{c:02d}.chunkTree" if c in active_chunks else None for c in chunks
    ]
    band_expr = build_zero_collapsing_ntree(slots, 17)
    lines = [
        *imports,
        "",
        f"namespace {mod}",
        "open Mr002FormalF1.FiniteChecker Mr002F37SeedPilot",
        "set_option autoImplicit false",
        f"def bandTree : NTree := {band_expr}",
        f"end {mod}",
        "",
    ]
    return mod, "\n".join(lines)


def emit_master_module() -> Tuple[str, str]:
    mod = "Cand47Master"
    lines = [
        "import WBTreeBridge",
        "import Cand47Band0",
        "import Cand47Band1",
        "import Cand47Band2",
        "import Cand47Band3",
        "",
        f"namespace {mod}",
        "open Mr002FormalF1.Core Mr002FormalF1.FiniteChecker Mr002F37SeedPilot Mr002F37WordBatch",
        "set_option autoImplicit false",
        "set_option maxRecDepth 8192",
        "",
        "def tree : NTree :=",
        "  NTree.node (NTree.node Cand47Band0.bandTree Cand47Band1.bandTree)",
        "             (NTree.node Cand47Band2.bandTree Cand47Band3.bandTree)",
        "",
        "def seed (i : Nat) : Nat := packedMaster tree 10 i",
        "",
        "theorem old (i : Nat) (hi : i ≤ 100000) : seed i = Seed23.seed i :=",
        "  packedMaster_old tree 10 i hi",
        "",
        "theorem low (v : Nat) (hv : v < 2221) : seed v = Cand47LowPrefix.lowTree.get v 12 :=",
        "  Cand47Reuse.low_eq_of_eq old v hv",
        "",
        "#print axioms old",
        "#print axioms low",
        f"end {mod}",
        "",
    ]
    return mod, "\n".join(lines)


def emit_pages_module(b: int) -> Tuple[str, str]:
    mod = f"Cand47Pages{b}"
    p_lo = max(24, b * 256)
    p_hi = min((b + 1) * 256, NUM_PAGES)
    lines = [
        "import Cand47Master",
        "",
        f"namespace {mod}",
        "open Mr002FormalF1.FiniteChecker Mr002F37SeedPilot Mr002F37WordBatch Cand47Master",
        "set_option autoImplicit false",
        "set_option maxRecDepth 8192",
        "",
    ]
    for k in range(p_lo, p_hi):
        cc = chunk_for_page(k)
        cmod = f"Cand47Chunk{cc:02d}"
        if k == 24:
            lines += [
                "private theorem overlapScan24 :",
                "    checkTreePrefixEq Seed23.seed 98304 1697 Cand47Chunk00.p24 12 = true := by",
                "  decide +kernel",
                "",
                "theorem p24 (j : Nat) (hj : j < 4096) :",
                "    Cand47Master.seed (24 * 4096 + j) = laneAt 16 Cand47Chunk00.d24 j := by",
                "  by_cases hh : j < 1697",
                "  · rw [Cand47Master.old (24 * 4096 + j) (by omega)]",
                "    have hchk := checkTreePrefixEq_sound (f := Seed23.seed) (base := 98304) (cnt := 1697)",
                "      (t := Cand47Chunk00.p24) (h := 12) (by decide) (by decide) overlapScan24 j hh",
                "    rw [show (24 * 4096 : Nat) = 98304 from rfl]",
                "    exact hchk.trans (packedBits_lane 16 Cand47Chunk00.d24 12 j hj)",
                "  · unfold Cand47Master.seed packedMaster",
                "    rw [ite_eq_right (by omega)]",
                "    have he := get_subtreeAt 10 12 24 j Cand47Master.tree (by decide) (by decide) hj",
                "    rw [show (1 <<< 12 : Nat) = 4096 from rfl] at he",
                "    rw [show subtreeAt Cand47Master.tree 10 24 = Cand47Chunk00.p24 from rfl] at he",
                "    exact he.trans (packedBits_lane 16 Cand47Chunk00.d24 12 j hj)",
                "",
            ]
        else:
            lines += [
                f"theorem p{k} : ∀ j < 4096, Cand47Master.seed ({k} * 4096 + j) = laneAt 16 {cmod}.d{k} j :=",
                f"  packedMaster_page Cand47Master.tree 10 {k} {cmod}.d{k}",
                "    (by decide) (by decide) (by decide)",
                f"    (show subtreeAt Cand47Master.tree 10 {k} = {cmod}.p{k} from rfl)",
            ]
    if b == 3:
        lines += [
            "",
            "theorem finalValue : Cand47Master.seed 3800000 = 2219 :=",
            "  (p927 3008 (by decide)).trans Cand47Chunk28.tailVal927",
            "#print axioms finalValue",
        ]
    lines += [f"end {mod}", ""]
    return mod, "\n".join(lines)


def emit_seed_seam_module() -> Tuple[str, str]:
    mod = "Cand47SeedSeam"
    lines = [
        "import WBRealSeam",
        "import Cand47Pages0",
        "",
        f"namespace {mod}",
        "open Mr002FormalF1.Core Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay",
        "open Mr002F37SeedPilot Mr002F37WordBatch Cand47Summary",
        "set_option autoImplicit false",
        "set_option maxRecDepth 8192",
        "",
        "private theorem eq_d24 : Cand47Chunk00.d24 = WBDataPage24.pageData := by decide +kernel",
        "private theorem eq_d25 : Cand47Chunk00.d25 = WBDataPage25.pageData := by decide +kernel",
        "",
        "theorem agree_102400 (i : Nat) (hi : i ≤ 102400) :",
        "    Cand47Master.seed i = WBRealSeam.seed i := by",
        "  by_cases h1 : i ≤ 100000",
        "  · exact (Cand47Master.old i h1).trans (WBRealSeam.old i h1).symm",
        "  · by_cases h2 : i < 102400",
        "    · have eqi : i = 24 * 4096 + (i - 98304) := by omega",
        "      have hm := Cand47Pages0.p24 (i - 98304) (by omega)",
        "      rw [← eqi, eq_d24] at hm",
        "      unfold WBRealSeam.seed",
        "      rw [ite_eq_right h1, ite_eq_left h2]",
        "      exact hm",
        "    · have eqi : i = 102400 := by omega",
        "      subst eqi",
        "      have hm := Cand47Pages0.p25 0 (by decide)",
        "      rw [show (25 * 4096 + 0 : Nat) = 102400 from rfl, eq_d25] at hm",
        "      unfold WBRealSeam.seed",
        "      rw [ite_eq_right (by omega), ite_eq_right (by omega), show (102400 - 102400 : Nat) = 0 from rfl]",
        "      exact hm",
        "",
        "theorem prefix102400 : Prefix Cand47Master.seed 102400 :=",
        "  prefix_copy_core WBRealSeam.closedPrefix agree_102400",
        "",
        "theorem visits102400 : checkVisitsEntries Cand47Master.seed fstA lastA 0 102400 = .ok () := by",
        "  have htail : checkVisitsEntries Cand47Master.seed fstA lastA 100001 2399 = .ok () := by",
        "    apply entriesComplete",
        "    intro i hi1 hi2",
        "    have vs := checkVisitsEntries_sound WBRealSeam.seed fstA lastA 100001 2399",
        "      WBRealSeam.part.2 i hi1 hi2",
        "    rwa [agree_102400 i (by omega)]",
        "  exact joinVisits (lo := 0) (mid := 100001) (hi := 102400)",
        "    (Cand47Reuse.visits_100001_of_eq Cand47Master.old) htail",
        "",
        "#print axioms prefix102400",
        "#print axioms visits102400",
        f"end {mod}",
        "",
    ]
    return mod, "\n".join(lines)


def emit_batch_module(a: Sequence[int], lo_page: int, hi_page: int) -> Tuple[str, str]:
    assert 25 <= lo_page < hi_page <= NUM_PAGES
    mod = f"WBSeedBatch_{lo_page}_{hi_page}"
    chunks_needed = sorted({chunk_for_page(k) for k in range(lo_page - 1, hi_page)})
    imports = ["import WBCandidate", "import WBTreeBridge"] + [
        f"import Cand47Chunk{c:02d}" for c in chunks_needed
    ]
    lines = [
        *imports,
        "",
        f"namespace {mod}",
        "open Mr002FormalF1.Core Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay",
        "open Mr002F37SeedPilot Mr002F37WordBatch Cand47Summary",
        "set_option autoImplicit false",
        "set_option maxRecDepth 8192",
        "",
    ]
    step_start = lo_page * PAGE_LEN
    step_stop = CAND47_S if hi_page == NUM_PAGES else hi_page * PAGE_LEN
    visit_stop = (CAND47_S + 1) if hi_page == NUM_PAGES else hi_page * PAGE_LEN

    for k in range(lo_page, hi_page):
        prev_mod = f"Cand47Chunk{chunk_for_page(k - 1):02d}"
        cur_mod = f"Cand47Chunk{chunk_for_page(k):02d}"
        cur_base = k * PAGE_LEN
        s_hi = (CAND47_S - cur_base) if k == 927 else PAGE_LEN
        v_hi = (CAND47_S + 1 - cur_base) if k == 927 else PAGE_LEN
        act_hi = v_hi
        labels = sorted(set(a[cur_base : cur_base + act_hi]))
        edge_next = 0 if k == 927 else int(a[(k + 1) * PAGE_LEN])
        lbl_str = ", ".join(map(str, labels))
        lines += [
            f"private def win{k} : WordBatchWindow :=",
            f"  {{ w := 16, winExp := 12, prevLen := 4096, curBase := {cur_base}",
            f"    prevData := {prev_mod}.d{k - 1}, curData := {cur_mod}.d{k}, edgeNext := {edge_next}",
            f"    numVisits := 2221, stepLoOff := 0, stepHiOff := {s_hi}, visitLoOff := 0, visitHiOff := {v_hi} }}",
            f"private def env{k} : WBEnv :=",
            f"  ⟨Cand47LowPrefix.lowTree, Cand47FastVisit.fTree, Cand47FastVisit.lTree, 12, 12, win{k}⟩",
            f"private def groups{k} : List BatchGroup :=",
            f"  [{lbl_str}].map (candidateGroup16 win{k})",
            f"private theorem ok{k} :",
            f"    checkWordBatchWindow Cand47LowPrefix.lowTree Cand47FastVisit.fTree Cand47FastVisit.lTree 12 12 win{k} groups{k} = true := by",
            "  decide +kernel",
            "",
        ]

    # Single unified theorem parameterized by a and per-page equalities [lo_page-1 .. hi_page-1] + boundary edge
    page_params = [
        f"(p{k} : ∀ j < 4096, a ({k} * 4096 + j) = laneAt 16 Cand47Chunk{chunk_for_page(k):02d}.d{k} j)"
        for k in range(lo_page - 1, hi_page)
    ]
    if hi_page < NUM_PAGES:
        next_edge_val = int(a[hi_page * PAGE_LEN])
        page_params.append(f"(hEdge : a ({hi_page} * 4096) = {next_edge_val})")

    lines += [
        "theorem verified (a : Nat → Nat)",
        "    (hlo : ∀ i ≤ 100000, a i = Seed23.seed i)",
        *[f"    {p}" for p in page_params],
        "    :",
        f"    (∀ n, {step_start} ≤ n → n < {step_stop} → Step a n) ∧",
        f"    checkVisitsEntries a fstA lastA {step_start} {visit_stop - step_start} = .ok () := by",
    ]
    for k in range(lo_page, hi_page):
        cur_mod = f"Cand47Chunk{chunk_for_page(k):02d}"
        cur_base = k * PAGE_LEN
        prev_base = (k - 1) * PAGE_LEN
        s_end = CAND47_S if k == 927 else cur_base + PAGE_LEN
        v_end = (CAND47_S + 1) if k == 927 else cur_base + PAGE_LEN
        if k == 927:
            edge_tac = "fun h => by change 3008 = 4096 at h; contradiction"
        elif k + 1 < hi_page:
            n_mod = f"Cand47Chunk{chunk_for_page(k + 1):02d}"
            edge_tac = (
                f"fun _ => by change a ({k + 1} * 4096) = {a[(k + 1) * PAGE_LEN]}; "
                f"exact (p{k + 1} 0 (by decide)).trans {n_mod}.head{k + 1}"
            )
        else:
            edge_tac = f"fun _ => by change a ({hi_page} * 4096) = {a[hi_page * PAGE_LEN]}; exact hEdge"
        lines += [
            f"  have seg{k} :",
            f"      (∀ n, {cur_base} ≤ n → n < {s_end} → Step a n) ∧",
            f"      checkVisitsEntries a fstA lastA {cur_base} {v_end - cur_base} = .ok () := by",
            f"    have hb : env{k}.Binding a fstA lastA {prev_base} :=",
            "      ⟨Cand47Reuse.low_eq_of_eq hlo, Cand47FastVisit.fst_eq, Cand47FastVisit.lst_eq,",
            "        fstA_size, lastA_size, rfl, p" + f"{k - 1},",
            f"        fun j hj _ => by change j < 4096 at hj; change a ({k} * 4096 + j) = laneAt 16 {cur_mod}.d{k} j; exact p{k} j hj,",
            f"        {edge_tac}⟩",
            f"    exact WBEnv.window_sound env{k} groups{k} hb ok{k}",
        ]

    # Balanced tree combination of [lo_page .. hi_page)
    def build_comb(ks: Sequence[int]) -> Tuple[int, int, int, str]:
        if len(ks) == 1:
            k = ks[0]
            sb = k * PAGE_LEN
            se = CAND47_S if k == 927 else (k + 1) * PAGE_LEN
            ve = (CAND47_S + 1) if k == 927 else (k + 1) * PAGE_LEN
            return sb, se, ve, f"seg{k}"
        mid = len(ks) // 2
        ls, le_s, le_v, lexpr = build_comb(ks[:mid])
        rs, re_s, re_v, rexpr = build_comb(ks[mid:])
        assert le_s == rs and le_v == rs
        comb = f"⟨steps_link {lexpr}.1 {rexpr}.1, joinVisits (lo := {ls}) (mid := {rs}) (hi := {re_v}) {lexpr}.2 {rexpr}.2⟩"
        return ls, re_s, re_v, comb

    _, _, _, final_expr = build_comb(list(range(lo_page, hi_page)))
    lines += [
        f"  exact {final_expr}",
        "",
        "#print axioms verified",
        f"end {mod}",
        "",
    ]
    return mod, "\n".join(lines)


def emit_sector_join_module(a: Sequence[int], sector_idx: int, sector_batches: Sequence[Tuple[int, int]]) -> Tuple[str, str]:
    """Combine verified batch modules in sector `0..3` directly on `Cand47Master.seed`."""
    mod = f"Cand47SeedJoin{sector_idx}"
    assert sector_batches
    lo_page = sector_batches[0][0]
    hi_page = sector_batches[-1][1]
    page_mods = sorted({p // 256 for p in range(lo_page - 1, min(hi_page + 1, NUM_PAGES))})
    imports = ["import Cand47Master"] + [f"import Cand47Pages{m}" for m in page_mods] + [
        f"import WBSeedBatch_{l}_{r}" for l, r in sector_batches
    ]
    step_start = lo_page * PAGE_LEN
    step_stop = CAND47_S if hi_page == NUM_PAGES else hi_page * PAGE_LEN
    visit_stop = (CAND47_S + 1) if hi_page == NUM_PAGES else hi_page * PAGE_LEN
    lines = [
        *imports,
        "",
        f"namespace {mod}",
        "open Mr002FormalF1.Core Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay",
        "open Mr002F37SeedPilot Cand47Summary",
        "set_option autoImplicit false",
        "set_option maxRecDepth 8192",
        "",
        "theorem verified :",
        f"    (∀ n, {step_start} ≤ n → n < {step_stop} → Step Cand47Master.seed n) ∧",
        f"    checkVisitsEntries Cand47Master.seed fstA lastA {step_start} {visit_stop - step_start} = .ok () := by",
    ]
    for idx, (bl, br) in enumerate(sector_batches):
        bmod = f"WBSeedBatch_{bl}_{br}"
        bs = bl * PAGE_LEN
        be = CAND47_S if br == NUM_PAGES else br * PAGE_LEN
        ve = (CAND47_S + 1) if br == NUM_PAGES else br * PAGE_LEN
        args = ["Cand47Master.seed", "Cand47Master.old"] + [
            f"Cand47Pages{k // 256}.p{k}" for k in range(bl - 1, br)
        ]
        if br < NUM_PAGES:
            cmod = f"Cand47Chunk{chunk_for_page(br):02d}"
            pmod = f"Cand47Pages{br // 256}"
            args.append(f"(by simpa only [Nat.add_zero] using ({pmod}.p{br} 0 (by decide)).trans {cmod}.head{br} : Cand47Master.seed ({br} * 4096) = {a[br * PAGE_LEN]})")
        lines += [
            f"  have b{idx} :",
            f"      (∀ n, {bs} ≤ n → n < {be} → Step Cand47Master.seed n) ∧",
            f"      checkVisitsEntries Cand47Master.seed fstA lastA {bs} {ve - bs} = .ok () :=",
            f"    {bmod}.verified " + " ".join(args),
        ]

    def build_comb(idxs: Sequence[int]) -> Tuple[int, int, int, str]:
        if len(idxs) == 1:
            i = idxs[0]
            bl, br = sector_batches[i]
            return bl * PAGE_LEN, (CAND47_S if br == NUM_PAGES else br * PAGE_LEN), ((CAND47_S + 1) if br == NUM_PAGES else br * PAGE_LEN), f"b{i}"
        mid = len(idxs) // 2
        ls, le_s, _, lexpr = build_comb(idxs[:mid])
        rs, re_s, re_v, rexpr = build_comb(idxs[mid:])
        assert le_s == rs
        return ls, re_s, re_v, f"⟨steps_link {lexpr}.1 {rexpr}.1, joinVisits (lo := {ls}) (mid := {rs}) (hi := {re_v}) {lexpr}.2 {rexpr}.2⟩"

    _, _, _, fexpr = build_comb(list(range(len(sector_batches))))
    lines += [
        f"  exact {fexpr}",
        "",
        "#print axioms verified",
        f"end {mod}",
        "",
    ]
    return mod, "\n".join(lines)


def emit_seed_close_module(sector_specs: Sequence[Tuple[int, int, int]]) -> Tuple[str, str]:
    mod = "Cand47SeedClose"
    imports = ["import Cand47SeedSeam", "import Cand47Pages3"] + [
        f"import Cand47SeedJoin{s}" for s, _, _ in sector_specs
    ]
    lines = [
        *imports,
        "",
        f"namespace {mod}",
        "open Mr002FormalF1.Core Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay",
        "open Mr002F37SeedPilot Cand47Summary",
        "set_option autoImplicit false",
        "set_option maxRecDepth 8192",
        "",
        "private theorem restVerified :",
        "    (∀ n, 102400 ≤ n → n < 3800000 → Step Cand47Master.seed n) ∧",
        "    checkVisitsEntries Cand47Master.seed fstA lastA 102400 3697601 = .ok () := by",
    ]
    def comb_sec(specs: Sequence[Tuple[int, int, int]]) -> Tuple[int, int, int, str]:
        if len(specs) == 1:
            s, lp, hp = specs[0]
            return lp * PAGE_LEN, (CAND47_S if hp == NUM_PAGES else hp * PAGE_LEN), ((CAND47_S + 1) if hp == NUM_PAGES else hp * PAGE_LEN), f"Cand47SeedJoin{s}.verified"
        mid = len(specs) // 2
        ls, le_s, _, lexpr = comb_sec(specs[:mid])
        rs, re_s, re_v, rexpr = comb_sec(specs[mid:])
        assert le_s == rs
        return ls, re_s, re_v, f"⟨steps_link {lexpr}.1 {rexpr}.1, joinVisits (lo := {ls}) (mid := {rs}) (hi := {re_v}) {lexpr}.2 {rexpr}.2⟩"

    _, _, _, rest_expr = comb_sec(sector_specs)
    lines += [
        f"  exact {rest_expr}",
        "",
        "theorem seed_prefix : Prefix Cand47Master.seed 3800000 :=",
        "  prefix_join_core Cand47SeedSeam.prefix102400 (fun _ _ => rfl) restVerified.1",
        "",
        "theorem seed_visits : checkVisitsEntries Cand47Master.seed fstA lastA 0 3800001 = .ok () :=",
        "  joinVisits (lo := 0) (mid := 102400) (hi := 3800001) Cand47SeedSeam.visits102400 restVerified.2",
        "",
        "theorem seed_end : Cand47Master.seed 3800000 = 2219 :=",
        "  Cand47Pages3.finalValue",
        "",
        "theorem seed_header : checkVisitHeader fstA lastA = .ok () :=",
        "  Cand47Summary.headerOK",
        "",
        "#print axioms seed_prefix",
        "#print axioms seed_visits",
        "#print axioms seed_end",
        "#print axioms seed_header",
        f"end {mod}",
        "",
    ]
    return mod, "\n".join(lines)


def split_batches_into_sectors(batches: Sequence[Tuple[int, int]], num_sectors: int = 4) -> List[List[Tuple[int, int]]]:
    total = len(batches)
    per = (total + num_sectors - 1) // num_sectors
    return [list(batches[i : i + per]) for i in range(0, total, per)]


def build_seed_plan(batch_pages: int = 16) -> dict:
    batches = batch_ranges(batch_pages)
    sectors = split_batches_into_sectors(batches, 4)
    modules: List[dict] = []

    for c in range(29):
        start_p = c * 32
        stop_p = min((c + 1) * 32, NUM_PAGES)
        act = [k for k in range(start_p, stop_p) if k >= 24]
        modules.append({
            "name": f"Cand47Chunk{c:02d}",
            "role": "data_chunk",
            "deps": ["WordBatchCore"],
            "pages": [act[0], act[-1] + 1],
            "indices": [act[0] * PAGE_LEN, CAND47_S + 1 if act[-1] == 927 else (act[-1] + 1) * PAGE_LEN],
        })
    for b in range(4):
        c_lo, c_hi = 8 * b, min(8 * (b + 1), 29)
        modules.append({
            "name": f"Cand47Band{b}",
            "role": "master_band",
            "deps": [f"Cand47Chunk{c:02d}" for c in range(c_lo, c_hi)],
        })
    modules.append({
        "name": "Cand47Master",
        "role": "packed_master",
        "deps": ["WBTreeBridge", "Cand47Band0", "Cand47Band1", "Cand47Band2", "Cand47Band3"],
        "tree_height": 22,
        "page_level_height": 10,
    })
    for b in range(4):
        p_lo = max(24, b * 256)
        p_hi = min((b + 1) * 256, NUM_PAGES)
        modules.append({
            "name": f"Cand47Pages{b}",
            "role": "page_projections",
            "deps": ["Cand47Master"],
            "pages": [p_lo, p_hi],
            "uses_seam_overlap_on_24": (b == 0),
        })
    modules.append({
        "name": "Cand47SeedSeam",
        "role": "seam_reuse",
        "deps": ["WBRealSeam", "Cand47Pages0"],
        "steps": [0, 102400],
        "visits": [0, 102400],
        "reused_from_baseline": True,
    })
    for bl, br in batches:
        chunks = sorted({chunk_for_page(k) for k in range(bl - 1, br)})
        bs = bl * PAGE_LEN
        be = CAND47_S if br == NUM_PAGES else br * PAGE_LEN
        ve = (CAND47_S + 1) if br == NUM_PAGES else br * PAGE_LEN
        modules.append({
            "name": f"WBSeedBatch_{bl}_{br}",
            "role": "word_batch_shard",
            "deps": ["WBCandidate", "WBTreeBridge"] + [f"Cand47Chunk{c:02d}" for c in chunks],
            "pages": [bl, br],
            "steps": [bs, be],
            "visits": [bs, ve],
            "step_count": be - bs,
            "visit_count": ve - bs,
        })
    sector_specs = []
    for idx, sb in enumerate(sectors):
        bl, br = sb[0][0], sb[-1][1]
        bs = bl * PAGE_LEN
        be = CAND47_S if br == NUM_PAGES else br * PAGE_LEN
        ve = (CAND47_S + 1) if br == NUM_PAGES else br * PAGE_LEN
        pmods = [f"Cand47Pages{m}" for m in sorted({p // 256 for p in range(bl - 1, min(br + 1, NUM_PAGES))})]
        modules.append({
            "name": f"Cand47SeedJoin{idx}",
            "role": "sector_join",
            "deps": ["Cand47Master"] + pmods + [f"WBSeedBatch_{l}_{r}" for l, r in sb],
            "pages": [bl, br],
            "steps": [bs, be],
            "visits": [bs, ve],
        })
        sector_specs.append((idx, bl, br))
    modules.append({
        "name": "Cand47SeedClose",
        "role": "final_seed_close",
        "deps": ["Cand47SeedSeam", "Cand47Pages3"] + [f"Cand47SeedJoin{i}" for i, _, _ in sector_specs],
        "steps": [0, CAND47_S],
        "visits": [0, CAND47_S + 1],
        "terminal_value": CAND47_END_VAL,
    })

    warmup_batches = [f"WBSeedBatch_{l}_{r}" for l, r in batches[:3]]
    return {
        "schema": "cestnik-cand47-seed-plan/v1",
        "candidate": "cand47_S3.8M_9of9",
        "S": CAND47_S,
        "end_val": CAND47_END_VAL,
        "n_vis": CAND47_N_VIS,
        "architecture": "word-batch-16-page-tree",
        "digests": {
            "json_sha256": CAND47_JSON_SHA256,
            "seed_le32_sha256": CAND47_SEED_LE32_SHA256,
            "first_sha256": CAND47_FIRST_SHA256,
            "lastLe_sha256": CAND47_LASTLE_SHA256,
            "seed23_le32_sha256": SEED23_LE32_SHA256,
        },
        "batch_pages": batch_pages,
        "total_chunks": 29,
        "total_batches": len(batches),
        "b1_warmup_recommended": {
            "prereq": ["Cand47Chunk00", "Cand47Chunk01", "Cand47Chunk02", "Cand47Master", "Cand47Pages0", "Cand47SeedSeam"],
            "batches": warmup_batches,
            "steps_covered": [batches[0][0] * PAGE_LEN, batches[min(2, len(batches) - 1)][1] * PAGE_LEN],
        },
        "overlap_vs_new_note": {
            "reused_no_replay": {"steps": [0, 102400], "visits": [0, 102400]},
            "word_batch_covered": {"steps": [102400, CAND47_S], "visits": [102400, CAND47_S + 1]},
            "prior_integration_ab_overlap_intervals": [
                [102400, 110592],
                [1896448, 1904640],
                [3792896, CAND47_S],
            ],
            "strictly_new_counts_vs_integration_ab": {
                "steps": 3674112,
                "visits": 3674111,
            },
        },
        "modules": modules,
    }


CAND47_PAGES0_OVERLAP_PROOF = "private theorem actualSeamWord : Cand47Chunk00.d24 = WBDataPage24.pageData := by decide +kernel\n\ntheorem p24 (j : Nat) (hj : j < 4096) :\n    Cand47Master.seed (24 * 4096 + j) = laneAt 16 Cand47Chunk00.d24 j := by\n  by_cases hh : j < 1697\n  \u00b7 have hold : 98304 + j \u2264 100000 := by omega\n    rw [show (24 * 4096 : Nat) = 98304 from rfl, Cand47Master.old _ hold, actualSeamWord]\n    have hs := WBRealSeam.cur j hj\n    rw [WBRealSeam.old _ hold] at hs\n    exact hs\n  \u00b7 unfold Cand47Master.seed packedMaster\n    rw [ite_eq_right (by omega)]\n    have he := get_subtreeAt 10 12 24 j Cand47Master.tree (by decide) (by decide) hj\n    rw [show subtreeAt Cand47Master.tree 10 24 = Cand47Chunk00.p24 from rfl] at he\n    exact he.trans (packedBits_lane 16 Cand47Chunk00.d24 12 j hj)\n"


def normalize_cand47_seed_modules(raw_mods: Dict[str, str]) -> Dict[str, str]:
    """Apply final Lean 4.37.0-rc2 structural normalizations to raw Cand47 seed modules."""
    out: Dict[str, str] = {}
    for name, s in raw_mods.items():
        if name.startswith(("Cand47Chunk", "Cand47Band")):
            s = s.replace(
                "open Mr002F37SeedPilot Mr002F37WordBatch",
                "open Mr002FormalF1.FiniteChecker Mr002F37SeedPilot Mr002F37WordBatch",
            )
        elif name.startswith(("WBSeedBatch", "Cand47SeedJoin")) or name == "Cand47SeedClose":
            s = (
                s.replace("⟨steps_link ", "(And.intro (steps_link ")
                .replace(".1, joinVisits ", ".1) (joinVisits ")
                .replace(".2⟩", ".2))")
            )
        if name.startswith("WBSeedBatch") and "import Cand47FastVisit" not in s:
            s = "import Cand47FastVisit\n" + s
        if name == "Cand47Pages0":
            i = s.index("private theorem overlapScan24")
            j = s.index("theorem p25")
            s = "import WBRealSeam\n" + s[:i] + CAND47_PAGES0_OVERLAP_PROOF + "\n" + s[j:]
        out[name] = s
    return out


def generate_final_cand47_seed(cand47_json: Optional[Path] = None, batch_pages: int = 16) -> Dict[str, str]:
    """Generate all 101 normalized Cand47 seed modules matching SOURCE_HASHES.json."""
    a, _, _ = load_verified_cand47_seed(cand47_json)
    batches = batch_ranges(batch_pages)
    sectors = split_batches_into_sectors(batches, 4)
    raw_mods: Dict[str, str] = {}
    for c in range(29):
        nm, txt = emit_chunk_module(a, c)
        raw_mods[nm] = txt
    for b in range(4):
        nm, txt = emit_band_module(b)
        raw_mods[nm] = txt
    nm, txt = emit_master_module()
    raw_mods[nm] = txt
    for b in range(4):
        nm, txt = emit_pages_module(b)
        raw_mods[nm] = txt
    nm, txt = emit_seed_seam_module()
    raw_mods[nm] = txt
    for bl, br in batches:
        nm, txt = emit_batch_module(a, bl, br)
        raw_mods[nm] = txt
    sector_specs = []
    for idx, sb in enumerate(sectors):
        nm, txt = emit_sector_join_module(a, idx, sb)
        raw_mods[nm] = txt
        sector_specs.append((idx, sb[0][0], sb[-1][1]))
    nm, txt = emit_seed_close_module(sector_specs)
    raw_mods[nm] = txt
    return normalize_cand47_seed_modules(raw_mods)


def write_or_stream(out_dir: Optional[Path], stdout_jsonl: bool, name: str, lean: str, emitted: Dict[str, dict]) -> None:
    raw = lean.encode("utf-8")
    digest = sha256_bytes(raw)
    emitted[name] = {"bytes": len(raw), "sha256": digest}
    if stdout_jsonl:
        print(json.dumps({"name": name, "sha256": digest, "lean": lean}, ensure_ascii=True, separators=(",", ":")))
    elif out_dir is not None:
        out_dir.mkdir(parents=True, exist_ok=True)
        path = out_dir / f"{name}.lean"
        if path.exists():
            old = path.read_bytes()
            if old != raw:
                raise FileExistsError(f"Refusing to overwrite {path} with differing bytes")
            return
        path.write_bytes(raw)


def main() -> None:
    ap = argparse.ArgumentParser(description="Deterministic Cand47 3.8M seed Lean emitter")
    ap.add_argument("--mode", choices=("plan", "core", "batches", "join", "all", "sample-fixtures"), required=True)
    ap.add_argument("--out-dir", type=Path, default=None, help="Target scratch or fixture directory for .lean files")
    ap.add_argument("--plan-out", type=Path, default=None, help="Write seed_plan.json")
    ap.add_argument("--manifest-out", type=Path, default=None, help="Write emitted module SHA-256 manifest")
    ap.add_argument("--stdout-jsonl", action="store_true", help="Emit JSONL records {name, sha256, lean} to stdout")
    ap.add_argument("--batch-pages", type=int, default=16)
    ap.add_argument("--start-batch", type=int, default=0, help="0-based batch index start (for mode=batches)")
    ap.add_argument("--stop-batch", type=int, default=None, help="0-based batch index stop (exclusive)")
    ap.add_argument("--cand47-json", type=Path, default=None, help="Optional cand47_S3.8M_9of9.json to cross-verify")
    args = ap.parse_args()

    plan = build_seed_plan(args.batch_pages)
    if args.plan_out is not None:
        args.plan_out.parent.mkdir(parents=True, exist_ok=True)
        args.plan_out.write_bytes((json.dumps(plan, indent=2) + "\n").encode("utf-8"))

    if args.mode == "plan":
        if args.plan_out is None:
            print(json.dumps(plan, indent=2))
        return

    a, _, _ = load_verified_cand47_seed(args.cand47_json)
    batches = batch_ranges(args.batch_pages)
    sectors = split_batches_into_sectors(batches, 4)
    emitted: Dict[str, dict] = {}

    if args.mode in ("core", "all"):
        for c in range(29):
            write_or_stream(args.out_dir, args.stdout_jsonl, *emit_chunk_module(a, c), emitted)
        for b in range(4):
            write_or_stream(args.out_dir, args.stdout_jsonl, *emit_band_module(b), emitted)
        write_or_stream(args.out_dir, args.stdout_jsonl, *emit_master_module(), emitted)
        for b in range(4):
            write_or_stream(args.out_dir, args.stdout_jsonl, *emit_pages_module(b), emitted)
        write_or_stream(args.out_dir, args.stdout_jsonl, *emit_seed_seam_module(), emitted)

    if args.mode in ("batches", "all"):
        stop_b = len(batches) if args.stop_batch is None else min(args.stop_batch, len(batches))
        for bl, br in batches[args.start_batch : stop_b]:
            write_or_stream(args.out_dir, args.stdout_jsonl, *emit_batch_module(a, bl, br), emitted)

    if args.mode in ("join", "all"):
        sector_specs = []
        for idx, sb in enumerate(sectors):
            write_or_stream(args.out_dir, args.stdout_jsonl, *emit_sector_join_module(a, idx, sb), emitted)
            sector_specs.append((idx, sb[0][0], sb[-1][1]))
        write_or_stream(args.out_dir, args.stdout_jsonl, *emit_seed_close_module(sector_specs), emitted)

    if args.mode == "sample-fixtures":
        # Lightweight representative slice (chunks/seam/middle/tail/join templates, NOT full 904 pages)
        for c in (0, 14, 28):
            write_or_stream(args.out_dir, args.stdout_jsonl, *emit_chunk_module(a, c), emitted)
        for b in range(4):
            write_or_stream(args.out_dir, args.stdout_jsonl, *emit_band_module(b), emitted)
        write_or_stream(args.out_dir, args.stdout_jsonl, *emit_master_module(), emitted)
        write_or_stream(args.out_dir, args.stdout_jsonl, *emit_pages_module(0), emitted)
        write_or_stream(args.out_dir, args.stdout_jsonl, *emit_pages_module(3), emitted)
        write_or_stream(args.out_dir, args.stdout_jsonl, *emit_seed_seam_module(), emitted)
        write_or_stream(args.out_dir, args.stdout_jsonl, *emit_batch_module(a, 25, 32), emitted)
        write_or_stream(args.out_dir, args.stdout_jsonl, *emit_batch_module(a, 912, 928), emitted)

    if args.manifest_out is not None:
        args.manifest_out.parent.mkdir(parents=True, exist_ok=True)
        payload = {
            "mode": args.mode,
            "batch_pages": args.batch_pages,
            "module_count": len(emitted),
            "total_bytes": sum(v["bytes"] for v in emitted.values()),
            "modules": emitted,
        }
        args.manifest_out.write_bytes((json.dumps(payload, indent=2) + "\n").encode("utf-8"))


if __name__ == "__main__":
    main()
