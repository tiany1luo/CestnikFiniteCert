#!/usr/bin/env python3
"""
Parameterized, resumable Lean 4 seed & visit shard generator + manifest emitter.
Stdlib only; performs deterministic offline source emission without running Lean.

Features:
1. Unsigned sufficient-width NTree packing (`word_bits` auto or explicit >= 8/16/32/64; never silently truncates).
2. Deterministic data binding (`seed_sha256_le`, `first_sha256`, `lastLe_sha256`, master symbol, `seed_end = S`).
3. Distinct domain boundaries: transitions cover `[0, S)` (length S), visits cover `[0, S+1)` (length S+1).
4. Exact complement computation from any existing `coverage_manifest.json` (skipping verified windows).
5. Three Lean verification emitters (`checkSeedRange` [default, <=32-step leaves], `scan`, `slice-congr` via `rangeCongr`)
   and hierarchical balanced binary-tree combiners (`<= 16` fan-in per module) using `steps_link` & `joinVisits`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import struct
from dataclasses import dataclass
from itertools import accumulate
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple


HIST_SEED_S = 100_000
HIST_SEED_SHA256 = "0fa3f3aeddd99c740fb6d0c5c0e4fd1fc3eb418cca4061997242b505ecb0e985"


@dataclass(frozen=True)
class ShardRef:
    lo: int
    hi: int
    module: str
    symbol: str
    kind: str  # "step_forall" or "visit_ok"
    preverified: bool = False

    @property
    def span(self) -> int:
        return self.hi - self.lo


def compute_cestnik_seed(n: int) -> List[int]:
    if n < 1:
        raise ValueError(f"seed length S must be >= 1, got {n}")
    a = [0]
    for k in range(n):
        t = a[k]
        if not (0 <= t <= k):
            raise ValueError(f"invalid inner index at {k}: {t}")
        sq = a[t] ** 2
        if sq > k:
            raise ValueError(f"invalid jump at {k}: sq={sq}")
        a.append(1 + a[k - sq])
    return a


def compute_visits(a: Sequence[int]) -> Tuple[List[int], List[int]]:
    if not a or a[0] != 0:
        raise ValueError("seed must start with a[0] = 0")
    first: List[int] = []
    last: List[int] = []
    for t, v in enumerate(a):
        if v < 0 or v > len(first):
            raise ValueError(f"invalid visit value at {t}: v={v}, len(first)={len(first)}")
        if v == len(first):
            first.append(t)
            last.append(t)
        else:
            last[v] = t
    return first, list(accumulate(last, max))


def min_unsigned_word_bits(values: Sequence[int]) -> int:
    if not values:
        raise ValueError("empty integer sequence")
    mn = min(values)
    mx = max(values)
    if mn < 0:
        raise ValueError(f"seed contains negative integer: {mn}")
    req = max(1, mx.bit_length())
    for w in (8, 16, 32, 64):
        if req <= w and mx < (1 << w):
            return w
    return ((req + 7) // 8) * 8


def choose_word_bits(values: Sequence[int], requested: str) -> int:
    mn = min(values)
    mx = max(values)
    if mn < 0:
        raise ValueError(f"negative seed word encountered: {mn}")
    if requested == "auto":
        return min_unsigned_word_bits(values)
    w = int(requested)
    if w <= 0 or (w & (w - 1)) != 0 and w % 8 != 0:
        raise ValueError(f"word-bits must be positive multiple of 8 or power of 2, got {w}")
    if mx >= (1 << w):
        raise ValueError(
            f"word-bits={w} insufficient for unsigned max value {mx} (requires >= {min_unsigned_word_bits(values)} bits)"
        )
    return w


def encode_unsigned_le_bytes(values: Sequence[int], word_bits: int) -> bytes:
    byte_width = max(1, (word_bits + 7) // 8)
    if byte_width == 4:
        return struct.pack(f"<{len(values)}I", *values)
    if byte_width == 8:
        return struct.pack(f"<{len(values)}Q", *values)
    return b"".join(int(v).to_bytes(byte_width, "little", signed=False) for v in values)


def digest_nat_list(values: Sequence[int]) -> str:
    h = hashlib.sha256()
    h.update(f"{len(values)}:".encode("ascii"))
    for v in values:
        h.update(f"{v},".encode("ascii"))
    return h.hexdigest()


def validate_and_complement(
    entries: Sequence[ShardRef], domain_lo: int, domain_hi: int, label: str
) -> Tuple[List[ShardRef], List[Tuple[int, int]]]:
    if domain_lo > domain_hi:
        raise ValueError(f"{label}: invalid domain [{domain_lo}, {domain_hi})")
    norm = sorted(entries, key=lambda e: (e.lo, e.hi))
    prev_hi = domain_lo
    for e in norm:
        if e.lo < domain_lo or e.hi > domain_hi or e.lo >= e.hi:
            raise ValueError(
                f"{label}: covered interval [{e.lo}, {e.hi}) out of domain [{domain_lo}, {domain_hi})"
            )
        if e.lo < prev_hi:
            raise ValueError(
                f"{label}: duplicate/overlapping covered interval [{e.lo}, {e.hi}) after prev_hi={prev_hi}"
            )
        prev_hi = e.hi

    missing: List[Tuple[int, int]] = []
    cur = domain_lo
    for e in norm:
        if cur < e.lo:
            missing.append((cur, e.lo))
        cur = e.hi
    if cur < domain_hi:
        missing.append((cur, domain_hi))

    covered_sum = sum(e.span for e in norm)
    missing_sum = sum(hi - lo for lo, hi in missing)
    if covered_sum + missing_sum != (domain_hi - domain_lo):
        raise AssertionError(f"{label}: partition sum invariant violated")
    return norm, missing


def partition_window(lo: int, hi: int, max_span: int) -> List[Tuple[int, int]]:
    out: List[Tuple[int, int]] = []
    cur = lo
    while cur < hi:
        nxt = min(hi, cur + max_span)
        out.append((cur, nxt))
        cur = nxt
    return out


def compute_step_footprint(a: Sequence[int], lo: int, hi: int) -> List[int]:
    fp = set()
    for n in range(lo, hi):
        cur = a[n]
        if not (0 <= cur <= n):
            raise ValueError(f"seed invalid inner index at {n}: cur={cur}")
        b = a[cur]
        shift = 1 + b * b
        if shift > n + 1:
            raise ValueError(f"seed invalid shift at {n}: shift={shift}")
        parent = (n + 1) - shift
        fp.update((n, cur, n + 1, parent))
    return sorted(fp)


def sparse_ntree_expr(lo: int, capacity: int, indices: List[int], a: Sequence[int]) -> str:
    if not indices:
        return "NTree.empty"
    if capacity == 1:
        val = a[lo] if lo < len(a) else 0
        return f"(NTree.leaf {val})"
    half = capacity // 2
    mid = lo + half
    left = [i for i in indices if i < mid]
    right = [i for i in indices if i >= mid]
    return f"(NTree.node {sparse_ntree_expr(lo, half, left, a)} {sparse_ntree_expr(mid, half, right, a)})"


def balanced_expr_combine(exprs: Sequence[str], comb_fn: str) -> str:
    if not exprs:
        raise ValueError("cannot combine empty expression list")
    if len(exprs) == 1:
        return exprs[0]
    mid = len(exprs) // 2
    return f"({comb_fn} {balanced_expr_combine(exprs[:mid], comb_fn)} {balanced_expr_combine(exprs[mid:], comb_fn)})"


def balanced_join_visits_expr(items: Sequence[Tuple[int, int, str]]) -> Tuple[int, int, str]:
    """Balanced join tree for `(lo, hi, proof_expr)` using `ShardReplay.joinVisits`."""
    assert items
    if len(items) == 1:
        return items[0]
    mid = len(items) // 2
    l_lo, l_hi, l_expr = balanced_join_visits_expr(items[:mid])
    r_lo, r_hi, r_expr = balanced_join_visits_expr(items[mid:])
    assert l_hi == r_lo, f"non-adjacent internal visit split: {l_hi} != {r_lo}"
    return (l_lo, r_hi, f"(joinVisits (lo := {l_lo}) (mid := {l_hi}) (hi := {r_hi}) {l_expr} {r_expr})")


def emit_master_modules(
    mod_prefix: str,
    seed: Sequence[int],
    first: Sequence[int],
    last_le: Sequence[int],
    word_bits: int,
    leaf_exp: int,
    tree_height: int,
    master_shard_words: int,
) -> Tuple[Dict[str, str], List[str], Dict[str, str]]:
    """Emit parameterized sufficient-width Master Seed modules + Init + VisitHeader."""
    files: Dict[str, str] = {}
    order: List[str] = []
    leaf_size = 1 << leaf_exp
    total_slots = 1 << tree_height
    assert total_slots >= len(seed)
    assert leaf_exp <= tree_height

    num_leaves = total_slots // leaf_size
    used_leaves = (len(seed) + leaf_size - 1) // leaf_size
    leaves_per_shard = max(1, master_shard_words // leaf_size)

    chunk_defs: List[Tuple[str, List[str]]] = []
    leaf_refs: List[str] = []

    if used_leaves <= leaves_per_shard:
        # Single master module cleanly holds all packed leaves
        leaf_lines: List[str] = []
        for j in range(used_leaves):
            slice_vals = seed[j * leaf_size : (j + 1) * leaf_size]
            packed_int = sum(int(x) << (word_bits * i) for i, x in enumerate(slice_vals))
            leaf_lines.append(f"private def d{j} : NTree := packedBits {word_bits} {packed_int:#x} {leaf_exp}")
            leaf_refs.append(f"d{j}")
        # Build top zero-padded tree over num_leaves
        pad_height = tree_height - leaf_exp
        # Collapse full-zero tail cleanly via zeroTree
        tree_expr = build_leaf_tree_expr(leaf_refs, leaf_exp, tree_height)
        master_mod = f"{mod_prefix}Master"
        src = "\n".join(
            [
                "import FiniteChecker",
                "import ShardReplay",
                "import SeedBatchCore",
                "",
                f"namespace {master_mod}",
                "open Mr002FormalF1.Core Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay Mr002F23SeedBatch",
                "set_option autoImplicit false",
                *leaf_lines,
                f"def seed (i : Nat) : Nat := NTree.get {tree_expr} i {tree_height}",
                f"def fstA : Array Nat := #[" + ", ".join(map(str, first)) + "]",
                f"def lastA : Array Nat := #[" + ", ".join(map(str, last_le)) + "]",
                "theorem initOK : checkSeedInit seed = .ok () := ok_of_isOkUnit (by decide +kernel)",
                f"theorem seedEndVal : seed {len(seed) - 1} = {seed[-1]} := by decide +kernel",
                f"end {master_mod}",
                "",
            ]
        )
        files[f"{master_mod}.lean"] = src
        order.append(master_mod)
    else:
        # Sharded master leaves across <= leaves_per_shard leaves per data module
        shard_mods: List[str] = []
        shard_refs: List[str] = []
        for s_idx, j_start in enumerate(range(0, used_leaves, leaves_per_shard)):
            j_end = min(used_leaves, j_start + leaves_per_shard)
            # Align shard size to a power of 2 in leaf units when possible via subTree per leaf
            s_mod = f"{mod_prefix}MasterPart{s_idx}"
            s_lines = [
                "import FiniteChecker",
                "import SeedBatchCore",
                f"namespace {s_mod}",
                "open Mr002FormalF1.FiniteChecker Mr002F23SeedBatch",
                "set_option autoImplicit false",
            ]
            for j in range(j_start, j_end):
                slice_vals = seed[j * leaf_size : (j + 1) * leaf_size]
                packed_int = sum(int(x) << (word_bits * i) for i, x in enumerate(slice_vals))
                s_lines.append(f"def d{j} : NTree := packedBits {word_bits} {packed_int:#x} {leaf_exp}")
                leaf_refs.append(f"{s_mod}.d{j}")
            s_lines.append(f"end {s_mod}")
            s_lines.append("")
            files[f"{s_mod}.lean"] = "\n".join(s_lines)
            order.append(s_mod)
            shard_mods.append(s_mod)

        tree_expr = build_leaf_tree_expr(leaf_refs, leaf_exp, tree_height)
        master_mod = f"{mod_prefix}Master"
        m_lines = [f"import {m}" for m in shard_mods] + [
            "import FiniteChecker",
            "import ShardReplay",
            "import SeedBatchCore",
            "",
            f"namespace {master_mod}",
            "open Mr002FormalF1.Core Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay Mr002F23SeedBatch",
            "set_option autoImplicit false",
            f"def seed (i : Nat) : Nat := NTree.get {tree_expr} i {tree_height}",
            f"def fstA : Array Nat := #[" + ", ".join(map(str, first)) + "]",
            f"def lastA : Array Nat := #[" + ", ".join(map(str, last_le)) + "]",
            "theorem initOK : checkSeedInit seed = .ok () := ok_of_isOkUnit (by decide +kernel)",
            f"theorem seedEndVal : seed {len(seed) - 1} = {seed[-1]} := by decide +kernel",
            f"end {master_mod}",
            "",
        ]
        files[f"{master_mod}.lean"] = "\n".join(m_lines)
        order.append(master_mod)

    # Emit standalone VisitHeader module
    vh_mod = f"{mod_prefix}VisitHeader"
    vh_src = "\n".join(
        [
            "import FiniteChecker",
            "import ShardReplay",
            "import SeedBatchCore",
            f"import {master_mod}",
            "",
            f"namespace {vh_mod}",
            f"open Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay Mr002F23SeedBatch {master_mod}",
            "set_option autoImplicit false",
            "",
            "private theorem fMon : monotoneList fstA.toList = true := by decide +kernel",
            "",
            "private theorem lMon : monotoneList lastA.toList = true := by decide +kernel",
            "",
            "theorem masterVisitHeader : checkVisitHeader fstA lastA = .ok () :=",
            "  headerFromParts fstA lastA (by decide +kernel) (by decide +kernel)",
            "    (monoFromList fstA \"first_monotone\" fMon) (monoFromList lastA \"lastLe_monotone\" lMon)",
            "",
            "#print axioms masterVisitHeader",
            f"end {vh_mod}",
            "",
        ]
    )
    files[f"{vh_mod}.lean"] = vh_src
    order.append(vh_mod)

    info = {
        "master_module": master_mod,
        "master_seed_symbol": f"{master_mod}.seed",
        "master_first_symbol": f"{master_mod}.fstA",
        "master_last_symbol": f"{master_mod}.lastA",
        "seed_init_module": master_mod,
        "seed_init_symbol": f"{master_mod}.initOK",
        "visit_header_module": vh_mod,
        "visit_header_symbol": f"{vh_mod}.masterVisitHeader",
    }
    return files, order, info


def build_leaf_tree_expr(leaf_refs: Sequence[str], leaf_exp: int, tree_height: int) -> str:
    """Fold `used_leaves` into an exact binary `NTree` of height `tree_height` with zero-tree padding."""
    top_levels = tree_height - leaf_exp
    level_nodes: List[Tuple[str, int]] = [(ref, leaf_exp) for ref in leaf_refs]
    for h in range(leaf_exp, tree_height):
        next_nodes: List[Tuple[str, int]] = []
        for i in range(0, len(level_nodes), 2):
            l_expr, _ = level_nodes[i]
            if i + 1 < len(level_nodes):
                r_expr, _ = level_nodes[i + 1]
            else:
                r_expr = f"(zeroTree {h})"
            next_nodes.append((f"(NTree.node {l_expr} {r_expr})", h + 1))
        level_nodes = next_nodes
    assert len(level_nodes) == 1 and level_nodes[0][1] == tree_height
    return level_nodes[0][0]


def emit_step_slab_module(
    mod_name: str,
    master_module: str,
    seed_sym: str,
    lo: int,
    hi: int,
    leaf_span: int,
    verifier: str,
    seed_values: Sequence[int],
    tree_height: int,
) -> str:
    sub_ranges = partition_window(lo, hi, leaf_span)
    lines = [
        "import FiniteChecker",
        "import ShardReplay",
        "import SeedBatchCore",
        f"import {master_module}",
        "",
        f"namespace {mod_name}",
        "open Mr002FormalF1.Core Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay Mr002F23SeedBatch",
        "set_option autoImplicit false",
        "",
    ]
    sub_thms: List[str] = []

    if verifier == "scan":
        lines.extend(
            [
                "private def stepBoolLocal (a : Nat → Nat) (n : Nat) : Bool :=",
                "  let cur := a n",
                "  let d := (a cur) ^ 2",
                "  decide (cur ≤ n) && decide (d ≤ n) && (a (n + 1) == a (n - d) + 1)",
                "",
                "private def scanLocal (f : Nat → Bool) (lo span : Nat) : Bool :=",
                "  (List.range span).all (fun i => f (lo + i))",
                "",
                "private theorem scanLocal_sound {lo span : Nat}",
                "    (h : scanLocal (stepBoolLocal " + seed_sym + ") lo span = true) :",
                "    ∀ n, lo ≤ n → n < lo + span → Step " + seed_sym + " n := by",
                "  intro n hlo hhi",
                "  have hh := List.all_eq_true.mp h (n - lo) (List.mem_range.mpr (by omega))",
                "  have heq : lo + (n - lo) = n := by omega",
                "  rw [heq] at hh",
                "  simp only [stepBoolLocal, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hh",
                "  exact ⟨n - " + seed_sym + " (" + seed_sym + " n) ^ 2, by omega, hh.2⟩",
                "",
            ]
        )

    for idx, (slo, shi) in enumerate(sub_ranges):
        sspan = shi - slo
        sname = f"subStep_{idx}_{slo}_{shi}"
        if verifier == "checkSeedRange":
            lines.append(
                f"private theorem {sname}_bool : isOkUnit (checkSeedRange {seed_sym} {slo} {sspan}) = true := by decide +kernel"
            )
            lines.append(
                f"private theorem {sname} : ∀ n, {slo} ≤ n → n < {shi} → Step {seed_sym} n :="
            )
            lines.append(
                f"  checkSeedRange_sound {slo} {sspan} (ok_of_isOkUnit {sname}_bool)"
            )
        elif verifier == "scan":
            lines.append(
                f"private theorem {sname}_bool : scanLocal (stepBoolLocal {seed_sym}) {slo} {sspan} = true := by decide +kernel"
            )
            lines.append(
                f"private theorem {sname} : ∀ n, {slo} ≤ n → n < {shi} → Step {seed_sym} n :="
            )
            lines.append(f"  scanLocal_sound {sname}_bool")
        elif verifier == "slice-congr":
            fp = compute_step_footprint(seed_values, slo, shi)
            slice_tree = sparse_ntree_expr(0, 1 << tree_height, fp, seed_values)
            fp_lit = "[" + ", ".join(map(str, fp)) + "]"
            lines.extend(
                [
                    f"private def sliceTree_{idx} : NTree := {slice_tree}",
                    f"private def sliceFn_{idx} (i : Nat) : Nat := sliceTree_{idx}.get i {tree_height}",
                    f"private def fp_{idx} : List Nat := {fp_lit}",
                    f"private theorem {sname}_ok : isOkUnit (checkSeedRange sliceFn_{idx} {slo} {sspan}) = true := by decide +kernel",
                    f"private theorem {sname}_bind : fp_{idx}.all (fun i => {seed_sym} i == sliceFn_{idx} i) = true := by decide +kernel",
                    f"private theorem {sname}_cov :",
                    f"    (List.range {sspan}).all (fun k =>",
                    f"      let n := {slo} + k",
                    f"      fp_{idx}.contains n && fp_{idx}.contains (sliceFn_{idx} n) && fp_{idx}.contains (n + 1) &&",
                    f"        fp_{idx}.contains ((n + 1) - (1 + sliceFn_{idx} (sliceFn_{idx} n) * sliceFn_{idx} (sliceFn_{idx} n)))) = true := by decide +kernel",
                    f"private theorem {sname} : ∀ n, {slo} ≤ n → n < {shi} → Step {seed_sym} n :=",
                    f"  checkSeedRange_sound {slo} {sspan}",
                    f"    (step_range_of_slice {sname}_bind {sname}_cov (ok_of_isOkUnit {sname}_ok))",
                ]
            )
        else:
            raise ValueError(f"unknown verifier: {verifier}")
        sub_thms.append(sname)

    lines.append("")
    lines.append(f"theorem steps : ∀ n, {lo} ≤ n → n < {hi} → Step {seed_sym} n :=")
    lines.append("  " + balanced_expr_combine(sub_thms, "steps_link"))
    lines.append("")
    lines.append("#print axioms steps")
    lines.append(f"end {mod_name}")
    lines.append("")
    return "\n".join(lines)


def emit_visit_slab_module(
    mod_name: str,
    master_module: str,
    seed_sym: str,
    fst_sym: str,
    lst_sym: str,
    lo: int,
    hi: int,
    leaf_span: int,
    verifier: str,
    seed_values: Sequence[int],
    tree_height: int,
) -> str:
    sub_ranges = partition_window(lo, hi, leaf_span)
    lines = [
        "import FiniteChecker",
        "import ShardReplay",
        "import SeedBatchCore",
        f"import {master_module}",
        "",
        f"namespace {mod_name}",
        "open Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay Mr002F23SeedBatch",
        "set_option autoImplicit false",
        "",
    ]
    sub_items: List[Tuple[int, int, str]] = []

    if verifier == "scan":
        lines.extend(
            [
                "private def visitBoolLocal (a : Nat → Nat) (first lastLe : Array Nat) (i : Nat) : Bool :=",
                "  let v := a i",
                "  decide (v < first.size) && decide (first[v]! ≤ i) && decide (i ≤ lastLe[v]!)",
                "",
                "private def scanVisitLocal (f : Nat → Bool) (lo span : Nat) : Bool :=",
                "  (List.range span).all (fun i => f (lo + i))",
                "",
                "private theorem scanVisitLocal_sound {lo span : Nat}",
                f"    (h : scanVisitLocal (visitBoolLocal {seed_sym} {fst_sym} {lst_sym}) lo span = true) :",
                f"    checkVisitsEntries {seed_sym} {fst_sym} {lst_sym} lo span = .ok () := by",
                "  apply entriesComplete",
                "  intro i hlo hhi",
                "  have hh := List.all_eq_true.mp h (i - lo) (List.mem_range.mpr (by omega))",
                "  have heq : lo + (i - lo) = i := by omega",
                "  rw [heq] at hh",
                "  simp only [visitBoolLocal, Bool.and_eq_true, decide_eq_true_eq] at hh",
                "  exact ⟨hh.1.1, hh.1.2, hh.2⟩",
                "",
            ]
        )

    for idx, (slo, shi) in enumerate(sub_ranges):
        sspan = shi - slo
        sname = f"subVisit_{idx}_{slo}_{shi}"
        if verifier == "checkSeedRange":
            lines.append(
                f"private theorem {sname}_bool : isOkUnit (checkVisitsEntries {seed_sym} {fst_sym} {lst_sym} {slo} {sspan}) = true := by decide +kernel"
            )
            lines.append(
                f"private theorem {sname} : checkVisitsEntries {seed_sym} {fst_sym} {lst_sym} {slo} {sspan} = .ok () :="
            )
            lines.append(f"  ok_of_isOkUnit {sname}_bool")
        elif verifier == "scan":
            lines.append(
                f"private theorem {sname}_bool : scanVisitLocal (visitBoolLocal {seed_sym} {fst_sym} {lst_sym}) {slo} {sspan} = true := by decide +kernel"
            )
            lines.append(
                f"private theorem {sname} : checkVisitsEntries {seed_sym} {fst_sym} {lst_sym} {slo} {sspan} = .ok () :="
            )
            lines.append(f"  scanVisitLocal_sound {sname}_bool")
        elif verifier == "slice-congr":
            fp = list(range(slo, shi))
            slice_tree = sparse_ntree_expr(0, 1 << tree_height, fp, seed_values)
            fp_lit = "[" + ", ".join(map(str, fp)) + "]"
            lines.extend(
                [
                    f"private def sliceVTree_{idx} : NTree := {slice_tree}",
                    f"private def sliceVFn_{idx} (i : Nat) : Nat := sliceVTree_{idx}.get i {tree_height}",
                    f"private def fpV_{idx} : List Nat := {fp_lit}",
                    f"private theorem {sname}_ok : isOkUnit (checkVisitsEntries sliceVFn_{idx} {fst_sym} {lst_sym} {slo} {sspan}) = true := by decide +kernel",
                    f"private theorem {sname}_bind : fpV_{idx}.all (fun i => {seed_sym} i == sliceVFn_{idx} i) = true := by decide +kernel",
                    f"private theorem {sname}_cov : (List.range {sspan}).all (fun k => fpV_{idx}.contains ({slo} + k)) = true := by decide +kernel",
                    f"private theorem {sname} : checkVisitsEntries {seed_sym} {fst_sym} {lst_sym} {slo} {sspan} = .ok () :=",
                    f"  visits_range_of_slice {sname}_bind {sname}_cov (ok_of_isOkUnit {sname}_ok)",
                ]
            )
        sub_items.append((slo, shi, sname))

    _, _, joined_expr = balanced_join_visits_expr(sub_items)
    lines.append("")
    lines.append(
        f"theorem visits : checkVisitsEntries {seed_sym} {fst_sym} {lst_sym} {lo} {hi - lo} = .ok () :="
    )
    lines.append(f"  {joined_expr}")
    lines.append("")
    lines.append("#print axioms visits")
    lines.append(f"end {mod_name}")
    lines.append("")
    return "\n".join(lines)


def emit_balanced_join_hierarchy(
    kind: str,  # "Step" or "Visit"
    mod_prefix: str,
    shards: List[ShardRef],
    fanin: int,
    seed_sym: str,
    fst_sym: str,
    lst_sym: str,
) -> Tuple[Dict[str, str], List[str], ShardRef]:
    """Build multi-level balanced tree combiners of max fan-in `fanin` per Lean file."""
    files: Dict[str, str] = {}
    order: List[str] = []
    assert shards
    for a, b in zip(shards, shards[1:]):
        assert a.hi == b.lo, f"{kind} non-adjacent: [{a.lo},{a.hi}) before [{b.lo},{b.hi})"

    current = list(shards)
    level = 0
    while len(current) > 1:
        next_level: List[ShardRef] = []
        for grp_idx, i in enumerate(range(0, len(current), fanin)):
            grp = current[i : i + fanin]
            if len(grp) == 1:
                next_level.append(grp[0])
                continue
            glo = grp[0].lo
            ghi = grp[-1].hi
            gspan = ghi - glo
            mname = f"{mod_prefix}{kind}JoinL{level}_{glo}_{ghi}"
            unique_imports = []
            seen = set()
            for dep in ["FiniteChecker", "ShardReplay", "SeedBatchCore"] + [s.module for s in grp]:
                if dep not in seen:
                    seen.add(dep)
                    unique_imports.append(dep)
            intervals_lit = "[" + ", ".join(f"({s.lo}, {s.span})" for s in grp) + "]"
            mem_cases = " | ".join("h" for _ in grp)

            if kind == "Step":
                thm_sig = f"theorem steps : ∀ n, {glo} ≤ n → n < {ghi} → Step {seed_sym} n"
                valid_ty = f"StepShardsValid {seed_sym} intervals"
                merge_thm = "mergeStepBalanced?_sound valid_ok merge_ok"
                branches = "\n".join(f"  · exact {s.symbol}" for s in grp)
            else:
                thm_sig = f"theorem visits : checkVisitsEntries {seed_sym} {fst_sym} {lst_sym} {glo} {gspan} = .ok ()"
                valid_ty = f"VisitShardsValid {seed_sym} {fst_sym} {lst_sym} intervals"
                merge_thm = "mergeVisitBalanced?_sound valid_ok merge_ok"
                branches = "\n".join(f"  · exact {s.symbol}" for s in grp)

            src = "\n".join(
                [f"import {m}" for m in unique_imports]
                + [
                    "",
                    f"namespace {mname}",
                    "open Mr002FormalF1.Core Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay Mr002F23SeedBatch",
                    "set_option autoImplicit false",
                    "",
                    f"private def intervals : List (Nat × Nat) := {intervals_lit}",
                    "",
                    f"private theorem valid_ok : {valid_ty} := by",
                    "  intro p hp",
                    "  simp only [intervals, List.mem_cons, List.not_mem_nil, or_false] at hp",
                    f"  rcases hp with {mem_cases} <;> subst h",
                    branches,
                    "",
                    f"private theorem merge_ok : mergeBalanced? intervals = some ({glo}, {gspan}) := by",
                    "  decide +kernel",
                    "",
                    f"{thm_sig} :=",
                    f"  {merge_thm}",
                    "",
                    f"#print axioms {'steps' if kind == 'Step' else 'visits'}",
                    f"end {mname}",
                    "",
                ]
            )
            files[f"{mname}.lean"] = src
            order.append(mname)
            next_level.append(
                ShardRef(
                    lo=glo,
                    hi=ghi,
                    module=mname,
                    symbol=f"{mname}.{'steps' if kind == 'Step' else 'visits'}",
                    kind=grp[0].kind,
                    preverified=False,
                )
            )
        current = next_level
        level += 1
    return files, order, current[0]


def emit_close_module(
    mod_prefix: str,
    S: int,
    seed_sym: str,
    fst_sym: str,
    lst_sym: str,
    init_module: str,
    init_sym: str,
    header_module: str,
    header_sym: str,
    step_root: ShardRef,
    visit_root: ShardRef,
) -> str:
    cname = f"{mod_prefix}Close"
    assert step_root.lo == 0 and step_root.hi == S
    assert visit_root.lo == 0 and visit_root.hi == S + 1
    unique_imports = []
    seen = set()
    for m in [
        "FiniteChecker",
        "ShardReplay",
        "SeedBatchCore",
        init_module,
        header_module,
        step_root.module,
        visit_root.module,
    ]:
        if m not in seen:
            seen.add(m)
            unique_imports.append(m)
    return "\n".join(
        [f"import {m}" for m in unique_imports]
        + [
            "",
            f"namespace {cname}",
            "open Mr002FormalF1.Core Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay Mr002F23SeedBatch",
            "set_option autoImplicit false",
            "",
            f"private theorem stepValidRoot : StepShardsValid {seed_sym} [(0, {S})] := by",
            "  intro p hp",
            "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp",
            "  subst hp",
            f"  exact {step_root.symbol}",
            "",
            f"private theorem stepDoneRoot : stepsComplete? {S} [(0, {S})] = true := by decide +kernel",
            "",
            f"private theorem visitValidRoot : VisitShardsValid {seed_sym} {fst_sym} {lst_sym} [(0, {S + 1})] := by",
            "  intro p hp",
            "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp",
            "  subst hp",
            f"  exact {visit_root.symbol}",
            "",
            f"private theorem visitDoneRoot : visitsComplete? {S} [(0, {S + 1})] = true := by decide +kernel",
            "",
            "theorem closed :",
            f"    Prefix {seed_sym} {S} ∧",
            f"    checkVisits {seed_sym} {S} {fst_sym} {lst_sym} = .ok () ∧",
            f"    checkSeedRange {seed_sym} 0 {S} = .ok () :=",
            f"  closeSeedAndVisits {init_sym} stepValidRoot stepDoneRoot {header_sym} visitValidRoot visitDoneRoot",
            "",
            f"theorem seed_prefix : Prefix {seed_sym} {S} := closed.1",
            f"theorem visits_ok : checkVisits {seed_sym} {S} {fst_sym} {lst_sym} = .ok () := closed.2.1",
            f"theorem seed_range_ok : checkSeedRange {seed_sym} 0 {S} = .ok () := closed.2.2",
            "",
            "#print axioms closed",
            "#print axioms seed_prefix",
            "#print axioms visits_ok",
            "#print axioms seed_range_ok",
            f"end {cname}",
            "",
        ]
    )


def load_input_data(args: argparse.Namespace) -> Tuple[List[int], List[int], List[int], Optional[dict]]:
    manifest_obj = None
    if args.manifest:
        manifest_obj = json.loads(Path(args.manifest).read_text(encoding="utf-8"))

    if args.mode == "attach-seed23":
        S = manifest_obj["seed_end"] if manifest_obj and "seed_end" in manifest_obj else HIST_SEED_S
        seed = compute_cestnik_seed(S)
        first, last_le = compute_visits(seed)
        if manifest_obj and "seed_sha256_le32" in manifest_obj:
            got_sha = hashlib.sha256(encode_unsigned_le_bytes(seed, 32)).hexdigest()
            if got_sha != manifest_obj["seed_sha256_le32"]:
                raise ValueError(f"seed sha256 mismatch: {got_sha} != {manifest_obj['seed_sha256_le32']}")
        return seed, first, last_le, manifest_obj

    # Standalone arbitrary input
    if args.input_json:
        obj = json.loads(Path(args.input_json).read_text(encoding="utf-8"))
        seed = [int(x) for x in obj["seed"]]
        first, last_le = compute_visits(seed)
        if "first" in obj and [int(x) for x in obj["first"]] != first:
            raise ValueError("input_json 'first' does not match deterministic visits(seed)")
        if "lastLe" in obj and [int(x) for x in obj["lastLe"]] != last_le:
            raise ValueError("input_json 'lastLe' does not match deterministic visits(seed)")
        return seed, first, last_le, manifest_obj
    if args.input_bin:
        raw = Path(args.input_bin).read_bytes()
        bw = args.bin_word_bytes
        if len(raw) < 2 * bw or len(raw) % bw != 0:
            raise ValueError(f"binary seed size {len(raw)} invalid for word width {bw} bytes")
        count = len(raw) // bw
        seed = [
            int.from_bytes(raw[i * bw : (i + 1) * bw], "little", signed=False) for i in range(count)
        ]
        first, last_le = compute_visits(seed)
        return seed, first, last_le, manifest_obj

    n = args.recurrence_n
    if n is None:
        n = manifest_obj["seed_end"] if manifest_obj and "seed_end" in manifest_obj else 256
    seed = compute_cestnik_seed(n)
    first, last_le = compute_visits(seed)
    return seed, first, last_le, manifest_obj


def generate_package(args: argparse.Namespace) -> dict:
    seed, first, last_le, manifest_obj = load_input_data(args)
    S = len(seed) - 1
    if S < 1:
        raise ValueError("seed must contain at least 2 elements (S >= 1)")

    word_bits = choose_word_bits(seed, args.word_bits)
    leaf_exp = args.leaf_exp
    tree_height = max(leaf_exp, (len(seed) - 1).bit_length())

    if manifest_obj and "covered_steps" in manifest_obj:
        covered_steps_raw = [
            ShardRef(
                lo=int(x["lo"]),
                hi=int(x["hi"]),
                module=str(x["module"]),
                symbol=str(x["symbol"]),
                kind=str(x.get("kind", "step_forall")),
                preverified=True,
            )
            for x in manifest_obj["covered_steps"]
        ]
    else:
        covered_steps_raw = []

    if manifest_obj and "covered_visits" in manifest_obj:
        covered_visits_raw = [
            ShardRef(
                lo=int(x["lo"]),
                hi=int(x["hi"]),
                module=str(x["module"]),
                symbol=str(x["symbol"]),
                kind=str(x.get("kind", "visit_ok")),
                preverified=True,
            )
            for x in manifest_obj["covered_visits"]
        ]
    else:
        covered_visits_raw = []

    covered_steps, missing_step_windows = validate_and_complement(covered_steps_raw, 0, S, "steps")
    covered_visits, missing_visit_windows = validate_and_complement(covered_visits_raw, 0, S + 1, "visits")

    emitted_files: Dict[str, str] = {}
    build_order: List[str] = []
    prereqs: List[str] = ["PrefixBridge", "FiniteChecker", "ShardReplay", "SeedBatchCore"]

    if args.mode == "attach-seed23":
        master_mod = manifest_obj.get("master_module", "Seed23") if manifest_obj else "Seed23"
        seed_sym = manifest_obj.get("master_seed_symbol", f"{master_mod}.seed") if manifest_obj else "Seed23.seed"
        fst_sym = manifest_obj.get("master_first_symbol", f"{master_mod}.fstA") if manifest_obj else "Seed23.fstA"
        lst_sym = manifest_obj.get("master_last_symbol", f"{master_mod}.lastA") if manifest_obj else "Seed23.lastA"
        init_mod = manifest_obj["seed_init"]["module"] if manifest_obj else master_mod
        init_sym = manifest_obj["seed_init"]["symbol"] if manifest_obj else f"{master_mod}.initOK"
        vh_mod = manifest_obj["visit_header"]["module"] if manifest_obj else "Seed23VisitHeader"
        vh_sym = manifest_obj["visit_header"]["symbol"] if manifest_obj else "Seed23.HeaderParts.masterVisitHeader"
        for dep in [master_mod, vh_mod] + sorted({s.module for s in covered_steps + covered_visits}):
            if dep not in prereqs:
                prereqs.append(dep)
        mod_prefix = args.prefix or "Seed23Batch"
    else:
        mod_prefix = args.prefix or f"SeedN{S}"
        m_files, m_order, m_info = emit_master_modules(
            mod_prefix=mod_prefix,
            seed=seed,
            first=first,
            last_le=last_le,
            word_bits=word_bits,
            leaf_exp=leaf_exp,
            tree_height=tree_height,
            master_shard_words=args.master_shard_words,
        )
        emitted_files.update(m_files)
        build_order.extend(m_order)
        master_mod = m_info["master_module"]
        seed_sym = m_info["master_seed_symbol"]
        fst_sym = m_info["master_first_symbol"]
        lst_sym = m_info["master_last_symbol"]
        init_mod = m_info["seed_init_module"]
        init_sym = m_info["seed_init_symbol"]
        vh_mod = m_info["visit_header_module"]
        vh_sym = m_info["visit_header_symbol"]

    # Emit missing step slab modules
    new_step_shards: List[ShardRef] = []
    for wlo, whi in missing_step_windows:
        for slo, shi in partition_window(wlo, whi, args.step_module_span):
            mname = f"{mod_prefix}Step_{slo}_{shi}"
            emitted_files[f"{mname}.lean"] = emit_step_slab_module(
                mod_name=mname,
                master_module=master_mod,
                seed_sym=seed_sym,
                lo=slo,
                hi=shi,
                leaf_span=args.step_leaf_span,
                verifier=args.verifier,
                seed_values=seed,
                tree_height=tree_height,
            )
            build_order.append(mname)
            new_step_shards.append(
                ShardRef(lo=slo, hi=shi, module=mname, symbol=f"{mname}.steps", kind="step_forall", preverified=False)
            )

    # Emit missing visit slab modules
    new_visit_shards: List[ShardRef] = []
    for wlo, whi in missing_visit_windows:
        for slo, shi in partition_window(wlo, whi, args.visit_module_span):
            mname = f"{mod_prefix}Visit_{slo}_{shi}"
            emitted_files[f"{mname}.lean"] = emit_visit_slab_module(
                mod_name=mname,
                master_module=master_mod,
                seed_sym=seed_sym,
                fst_sym=fst_sym,
                lst_sym=lst_sym,
                lo=slo,
                hi=shi,
                leaf_span=args.visit_leaf_span,
                verifier=args.verifier,
                seed_values=seed,
                tree_height=tree_height,
            )
            build_order.append(mname)
            new_visit_shards.append(
                ShardRef(lo=slo, hi=shi, module=mname, symbol=f"{mname}.visits", kind="visit_ok", preverified=False)
            )

    all_step_shards = sorted(covered_steps + new_step_shards, key=lambda x: (x.lo, x.hi))
    all_visit_shards = sorted(covered_visits + new_visit_shards, key=lambda x: (x.lo, x.hi))

    # Assert exact gap-free completeness before building combiners
    validate_and_complement(all_step_shards, 0, S, "all_steps_after_complement")
    validate_and_complement(all_visit_shards, 0, S + 1, "all_visits_after_complement")
    if sum(s.span for s in all_step_shards) != S:
        raise AssertionError("step coverage mismatch")
    if sum(s.span for s in all_visit_shards) != S + 1:
        raise AssertionError("visit coverage mismatch")

    s_join_files, s_join_order, step_root = emit_balanced_join_hierarchy(
        "Step", mod_prefix, all_step_shards, args.join_fanin, seed_sym, fst_sym, lst_sym
    )
    v_join_files, v_join_order, visit_root = emit_balanced_join_hierarchy(
        "Visit", mod_prefix, all_visit_shards, args.join_fanin, seed_sym, fst_sym, lst_sym
    )
    emitted_files.update(s_join_files)
    emitted_files.update(v_join_files)
    build_order.extend(s_join_order)
    build_order.extend(v_join_order)

    close_mod = f"{mod_prefix}Close"
    emitted_files[f"{close_mod}.lean"] = emit_close_module(
        mod_prefix=mod_prefix,
        S=S,
        seed_sym=seed_sym,
        fst_sym=fst_sym,
        lst_sym=lst_sym,
        init_module=init_mod,
        init_sym=init_sym,
        header_module=vh_mod,
        header_sym=vh_sym,
        step_root=step_root,
        visit_root=visit_root,
    )
    build_order.append(close_mod)

    le_bytes = encode_unsigned_le_bytes(seed, word_bits)
    seed_sha_u32 = hashlib.sha256(encode_unsigned_le_bytes(seed, 32)).hexdigest() if max(seed) < (1 << 32) else None

    plan_entries = []
    for mod in build_order:
        src_text = emitted_files[f"{mod}.lean"]
        plan_entries.append(
            {
                "module": mod,
                "file": f"{mod}.lean",
                "olean": f"{mod}.olean",
                "sha256": hashlib.sha256(src_text.encode("utf-8")).hexdigest(),
            }
        )

    output_manifest = {
        "schema": "cestnik-seed-batch-plan/v1",
        "mode": args.mode,
        "verifier": args.verifier,
        "kernel_verified": False,
        "note": "Lean source & manifest generated offline; awaiting Lean kernel verification.",
        "seed_end": S,
        "seed_count": len(seed),
        "max_seed_val": max(seed),
        "word_bits": word_bits,
        "leaf_exp": leaf_exp,
        "tree_height": tree_height,
        "expected_seed_end_val": seed[-1],
        "seed_sha256_le": hashlib.sha256(le_bytes).hexdigest(),
        "seed_sha256_le32": seed_sha_u32,
        "first_len": len(first),
        "lastLe_len": len(last_le),
        "first_sha256": digest_nat_list(first),
        "lastLe_sha256": digest_nat_list(last_le),
        "master_binding": {
            "master_module": master_mod,
            "master_seed_symbol": seed_sym,
            "master_first_symbol": fst_sym,
            "master_last_symbol": lst_sym,
        },
        "preverified_step_count": len(covered_steps),
        "preverified_step_total": sum(s.span for s in covered_steps),
        "missing_step_windows": missing_step_windows,
        "new_step_modules": len(new_step_shards),
        "new_step_total": sum(s.span for s in new_step_shards),
        "preverified_visit_count": len(covered_visits),
        "preverified_visit_total": sum(s.span for s in covered_visits),
        "missing_visit_windows": missing_visit_windows,
        "new_visit_modules": len(new_visit_shards),
        "new_visit_total": sum(s.span for s in new_visit_shards),
        "join_step_modules": len(s_join_order),
        "join_visit_modules": len(v_join_order),
        "close_module": close_mod,
        "prerequisites": prereqs,
        "build_order": plan_entries,
    }
    return {"manifest": output_manifest, "files": emitted_files}


def main():
    p = argparse.ArgumentParser(description="Parameterized resumable Lean 4 seed/visit shard generator")
    p.add_argument("--mode", choices=["attach-seed23", "standalone"], default="attach-seed23")
    p.add_argument("--manifest", type=str, default=None, help="Coverage manifest JSON")
    p.add_argument("--input-json", type=str, default=None, help="Standalone JSON seed input")
    p.add_argument("--input-bin", type=str, default=None, help="Standalone binary unsigned LE seed input")
    p.add_argument("--bin-word-bytes", type=int, default=4, choices=[1, 2, 4, 8])
    p.add_argument("--recurrence-n", type=int, default=None, help="Standalone recurrence length S")
    p.add_argument("--word-bits", type=str, default="auto", help="Unsigned packing width: auto,8,16,32,64")
    p.add_argument("--leaf-exp", type=int, default=7, help="Packed NTree leaf exponent (2^leaf_exp words/leaf)")
    p.add_argument("--master-shard-words", type=int, default=16384, help="Max words per standalone master data part")
    p.add_argument("--verifier", choices=["checkSeedRange", "scan", "slice-congr"], default="checkSeedRange")
    p.add_argument("--step-module-span", type=int, default=256)
    p.add_argument("--step-leaf-span", type=int, default=32)
    p.add_argument("--visit-module-span", type=int, default=256)
    p.add_argument("--visit-leaf-span", type=int, default=64)
    p.add_argument("--join-fanin", type=int, default=16)
    p.add_argument("--prefix", type=str, default=None, help="Module name prefix")
    p.add_argument("--out-dir", type=str, default=None, help="Directory to write .lean and build_plan.json")
    p.add_argument("--stdout-json", action="store_true", help="Emit complete {manifest, files} JSON to stdout (sandbox-safe)")
    p.add_argument("--stdout-jsonl", action="store_true", help="Emit JSONL records (manifest + each Lean source) matching generate_master.py")
    p.add_argument("--summary-only", action="store_true", help="Print only build manifest summary (no full source write)")
    args = p.parse_args()

    res = generate_package(args)
    manifest = res["manifest"]
    if args.stdout_jsonl:
        print(json.dumps({"kind": "manifest", **manifest}, sort_keys=True, separators=(",", ":")))
        for item in manifest["build_order"]:
            fname = item["file"]
            print(json.dumps({"kind": "module", "name": item["module"], "file": fname, "lean": res["files"][fname]}, separators=(",", ":")))
        return
    if args.stdout_json:
        print(json.dumps(res, separators=(",", ":")))
        return
    if args.out_dir and not args.summary_only:
        out_dir = Path(args.out_dir)
        out_dir.mkdir(parents=True, exist_ok=True)
        for fname, txt in res["files"].items():
            (out_dir / fname).write_bytes(txt.encode("utf-8"))
        (out_dir / "build_plan.json").write_text(
            json.dumps(manifest, indent=2, sort_keys=False) + "\n", encoding="utf-8"
        )
    if args.summary_only:
        summary = dict(manifest)
        summary["build_order_len"] = len(manifest["build_order"])
        summary.pop("build_order", None)
        print(json.dumps(summary, indent=2))
    else:
        print(
            json.dumps(
                {
                    "ok": True,
                    "out_dir": args.out_dir,
                    "total_modules": len(manifest["build_order"]),
                    "seed_end": manifest["seed_end"],
                    "word_bits": manifest["word_bits"],
                    "missing_step_total": manifest["new_step_total"],
                    "missing_visit_total": manifest["new_visit_total"],
                    "close_module": manifest["close_module"],
                },
                indent=2,
            )
        )


_FAST_VISIT_RE1 = __import__("re").compile(
    r"isOkUnit \(checkVisitsEntries Seed23\.seed Seed23\.fstA Seed23\.lastA ([0-9]+) ([0-9]+)\) = true"
)
_FAST_VISIT_RE2 = __import__("re").compile(r"ok_of_isOkUnit (subVisit_[0-9_]+_bool)")


def generate_final_seed23_batches(manifest_path: Path, plan_path: Path) -> Dict[str, str]:
    """Generate the 835 Seed23Batch Lean modules with deterministic C23FastVisit rewrites."""
    args = argparse.Namespace(
        mode="attach-seed23",
        manifest=str(manifest_path),
        input_json=None,
        input_bin=None,
        bin_word_bytes=4,
        recurrence_n=None,
        word_bits="auto",
        leaf_exp=7,
        master_shard_words=16384,
        verifier="checkSeedRange",
        step_module_span=256,
        step_leaf_span=32,
        visit_module_span=256,
        visit_leaf_span=64,
        join_fanin=16,
        master_module=None,
        prefix=None,
        out_dir=None,
        stdout_jsonl=False,
        summary_only=False,
    )
    res = generate_package(args)
    raw_mods = {fname[:-5]: txt for fname, txt in res["files"].items() if fname.endswith(".lean")}
    out: Dict[str, str] = {}
    for idx, line in enumerate(plan_path.read_text(encoding="utf-8").splitlines()):
        if idx == 0 or not line.strip():
            continue
        mod, fast, exp_sha = line.split("\t")
        txt = raw_mods[mod]
        if fast != "0":
            txt = txt.replace("import SeedBatchCore", "import C23FastVisit")
            txt = _FAST_VISIT_RE1.sub(r"Mr002F23Long.scan C23FastVisit.test \1 \2 = true", txt)
            txt = _FAST_VISIT_RE2.sub(r"C23FastVisit.accept \1", txt)
        got = hashlib.sha256(txt.encode("utf-8")).hexdigest()
        if got != exp_sha:
            raise AssertionError(f"Seed23Batch SHA mismatch for {mod}: {got} != {exp_sha}")
        out[mod] = txt
    return out


if __name__ == "__main__":
    main()
