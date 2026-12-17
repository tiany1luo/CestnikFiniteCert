#!/usr/bin/env python3
"""
Deterministic Lean 4 emitter for Seed23 (base domain [0, 100000) steps, [0, 100001) visits).
Stdlib only; zero Lean execution.
"""
from __future__ import annotations

import argparse
import hashlib
import struct
import sys
from itertools import accumulate
from pathlib import Path

SEED23_S = 100_000
EXPECTED_SEED23_LE32_SHA256 = "0fa3f3aeddd99c740fb6d0c5c0e4fd1fc3eb418cca4061997242b505ecb0e985"


def render_seed23() -> str:
    a = [0]
    for n in range(SEED23_S):
        assert a[n] <= n
        p = n - a[a[n]] ** 2
        assert p >= 0
        a.append(1 + a[p])
    first = []
    last = []
    for i, v in enumerate(a):
        if v == len(first):
            first.append(i)
            last.append(i)
        last[v] = i
    last = list(accumulate(last, max))
    le_sha = hashlib.sha256(struct.pack(f"<{SEED23_S + 1}I", *a)).hexdigest()
    assert le_sha == EXPECTED_SEED23_LE32_SHA256
    assert max(a) < 65536

    lines = [
        """import ShardReplay
namespace Seed23
open Mr002FormalF1.Core Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay
private abbrev b := NTree.node
private def packed (v : Nat) : Nat → NTree
 | 0 => .leaf (v % 65536)
 | h+1 => b (packed v h) (packed (v >>> (16 * (1 <<< h))) h)
def yes (x : Except CheckError Unit) : Bool :=
 match x with | .ok _ => true | .error _ => false
theorem unyes {x : Except CheckError Unit} (h : yes x = true) : x = .ok () := by
 cases x with
 | ok u => cases u; rfl
 | error e => cases h
"""
    ]
    nodes = []
    for j in range(1024):
        v = sum(x << (16 * i) for i, x in enumerate(a[128 * j : 128 * j + 128]))
        lines.append(f"private def d{j} : NTree := packed {v:#x} 7")
        nodes.append("d" + str(j))
    while len(nodes) > 1:
        nodes = [f"(b {x} {y})" for x, y in zip(nodes[::2], nodes[1::2])]
    lines.extend(
        [
            "def seed (i : Nat) := NTree.get " + nodes[0] + " i 17",
            "def fstA : Array Nat := #" + str(first),
            "def lastA : Array Nat := #" + str(last),
        ]
    )
    lines.append(
        """
def V := checkVisitsEntries seed fstA lastA
theorem initOK : checkSeedInit seed = .ok () := unyes (by decide +kernel)
theorem L : ∀ n, 99996 ≤ n → n < 99998 → Step seed n :=
 checkSeedRange_sound 99996 2 (unyes (by decide +kernel))
theorem R : ∀ n, 99998 ≤ n → n < 100000 → Step seed n :=
 checkSeedRange_sound 99998 2 (unyes (by decide +kernel))
theorem seam : ∀ n, 99996 ≤ n → n < 100000 → Step seed n := steps_link L R
theorem vl : V 99996 2 = .ok () := unyes (by decide +kernel)
theorem vr : V 99998 2 = .ok () := unyes (by decide +kernel)
theorem tip : V 100000 1 = .ok () := unyes (by decide +kernel)
theorem tailV : V 99996 5 = .ok () :=
 joinVisits (lo:=99996) (mid:=100000) (hi:=100001)
   (joinVisits (lo:=99996) (mid:=99998) (hi:=100000) vl vr) tip
def bad (i : Nat) := if i = 99998 then seed i + 1 else seed i
theorem reject : yes (checkSeedRange bad 99996 2) = false := by decide +kernel
theorem closeIf (early : ∀ n, 0 ≤ n → n < 99996 → Step seed n)
    (ev : V 0 99996 = .ok ()) (hdr : checkVisitHeader fstA lastA = .ok ()) :
    Prefix seed 100000 ∧ checkVisits seed 100000 fstA lastA = .ok () :=
 ⟨prefix_of_init_and_steps initOK (steps_link early seam),
  visitsFromParts hdr (joinVisits (lo:=0) (mid:=99996) (hi:=100001) ev tailV)⟩
#print axioms seam
#print axioms tailV
#print axioms tip
#print axioms reject
#print axioms closeIf
end Seed23
"""
    )
    return "\n".join(lines)


def main() -> None:
    ap = argparse.ArgumentParser(description="Emit Seed23.lean deterministically")
    ap.add_argument("--out", type=Path, default=None, help="Output path for Seed23.lean")
    ap.add_argument("--stdout", action="store_true", help="Write Seed23.lean source to stdout")
    args = ap.parse_args()

    text = render_seed23()
    digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
    if args.stdout:
        sys.stdout.write(text)
    elif args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes(text.encode("utf-8"))
    print(f"Seed23.lean bytes={len(text.encode('utf-8'))} sha256={digest}", file=sys.stderr)


if __name__ == "__main__":
    main()
