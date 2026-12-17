import Cand47SeedClose
import Cand47F37Bridge
import F37GeomAll
import F37GeomAnchors

namespace Cand47F37Final
open Mr002FormalF1.Core Mr002FormalF1.FiniteChecker Mr002FormalF1.TailContinuation Mr002FormalF1.F37
set_option autoImplicit false
set_option maxRecDepth 32768
theorem envelope_B :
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
    ∀ n : Nat, n ≤ 366242872985157909402876744417033315273 → ∃ v, Mr002FormalF1.OptionMirror.a n = some v := by
  obtain ⟨a, ha, henv⟩ := envelope_B
  exact extendEnvelope (by decide : 3800000 ≤ L1Seed)
    F37GeomMaster.masterValid ha henv F37GeomAnchors.p7ii

#print axioms envelope_B
#print axioms all_defined_1e37
#print axioms all_defined_final
end Cand47F37Final
