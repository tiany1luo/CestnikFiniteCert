/-
  MR002-FORMAL-F1-PILOT: Verified kernel tests for `PrefixBridge` and `FiniteChecker`.
  Pure Lean 4.37.0-rc2 core (no Mathlib dependency; zero sorry/admit/custom axioms/native_decide).
-/
import PrefixBridge
import FiniteChecker

namespace Mr002FormalF1

namespace PilotTests

open Core OptionMirror FiniteChecker

/-! ### 1. Positive Option Mirror Tests (`a 0 .. a 8`) and Zero-Parent Boundary -/

theorem test_a_0 : a 0 = some 0 := by decide
theorem test_a_1 : a 1 = some 1 := by decide
theorem test_a_2 : a 2 = some 1 := by decide
theorem test_a_3 : a 3 = some 2 := by decide
theorem test_a_4 : a 4 = some 2 := by decide
theorem test_a_5 : a 5 = some 3 := by decide
theorem test_a_6 : a 6 = some 2 := by decide
theorem test_a_7 : a 7 = some 4 := by decide
theorem test_a_8 : a 8 = some 3 := by decide

/-- Zero-parent guard equality (`p = 0`, `inner^2 = n`): `[1, 0]` has `n = 1, current = 0, inner = 1, 1^2 ≤ 1`. -/
theorem test_zero_parent_accepted : nextTerm [1, 0] = some 2 := by decide

/-- Last-index lookup (`p = n`, `inner = 0`). -/
theorem test_last_parent_accepted : nextTerm [0, 0, 0] = some 1 := by decide

/-- Small real prefix `[0, 1, 1, 2, 2, 3, 2, 4, 3]` induces a genuine `Core.Prefix` up to `N = 8`. -/
theorem test_real_prefix_8 :
    ∃ f : Nat → Nat, Prefix f 8 ∧ f 8 = 3 ∧ ∀ n ≤ 8, a n = some (f n) :=
  Prefix_of_a_some test_a_8

/-- Any `Prefix` up to `N` yields agreement on `0..N` and valid `OptionMirror.a` outputs. -/
theorem test_prefix_unique_8 {f g : Nat → Nat} (hf : Prefix f 8) (hg : Prefix g 8) :
    ∀ i ≤ 8, f i = g i :=
  fun i hi => Prefix.agree hf hg i hi hi

/-! ### 2. Negative Option Rejection Tests -/

/-- Empty prefix cannot supply `current`. -/
theorem test_empty_prefix_rejected : nextTerm [] = none := by decide

/-- Out-of-bounds inner index `xs[current]?` is rejected. -/
theorem test_bad_inner_index_rejected : nextTerm [1] = none := by decide

/-- Negative outer jump (`inner^2 > n`) is rejected (even though `Nat` subtraction would truncate to `0`). -/
theorem test_negative_outer_jump_rejected : nextTerm [0, 2, 2] = none := by decide

/-- Failure persists monotonically once `prefixValues` hits `none`. -/
theorem test_failure_persists_example :
    prefixValues 0 = none → prefixValues 1 = none :=
  prefix_values_failure_persists

/-! ### 3. Axiom Audits -/

#print axioms Prefix.bound
#print axioms Prefix.agree
#print axioms Prefix.extendWith
#print axioms Prefix.extend
#print axioms prefixValues_of_Prefix
#print axioms a_eq_some_of_Prefix
#print axioms Prefix_of_prefixValues
#print axioms Prefix_of_a_some
#print axioms test_a_8
#print axioms test_zero_parent_accepted
#print axioms test_real_prefix_8
#print axioms test_negative_outer_jump_rejected

/-! ### 4. Small Real Certificate (`S = 128`, 4 blocks, `target = 516`) & Single-Field Tampering -/

def seed128 : Array Nat := #[0, 1, 1, 2, 2, 3, 2, 4, 3, 3, 4, 3, 5, 3, 4, 5, 3, 6, 4, 5, 5, 4, 7, 3, 6, 6, 5, 7, 4, 7, 4, 6, 8, 4, 8, 7, 6, 9, 5, 8, 5, 7, 7, 6, 9, 8, 7, 5, 6, 10, 5, 8, 8, 7, 10, 6, 9, 6, 8, 11, 6, 10, 9, 8, 11, 7, 11, 7, 9, 12, 10, 11, 10, 10, 7, 9, 12, 9, 10, 10, 9, 12, 10, 12, 9, 10, 13, 10, 12, 9, 10, 8, 11, 13, 10, 11, 14, 10, 13, 10, 13, 9, 12, 10, 11, 12, 10, 11, 14, 12, 10, 11, 13, 11, 12, 10, 11, 12, 12, 14, 11, 12, 15, 11, 13, 11, 12, 10, 12]

def knots128 : Array Knot := #[
  { x := 128, g := 1157920892373161954235709850086879078532699846656405640394575840079131296399360, f := 1736881338559742931353564775130318617799049769984608460591863760118696944599040 },
  { x := 180, g := 1250554563763014910574566638093829404815315834388918091626141907285461800111296, f := 2339000202593787147556133897175495738636053690245939393597043196959845218726728 },
  { x := 254, g := 1335392332115107964647282013248709654133553248896417118744160335172447657471222, f := 3195861662949926993690559186239786256750251576771679567489029318618402378062284 },
  { x := 354, g := 1430303880670285174010864787845994824505086023212515941727322289277294485044922, f := 4353782555323088947926269036326665335282951423428085207883605158697533674461684 },
  { x := 518, g := 1526699325517594087967543171305004047286488446995079660013977333832105415303474, f := 6252772818815074552872833190469147024076579171944590458130709536427309000556700 }
]

def cert128 : Certificate := {
  seed := seed128
  knots := knots128
  target := 516
}

private theorem ok_of_checkReportEq {c : Except CheckError CheckReport} {r : CheckReport}
    (h : (match c with | .ok x => x == r | .error _ => false) = true) : c = .ok r := by
  cases c with
  | error e => cases h
  | ok x =>
    simp only [beq_iff_eq] at h
    rw [h]

private theorem err_of_checkErrorEq {c : Except CheckError CheckReport} {e : CheckError}
    (h : (match c with | .error x => x == e | .ok _ => false) = true) : c = .error e := by
  cases c with
  | ok r => cases h
  | error x =>
    simp only [beq_iff_eq] at h
    rw [h]

private theorem cert128_check_bool :
    (match checkCertificate cert128 with
      | .ok x => x == { seedEnd := 128, target := 516, numBlocks := 4, maxSeedHeight := 15 }
      | .error _ => false) = true := by
  decide +kernel

theorem cert128_accepted :
    checkCertificate cert128 = .ok { seedEnd := 128, target := 516, numBlocks := 4, maxSeedHeight := 15 } :=
  ok_of_checkReportEq cert128_check_bool

/-- Real small certificate (`S = 128`, 4 blocks, target truncated `516 < 518`) proves a genuine `Core.Prefix a 516`. -/
theorem cert128_induces_prefix :
    ∃ a : Nat → Nat, Prefix a 516 ∧ (∀ i < seed128.size, a i = seed128[i]!) :=
  checkCertificate_sound cert128_accepted

/-- Single-field tampered certificate: `seed128[128]` changed from `12` to `13`. -/
def cert128TamperSeed : Certificate := {
  seed := seed128.set! 128 13
  knots := knots128
  target := 516
}

private theorem cert128_tamper_seed_bool :
    (match checkCertificate cert128TamperSeed with
      | .error x => x == { stage := .seed, blockId := 127, constraint := "bad_seed_step", witness := 13 }
      | .ok _ => false) = true := by
  decide +kernel

theorem cert128_tamper_seed_rejected :
    checkCertificate cert128TamperSeed =
      .error { stage := .seed, blockId := 127, constraint := "bad_seed_step", witness := 13 } :=
  err_of_checkErrorEq cert128_tamper_seed_bool

theorem cert128_tamper_seed_not_ok : ∀ rep, checkCertificate cert128TamperSeed ≠ .ok rep := by
  intro rep h
  rw [cert128_tamper_seed_rejected] at h
  cases h

/-- Single-field tampered certificate: `knots128[0].g` increased by `1` (breaks exact divisibility). -/
def cert128TamperKnotG : Certificate := {
  seed := seed128
  knots := knots128.set! 0 { knots128[0]! with g := knots128[0]!.g + 1 }
  target := 516
}

private theorem cert128_tamper_knot_g_bool :
    (match checkCertificate cert128TamperKnotG with
      | .error x => x == { stage := .polygon, blockId := 0, constraint := "junction_not_integral", witness := 0 }
      | .ok _ => false) = true := by
  decide +kernel

theorem cert128_tamper_knot_g_not_ok : ∀ rep, checkCertificate cert128TamperKnotG ≠ .ok rep := by
  intro rep h
  have hrej : checkCertificate cert128TamperKnotG =
      .error { stage := .polygon, blockId := 0, constraint := "junction_not_integral", witness := 0 } :=
    err_of_checkErrorEq cert128_tamper_knot_g_bool
  rw [hrej] at h
  cases h

/-! ### 5. ByteSeedCertificate, Seed Junction, Interior Shift Breakpoint, Target Truncation, and Chunked `steps_link` -/

def seedBytes32 : ByteArray := ⟨#[0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 3, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 6, 0, 0, 0, 4, 0, 0, 0, 5, 0, 0, 0, 5, 0, 0, 0, 4, 0, 0, 0, 7, 0, 0, 0, 3, 0, 0, 0, 6, 0, 0, 0, 6, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0, 0, 4, 0, 0, 0, 7, 0, 0, 0, 4, 0, 0, 0, 6, 0, 0, 0, 8, 0, 0, 0]⟩

def knots32 : Array Knot := #[{ x := 32, g := 347376267711948586270712955026063723559809953996921692118372752023739388919808, f := 926336713898529563388567880069503262826159877325124512315660672063305037119488 }, { x := 66, g := 407944437466852442338427008722915859975366561360487525615935180581724718269920, f := 1713722920712279692268850578128581036228395773051480347783972243317114318671080 }, { x := 118, g := 434586865078978292612876969875357325499127796770280929731208606990625084381760, f := 2917960648780368124673988822218935277902403613574142213794331116999410866926456 }]

def byteCert32 : ByteSeedCertificate := {
  seedBytes := seedBytes32
  knots := knots32
  target := 117
}

private theorem byteCert32_check_bool :
    (match checkByteSeedCertificate byteCert32 with
      | .ok x => x == { seedEnd := 32, target := 117, numBlocks := 2, maxSeedHeight := 8 }
      | .error _ => false) = true := by
  decide +kernel

theorem byteCert32_accepted :
    checkByteSeedCertificate byteCert32 = .ok { seedEnd := 32, target := 117, numBlocks := 2, maxSeedHeight := 8 } :=
  ok_of_checkReportEq byteCert32_check_bool

theorem byteCert32_induces_prefix : ∃ a : Nat → Nat, Prefix a 117 :=
  checkByteSeedCertificate_sound byteCert32_accepted

/-- Seed junction negative witness (`left = 33 < 32 + 26`, fails `seed_junction_lower` at `witness := 57`). -/
def cert32BadSeedJunction : Certificate := {
  seed := seed128.extract 0 33
  knots := #[{ x := 32, g := 347376267711948586270712955026063723559809953996921692118372752023739388919808, f := 926336713898529563388567880069503262826159877325124512315660672063305037119488 }, { x := 66, g := 755320705178801028609139963748979583535176515357409217734307932605464107189776, f := 1713722920712279692268850578128581036228395773051480347783972243317114318671080 }, { x := 118, g := 781963132790926878883589924901421049058937750767202621849581359014364473301668, f := 2917960648780368124673988822218935277902403613574142213794331116999410866926456 }]
  target := 117
}

private theorem cert32_bad_junc_bool :
    (match checkCertificate cert32BadSeedJunction with
      | .error x => x == { stage := .block, blockId := 0, constraint := "seed_junction_lower", witness := 57 }
      | .ok _ => false) = true := by
  decide +kernel

theorem cert32_bad_junc_rejected :
    checkCertificate cert32BadSeedJunction =
      .error { stage := .block, blockId := 0, constraint := "seed_junction_lower", witness := 57 } :=
  err_of_checkErrorEq cert32_bad_junc_bool

theorem cert32_bad_junc_not_ok : ∀ rep, checkCertificate cert32BadSeedJunction ≠ .ok rep := by
  intro rep h
  rw [cert32_bad_junc_rejected] at h
  cases h

/-- Interior shift breakpoint: blocks 0..2 and block 3 endpoints (`255`, `354`) pass; strictly fails at `t = 297 = 215 + 82`. -/
def knots128IntBreak : Array Knot := #[{ x := 128, g := 1157920892373161954235709850086879078532699846656405640394575840079131296399360, f := 1736881338559742931353564775130318617799049769984608460591863760118696944599040 }, { x := 180, g := 1250554563763014910574566638093829404815315834388918091626141907285461800111296, f := 2339000202593787147556133897175495738636053690245939393597043196959845218726728 }, { x := 215, g := 1255942908509701901846752614623936663893636318823853840645799834462067658619831, f := 2744272514924393831538632344705903416122498636575681367735144740987541172466518 }, { x := 254, g := 1335392332115107964647282013248709654133553248896417118744160335172447657471222, f := 3195861662949926993690559186239786256750251576771679567489029318618402378062284 }, { x := 354, g := 1430303880670285174010864787845994824505086023212515941727322289277294485044922, f := 4353782555323088947926269036326665335282951423428085207883605158697533674461684 }, { x := 518, g := 1526699325517594087967543171305004047286488446995079660013977333832105415303474, f := 6252772818815074552872833190469147024076579171944590458130709536427309000556700 }]

def cert128IntBreak : Certificate := { seed := seed128, knots := knots128IntBreak, target := 516 }

private theorem cert128_int_break_bool :
    (match checkCertificate cert128IntBreak with
      | .error x => x == { stage := .block, blockId := 3, constraint := "G_shift", witness := 297 }
      | .ok _ => false) = true := by
  decide +kernel

theorem cert128_int_break_rejected :
    checkCertificate cert128IntBreak =
      .error { stage := .block, blockId := 3, constraint := "G_shift", witness := 297 } :=
  err_of_checkErrorEq cert128_int_break_bool

theorem cert128_int_break_not_ok : ∀ rep, checkCertificate cert128IntBreak ≠ .ok rep := by
  intro rep h
  rw [cert128_int_break_rejected] at h
  cases h

/-- Target truncation uncovered: `target := 519 > knots128[4].x = 518` is rejected. -/
def cert128TargetUncovered : Certificate := { seed := seed128, knots := knots128, target := 519 }

private theorem cert128_target_uncovered_bool :
    (match checkCertificate cert128TargetUncovered with
      | .error x => x == { stage := .polygon, blockId := 4, constraint := "target_not_covered", witness := 518 }
      | .ok _ => false) = true := by
  decide +kernel

theorem cert128_target_uncovered_rejected :
    checkCertificate cert128TargetUncovered =
      .error { stage := .polygon, blockId := 4, constraint := "target_not_covered", witness := 518 } :=
  err_of_checkErrorEq cert128_target_uncovered_bool

theorem cert128_target_uncovered_not_ok : ∀ rep, checkCertificate cert128TargetUncovered ≠ .ok rep := by
  intro rep h
  rw [cert128_target_uncovered_rejected] at h
  cases h

/-- Small-scale chunked seed verification (`S = 256` split into `[0, 128)` and `[128, 256)`) linked via `steps_link`. -/
def tree256 : NTree := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 1) (.leaf 2))) (.node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 2) (.leaf 4)))) (.node (.node (.node (.leaf 3) (.leaf 3)) (.node (.leaf 4) (.leaf 3))) (.node (.node (.leaf 5) (.leaf 3)) (.node (.leaf 4) (.leaf 5))))) (.node (.node (.node (.node (.leaf 3) (.leaf 6)) (.node (.leaf 4) (.leaf 5))) (.node (.node (.leaf 5) (.leaf 4)) (.node (.leaf 7) (.leaf 3)))) (.node (.node (.node (.leaf 6) (.leaf 6)) (.node (.leaf 5) (.leaf 7))) (.node (.node (.leaf 4) (.leaf 7)) (.node (.leaf 4) (.leaf 6)))))) (.node (.node (.node (.node (.node (.leaf 8) (.leaf 4)) (.node (.leaf 8) (.leaf 7))) (.node (.node (.leaf 6) (.leaf 9)) (.node (.leaf 5) (.leaf 8)))) (.node (.node (.node (.leaf 5) (.leaf 7)) (.node (.leaf 7) (.leaf 6))) (.node (.node (.leaf 9) (.leaf 8)) (.node (.leaf 7) (.leaf 5))))) (.node (.node (.node (.node (.leaf 6) (.leaf 10)) (.node (.leaf 5) (.leaf 8))) (.node (.node (.leaf 8) (.leaf 7)) (.node (.leaf 10) (.leaf 6)))) (.node (.node (.node (.leaf 9) (.leaf 6)) (.node (.leaf 8) (.leaf 11))) (.node (.node (.leaf 6) (.leaf 10)) (.node (.leaf 9) (.leaf 8))))))) (.node (.node (.node (.node (.node (.node (.leaf 11) (.leaf 7)) (.node (.leaf 11) (.leaf 7))) (.node (.node (.leaf 9) (.leaf 12)) (.node (.leaf 10) (.leaf 11)))) (.node (.node (.node (.leaf 10) (.leaf 10)) (.node (.leaf 7) (.leaf 9))) (.node (.node (.leaf 12) (.leaf 9)) (.node (.leaf 10) (.leaf 10))))) (.node (.node (.node (.node (.leaf 9) (.leaf 12)) (.node (.leaf 10) (.leaf 12))) (.node (.node (.leaf 9) (.leaf 10)) (.node (.leaf 13) (.leaf 10)))) (.node (.node (.node (.leaf 12) (.leaf 9)) (.node (.leaf 10) (.leaf 8))) (.node (.node (.leaf 11) (.leaf 13)) (.node (.leaf 10) (.leaf 11)))))) (.node (.node (.node (.node (.node (.leaf 14) (.leaf 10)) (.node (.leaf 13) (.leaf 10))) (.node (.node (.leaf 13) (.leaf 9)) (.node (.leaf 12) (.leaf 10)))) (.node (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 10) (.leaf 11))) (.node (.node (.leaf 14) (.leaf 12)) (.node (.leaf 10) (.leaf 11))))) (.node (.node (.node (.node (.leaf 13) (.leaf 11)) (.node (.leaf 12) (.leaf 10))) (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 12) (.leaf 14)))) (.node (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 15) (.leaf 11))) (.node (.node (.leaf 13) (.leaf 11)) (.node (.leaf 12) (.leaf 10)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 12) (.leaf 11)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 16) (.leaf 12)) (.node (.leaf 15) (.leaf 13)))) (.node (.node (.node (.leaf 13) (.leaf 11)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 12) (.leaf 13))))) (.node (.node (.node (.node (.leaf 16) (.leaf 14)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 17)) (.node (.leaf 12) (.leaf 12)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 15) (.leaf 13)))))) (.node (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 16) (.leaf 14)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 15) (.leaf 18))))) (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 16)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 19)) (.node (.leaf 14) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 14))))))) (.node (.node (.node (.node (.node (.node (.leaf 19) (.leaf 14)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 17)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 17) (.leaf 16))))) (.node (.node (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 16) (.leaf 17)) (.node (.leaf 17) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 17)) (.node (.leaf 20) (.leaf 18)))))) (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 15) (.leaf 17)))) (.node (.node (.node (.leaf 16) (.leaf 19)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 16) (.leaf 17)) (.node (.leaf 16) (.leaf 18))))) (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 17) (.leaf 18))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 17) (.leaf 18)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 18) (.leaf 17))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))))))

def seed256Fn (i : Nat) : Nat := NTree.get tree256 i 9

private def isOkUnit : Except CheckError Unit → Bool
  | .ok () => true
  | .error _ => false

private theorem ok_of_unitEq {c : Except CheckError Unit}
    (h : isOkUnit c = true) : c = .ok () := by
  cases c with
  | error e => cases h
  | ok u => cases u; rfl

private theorem seed256_init_bool :
    isOkUnit (checkSeedInit seed256Fn) = true := by
  decide +kernel

private theorem seed256_chunk0_bool :
    isOkUnit (checkSeedRange seed256Fn 0 128) = true := by
  decide +kernel

private theorem seed256_chunk1_bool :
    isOkUnit (checkSeedRange seed256Fn 128 128) = true := by
  decide +kernel

theorem tree256_prefix_linked : Prefix seed256Fn 256 := by
  have h0 := ok_of_unitEq seed256_init_bool
  have h1 := checkSeedRange_sound 0 128 (ok_of_unitEq seed256_chunk0_bool)
  have h2 := checkSeedRange_sound 128 128 (ok_of_unitEq seed256_chunk1_bool)
  exact prefix_of_init_and_steps h0 (steps_link h1 h2)

/-- Cross-chunk step (`n = 200` in chunk 2) reuses and agrees with any global certified `Prefix a 256`. -/
theorem tree256_cross_chunk_agree {a : Nat → Nat} (ha : Prefix a 256) (n : Nat) (hn : n ≤ 256) :
    a n = seed256Fn n :=
  Prefix.agree ha tree256_prefix_linked n hn hn

/-- Direct chunk-2 step soundness at `n = 200` referencing chunk-1 indices through the global linked `Prefix`. -/
theorem tree256_cross_chunk_step_200 :
    seed256Fn 201 = seed256Fn (200 - seed256Fn (seed256Fn 200) ^ 2) + 1 := by
  have hstep := tree256_prefix_linked.2 200 (by decide)
  obtain ⟨p, hp1, hp2⟩ := hstep
  have hp_eq : p = 200 - seed256Fn (seed256Fn 200) ^ 2 := by omega
  rw [← hp_eq]
  exact hp2

#print axioms checkWithSummary_sound
#print axioms checkCertificate_sound
#print axioms checkByteSeedCertificate_sound
#print axioms cert128_accepted
#print axioms cert128_induces_prefix
#print axioms cert128_tamper_seed_not_ok
#print axioms cert128_tamper_knot_g_not_ok
#print axioms byteCert32_induces_prefix
#print axioms cert32_bad_junc_not_ok
#print axioms cert128_int_break_not_ok
#print axioms cert128_target_uncovered_not_ok
#print axioms tree256_prefix_linked
#print axioms tree256_cross_chunk_agree

end PilotTests

end Mr002FormalF1
