import Distribution.examples.sp14.GDH.Variants.executable2_executable3_executable4_executable5_secure.Theory
import Distribution.examples.sp14.GDH.Variants.executable2_executable3_executable4_executable5_secure.GDHRun

namespace GDH_executable2_executable3_executable4_executable5_secure
open Tamarin.Semantics GroundExecution Run

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def blank : GroundBindings T.sig := {}
private def θ : Valuation FV PV := ⟨blank.subst, fun _ => 0⟩
private theorem sorted : θ.RespectsSorts T.sig := blank.sorted
private def inverse (x : V) : V := .app "inv" [x] rfl

private theorem kf :
    tr.actionOccursAt ⟨"ExpKeyFor", false,
      [cls gid.term, cls (idx 2).term, cls first.term, cls unit.term]⟩ ((82+1 : Nat) : Rat) :=
  hasAction_sound (rep := rep) (as := steps) (i := 82)
    (args := [gid.term, (idx 2).term, first.term, unit.term]) (by decide +kernel)

private theorem expWith (x : V) :
    tr.actionOccursAt ⟨"Exp", false,
      [cls gid.term, cls (idx 2).term, cls (mult (inverse x) x).term]⟩ ((82+1 : Nat) : Rat) := by
  have commute : EqE E (mult (inverse x) x).term (mult x (inverse x)).term :=
    EqE.inst (List.getElem_mem (l := E) (n := 6) (by decide))
      (fun i => if i = 0 then (inverse x).term else x.term)
  have cancel : EqE E (mult x (inverse x)).term unit.term :=
    EqE.inst (List.getElem_mem (l := E) (n := 10) (by decide)) (fun _ => x.term)
  rw [show cls (mult (inverse x) x).term = cls unit.term from Msg.cls_eq_iff.mpr (commute.trans cancel)]
  exact hasAction_sound (rep := rep) (as := steps) (name := "Exp") (i := 82)
    (args := [gid.term, (idx 2).term, unit.term]) (by decide +kernel)

/-- Both occurrences may be the very same event, with a unit factor. -/
theorem Exp_subterm_refutation : ¬ Exp_subterm := by
  intro h
  have one : cls (mult unit unit).term = cls unit.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (List.getElem_mem (l := E) (n := 9) (by decide)) (fun _ => unit.term))
  have second := kf
  rw [← one] at second
  exact h tr admissible θ sorted ⟨gid.term, gid.built, first.term, first.built,
    first.term, first.built, first.term, first.built, unit.term, unit.built, unit.term, unit.built,
    _, _, kf, second⟩

/-- Name 8 never occurs as a session exponent, but inverse cancellation lets
it occur as a factor of the unit exponent. -/
theorem Exp_earlier_Esk_refutation : ¬ Exp_earlier_Esk := by
  intro h
  let x : V := .fresh 8
  obtain ⟨r, _, s, _, t, seen, _⟩ :=
    h tr admissible θ sorted _ (inverse x).term (inverse x).built x.term ⟨8,rfl⟩
      (idx 2).term (idx 2).built gid.term gid.built (expWith x)
  obtain ⟨i,hi,_⟩ := data_of_occurs (xs := [gid.term, r, x.term]) seen
  have bound : (data "Esk").all (fun row => row.2[2]? != some 8) = true := by decide +kernel
  have bad : (some 8 != some 8) = true := List.all_eq_true.mp bound _ hi
  contradiction

theorem Exp_earlier_Esk_2_refutation : ¬ Exp_earlier_Esk_2 := by
  intro h
  let x : V := .fresh 6
  have seen := hasAction_sound (rep := rep) (as := steps) (name := "Esk") (i := 70)
    (args := [gid.term, (idx 6).term, (.fresh 6)]) (by decide +kernel)
  obtain ⟨r, _, eq⟩ := h tr admissible θ sorted _ _ gid.term gid.built
    (inverse x).term (inverse x).built x.term x.built (idx 6).term (idx 6).built
    (idx 2).term (idx 2).built ⟨expWith x, seen⟩
  have bad : 2 = 6 + size r := size_eq eq
  omega

theorem Esk_Exp_same_gid_refutation : ¬ Esk_Exp_same_gid := by
  intro h
  let x : V := .fresh 7
  have seen := hasAction_sound (rep := rep) (as := steps) (name := "Esk") (i := 24)
    (args := [other.term, first.term, (.fresh 7)]) (by decide +kernel)
  have eq := h tr admissible θ sorted other.term other.built gid.term gid.built
    first.term first.built (idx 2).term (idx 2).built x.term x.built
    (inverse x).term (inverse x).built _ _ ⟨seen, expWith x⟩
  have bad : 3 = 2 := size_eq eq
  contradiction

#tamarin_check_axioms Exp_subterm_refutation
#tamarin_check_axioms Exp_earlier_Esk_refutation
#tamarin_check_axioms Exp_earlier_Esk_2_refutation
#tamarin_check_axioms Esk_Exp_same_gid_refutation

end GDH_executable2_executable3_executable4_executable5_secure
