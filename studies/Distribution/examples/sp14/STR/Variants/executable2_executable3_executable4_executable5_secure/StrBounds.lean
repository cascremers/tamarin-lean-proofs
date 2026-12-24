import Distribution.examples.sp14.STR.Variants.executable2_executable3_executable4_executable5_secure.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "executable2,executable3,executable4,executable5,secure"
set_option tamarin.namespaceSuffix "_executable2_executable3_executable4_executable5_secure"

namespace STR_executable2_executable3_executable4_executable5_secure.Replay
open DY Tamarin

/-- For at most five participants, the positive gap between a non-leader
    and a later participant is one, two or three. -/
private def gap (x y : Bytes) : Bool :=
  let one : GTerm := .pub "1"
  let two : GTerm := .app "union" [one, one]
  let three : GTerm := .app "union" [two, one]
  [one, two, three].any fun t =>
    t.wellSorted sig && decide (Tamarin.app sig "union" [x, t.eval sig] = y)

private theorem gap_sound {x y : Bytes} (h : gap x y = true) :
    ∃ z, IsNormal sig z ∧ Tamarin.app sig "union" [x, z] = y := by
  obtain ⟨t, _, ht⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true] at ht
  obtain ⟨hs, he⟩ := ht
  exact ⟨_, GTerm.isNormal_eval sig t hs, of_decide_eq_true he⟩

def ordered (a : LAction TamarinDyLean.DFact) : Bool :=
  match a with
  | .user ⟨"Less", _, [x,y]⟩ => gap x y
  | .user ⟨"Leq", _, [x,y]⟩ => gap x y || decide (x = y)
  | _ => true


/-- Only the bounds need extra witnesses. The generic evaluator checks
    uniqueness and disequality on each concrete trace. -/
theorem restrictions_of_order (tr : ExecTrace)
    (check : (actionsOf (A := TamarinDyLean.DFact) tr).all (fun p => ordered p.2) = true)
    (unique : TamarinDyLean.Replay.eval sig tr Unique.deep = some true)
    (ineq : TamarinDyLean.Replay.eval sig tr InEq.deep = some true) :
    theoryData.restrictionsHold tr := by
  intro f hf
  change f ∈ [_, _, _, _] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact TamarinDyLean.ev_true (actionAt_iff tr) unique
  · unfold Tamarin.Semantics.Theory.formula Less.deep
    rw [TamarinDyLean.dsl_all_msg]
    intro x _
    rw [TamarinDyLean.dsl_all_msg]
    intro y _ i h
    change ActionAt tr i (.user (⟨"Less", false, [x, y]⟩ : TamarinDyLean.DFact)) at h
    rw [actionAt_iff] at h
    obtain ⟨z, hz, eq⟩ := gap_sound (x := x) (y := y) (List.all_eq_true.mp check _ h)
    rw [TamarinDyLean.dsl_ex_msg]
    exact ⟨z, ⟨rfl, fun _ => hz⟩, eq⟩
  · unfold Tamarin.Semantics.Theory.formula Leq.deep
    rw [TamarinDyLean.dsl_all_msg]
    intro x _
    rw [TamarinDyLean.dsl_all_msg]
    intro y _ i h
    change ActionAt tr i (.user (⟨"Leq", false, [x, y]⟩ : TamarinDyLean.DFact)) at h
    rw [actionAt_iff] at h
    have test : (gap x y || decide (x = y)) = true := List.all_eq_true.mp check _ h
    rw [Tamarin.Semantics.Formula.dsl]
    rw [Bool.or_eq_true] at test
    rcases test with lt | eq
    · obtain ⟨z, hz, eq⟩ := gap_sound lt
      left
      rw [TamarinDyLean.dsl_ex_msg]
      exact ⟨z, ⟨rfl, fun _ => hz⟩, eq⟩
    · exact Or.inr (show x = y from of_decide_eq_true eq)
  · exact TamarinDyLean.ev_true (actionAt_iff tr) ineq

end STR_executable2_executable3_executable4_executable5_secure.Replay
