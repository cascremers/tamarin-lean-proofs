import External.double_ratchet_clone_detection.double_ratchet.CounterProgress

namespace double_ratchet.SendCounterLowerBound
open Tamarin.Semantics ThreadOrigin CounterOrder
private abbrev T := double_ratchet.deep
private abbrev R := T.rules
private abbrev E := T.sig.equations
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev zero : Q := cls (.pub "0".toUTF8)
private abbrev tracked := ["UserState","UserData"]
private abbrev bound (f : GFact FV PV E) := Weak T zero (f.args[10]?.getD zero)
variable {tr : Trace FV PV E}

private theorem increment {m : Msg FV PV} (h : Weak T zero (cls m)) :
    Weak T zero (cls (.app "union" [m,.pub "0".toUTF8])) :=
  Or.inr (advance (by decide) (by decide +kernel) h ⟨_,.pub _,Msg.cls_binary ..⟩)

private theorem initial : Weak T zero (cls (.app "union" [.pub "0".toUTF8,.pub "0".toUTF8])) :=
  increment (Or.inl rfl)

/-- Saved copies of the user state preserve the send counter's lower bound
even when the clone rule starts a new thread from a saved copy. -/
private theorem state {r σ t} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (name : p.name ∈ tracked) : bound (p.inst E σ) := by
  apply (fire.tracked_premise tracked (fun _ => bound) _ p hp name).choose_spec.2
  intro name h ep he u τ step ih
  rcases List.mem_cons.mp h with rfl | h
  · change ep ∈ [(R[2],R[2].conclusions[0]), (R[3],R[3].conclusions[0]), (R[4],R[4].conclusions[0]), (R[5],R[5].conclusions[0]), (R[6],R[6].conclusions[0]), (R[8],R[8].conclusions[0]), (R[10],R[10].conclusions[0]), (R[12],R[12].conclusions[0]), (R[14],R[14].conclusions[0]), (R[15],R[15].conclusions[0]), (R[16],R[16].conclusions[0]), (R[17],R[17].conclusions[0]), (R[18],R[18].conclusions[0]), (R[19],R[19].conclusions[0]), (R[20],R[20].conclusions[0]), (R[21],R[21].conclusions[0])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact initial
      | exact (ih _ (List.getElem_mem (n := 0) (by decide)) (by decide +kernel)).choose_spec.2
      | exact increment (ih _ (List.getElem_mem (n := 0) (by decide)) (by decide +kernel)).choose_spec.2
  · obtain rfl := List.mem_singleton.mp h
    change ep ∈ [(R[3],R[3].conclusions[1]), (R[4],R[4].conclusions[1]), (R[5],R[5].conclusions[1]), (R[6],R[6].conclusions[1]), (R[8],R[8].conclusions[1]), (R[10],R[10].conclusions[1]), (R[12],R[12].conclusions[1]), (R[14],R[14].conclusions[1]), (R[15],R[15].conclusions[1]), (R[16],R[16].conclusions[1]), (R[17],R[17].conclusions[1]), (R[18],R[18].conclusions[1]), (R[19],R[19].conclusions[1]), (R[20],R[20].conclusions[1])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact initial
      | exact (ih _ (List.getElem_mem (n := 0) (by decide)) (by decide +kernel)).choose_spec.2
      | exact increment (ih _ (List.getElem_mem (n := 0) (by decide)) (by decide +kernel)).choose_spec.2

theorem chain (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {th a b e s n t}
    (seen : tr.actionOccursAt (row "ChainStep" [th,a,b,e,s,n]) t) : Weak T zero s := by
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action valid seen
  have count := congrArg (fun f : GFact FV PV E => f.args[4]?) eq
  change ep ∈ [(R[5],R[5].actions[1]), (R[6],R[6].actions[4]), (R[8],R[8].actions[4]), (R[10],R[10].actions[2]), (R[12],R[12].actions[2]), (R[14],R[14].actions[2]), (R[15],R[15].actions[3]), (R[16],R[16].actions[1]), (R[17],R[17].actions[1]), (R[18],R[18].actions[1]), (R[19],R[19].actions[1])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact (Option.some.inj count) ▸ initial
    | exact (Option.some.inj count) ▸ state fire _ (List.getElem_mem (n := 0) (by decide)) (by decide +kernel)

#tamarin_check_axioms chain
end double_ratchet.SendCounterLowerBound
