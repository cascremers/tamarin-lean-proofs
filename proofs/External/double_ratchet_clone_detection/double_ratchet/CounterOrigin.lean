import External.double_ratchet_clone_detection.double_ratchet.ThreadOrigin
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace double_ratchet.CounterOrigin
open Tamarin.Semantics ThreadOrigin
private abbrev T := double_ratchet.deep
private abbrev R := T.rules
private abbrev E := T.sig.equations
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
private abbrev atIndex (xs : List Q) (i : Nat) := xs[i]?.getD (cls (.pub "0".toUTF8))
private abbrev atField (f : GFact FV PV E) (i : Nat) := atIndex f.args i
variable {tr : Trace FV PV E}

def History (tr : Trace FV PV E) (t : Rat) (thread user peer epoch count : Q) :=
  count = cls (.pub "0".toUTF8) ∨
    (∃ (m : Msg FV PV), m.Built T.sig ∧ ∃ u, u ≤ t ∧
      tr.actionOccursAt (row "ReceivesMessage" [thread,user,peer,cls m,epoch,count]) u) ∨
    ∃ u, u < t ∧ tr.actionOccursAt (row "CloneUser" [user,peer]) u

private def Stored (tr : Trace FV PV E) (t : Rat) (f : GFact FV PV E) :=
  History tr t (atField f 0) (atField f 1) (atField f 2) (atField f 9) (atField f 11) ∨
    tr.actionOccursAt (row "CloneUser" [atField f 1,atField f 2]) t

private theorem previous {u t th a b e n} (lt : u < t) (h : History tr u th a b e n ∨ tr.actionOccursAt (row "CloneUser" [a,b]) u) :
    History tr t th a b e n := by
  rcases h with (zero | ⟨m,hm,j,le,event⟩ | ⟨j,l,event⟩) | copy
  · exact Or.inl zero
  · exact Or.inr (Or.inl ⟨m,hm,j,Std.le_trans le (Std.le_of_lt lt),event⟩)
  · exact Or.inr (Or.inr ⟨j,Std.lt_trans l lt,event⟩)
  · exact Or.inr (Or.inr ⟨u,lt,copy⟩)

private theorem state {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (hn : p.name = "UserState") : ∃ u, u < t ∧ Stored tr u (p.inst E σ) := by
  apply fire.tracked_premise ["UserState"] (Stored tr) _ p hp (by simp [hn])
  intro name hn ep he t σ current ih
  obtain rfl := List.mem_singleton.mp hn
  change ep ∈ [(R[2],R[2].conclusions[0]), (R[3],R[3].conclusions[0]), (R[4],R[4].conclusions[0]), (R[5],R[5].conclusions[0]), (R[6],R[6].conclusions[0]), (R[8],R[8].conclusions[0]), (R[10],R[10].conclusions[0]), (R[12],R[12].conclusions[0]), (R[14],R[14].conclusions[0]), (R[15],R[15].conclusions[0]), (R[16],R[16].conclusions[0]), (R[17],R[17].conclusions[0]), (R[18],R[18].conclusions[0]), (R[19],R[19].conclusions[0]), (R[20],R[20].conclusions[0]), (R[21],R[21].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)
  · obtain ⟨u,lt,old⟩ := ih R[6].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact Or.inl (previous lt old)
  · obtain ⟨u,lt,old⟩ := ih R[8].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact Or.inl (previous lt old)
  · obtain ⟨u,lt,old⟩ := ih R[10].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact Or.inl (previous lt old)
  · obtain ⟨u,lt,old⟩ := ih R[12].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact Or.inl (previous lt old)
  · exact Or.inl (Or.inr (Or.inl ⟨(R[14].actions[6].args[3]).inst σ,T.built_term (by intro h; contradiction) current.sorted _ (by decide +kernel),t,Std.le_refl _,current.action R[14].actions[6] (List.getElem_mem ..)⟩))
  · exact Or.inl (Or.inr (Or.inl ⟨(R[15].actions[2].args[3]).inst σ,T.built_term (by intro h; contradiction) current.sorted _ (by decide +kernel),t,Std.le_refl _,current.action R[15].actions[2] (List.getElem_mem ..)⟩))
  · exact Or.inl (Or.inr (Or.inl ⟨(R[16].actions[0].args[3]).inst σ,T.built_term (by intro h; contradiction) current.sorted _ (by decide +kernel),t,Std.le_refl _,current.action R[16].actions[0] (List.getElem_mem ..)⟩))
  · exact Or.inl (Or.inr (Or.inl ⟨(R[17].actions[0].args[3]).inst σ,T.built_term (by intro h; contradiction) current.sorted _ (by decide +kernel),t,Std.le_refl _,current.action R[17].actions[0] (List.getElem_mem ..)⟩))
  · obtain ⟨u,lt,old⟩ := ih R[18].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact Or.inl (previous lt old)
  · obtain ⟨u,lt,old⟩ := ih R[19].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact Or.inl (previous lt old)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (current.action R[21].actions[1] (List.getElem_mem ..))

/-- A stored receive counter is zero or comes from an earlier delivery,
unless a clone already occurred. The strict time bound applies to the
premise of the current rule. -/
theorem before {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (hn : p.name = "UserState") :
    let f := p.inst E σ
    let th := atField f 0
    let a := atField f 1
    let b := atField f 2
    let e := atField f 9
    let n := atField f 11
    n = cls (.pub "0".toUTF8) ∨
    (∃ (m : Msg FV PV), m.Built T.sig ∧ ∃ u, u < t ∧
      tr.actionOccursAt (row "ReceivesMessage" [th,a,b,cls m,e,n]) u) ∨
    ∃ u, u < t ∧ tr.actionOccursAt (row "CloneUser" [a,b]) u := by
  obtain ⟨v,vt,h⟩ := state fire p hp hn
  rcases h with (zero | ⟨m,hm,u,uv,recv⟩ | ⟨u,uv,clone⟩) | clone
  · exact Or.inl zero
  · exact Or.inr (Or.inl ⟨m,hm,u,Std.lt_of_le_of_lt uv vt,recv⟩)
  · exact Or.inr (Or.inr ⟨u,Std.lt_trans uv vt,clone⟩)
  · exact Or.inr (Or.inr ⟨v,vt,clone⟩)

#tamarin_check_axioms before

theorem counter (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {t th a b e s n}
    (seen : tr.actionOccursAt (row "ChainStep" [th,a,b,e,s,n]) t) : History tr t th a b e n := by
  obtain ⟨ep,he,σ,current,eq⟩ := T.firing_of_action valid seen
  have fields := congrArg Fact.args eq
  have h : History tr t (atField (ep.2.inst E σ) 0) (atField (ep.2.inst E σ) 1)
      (atField (ep.2.inst E σ) 2) (atField (ep.2.inst E σ) 3) (atField (ep.2.inst E σ) 5) := by
    change ep ∈ [(R[5],R[5].actions[1]), (R[6],R[6].actions[4]), (R[8],R[8].actions[4]), (R[10],R[10].actions[2]), (R[12],R[12].actions[2]), (R[14],R[14].actions[2]), (R[15],R[15].actions[3]), (R[16],R[16].actions[1]), (R[17],R[17].actions[1]), (R[18],R[18].actions[1]), (R[19],R[19].actions[1])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · obtain ⟨u,lt,old⟩ := state current R[6].premises[0] (List.getElem_mem ..) rfl
      exact previous lt old
    · obtain ⟨u,lt,old⟩ := state current R[8].premises[0] (List.getElem_mem ..) rfl
      exact previous lt old
    · obtain ⟨u,lt,old⟩ := state current R[10].premises[0] (List.getElem_mem ..) rfl
      exact previous lt old
    · obtain ⟨u,lt,old⟩ := state current R[12].premises[0] (List.getElem_mem ..) rfl
      exact previous lt old
    · exact Or.inr (Or.inl ⟨(R[14].actions[6].args[3]).inst σ,T.built_term (by intro h; contradiction) current.sorted _ (by decide +kernel),t,Std.le_refl _,current.action R[14].actions[6] (List.getElem_mem ..)⟩)
    · exact Or.inr (Or.inl ⟨(R[15].actions[2].args[3]).inst σ,T.built_term (by intro h; contradiction) current.sorted _ (by decide +kernel),t,Std.le_refl _,current.action R[15].actions[2] (List.getElem_mem ..)⟩)
    · exact Or.inr (Or.inl ⟨(R[16].actions[0].args[3]).inst σ,T.built_term (by intro h; contradiction) current.sorted _ (by decide +kernel),t,Std.le_refl _,current.action R[16].actions[0] (List.getElem_mem ..)⟩)
    · exact Or.inr (Or.inl ⟨(R[17].actions[0].args[3]).inst σ,T.built_term (by intro h; contradiction) current.sorted _ (by decide +kernel),t,Std.le_refl _,current.action R[17].actions[0] (List.getElem_mem ..)⟩)
    · exact Or.inr (Or.inl ⟨(R[18].actions[0].args[3]).inst σ,T.built_term (by intro h; contradiction) current.sorted _ (by decide +kernel),t,Std.le_refl _,current.action R[18].actions[0] (List.getElem_mem ..)⟩)
    · exact Or.inr (Or.inl ⟨(R[19].actions[0].args[3]).inst σ,T.built_term (by intro h; contradiction) current.sorted _ (by decide +kernel),t,Std.le_refl _,current.action R[19].actions[0] (List.getElem_mem ..)⟩)
  unfold atField at h
  rw [fields] at h
  exact h

end double_ratchet.CounterOrigin
