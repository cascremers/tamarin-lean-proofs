import External.double_ratchet_clone_detection.double_ratchet.Theory
import TamarinDyLean.ProtocolProofs.FiringInduction
import TamarinDyLean.Replay.Kernel

namespace double_ratchet.ThreadOrigin
open Tamarin.Semantics

private abbrev T := double_ratchet.deep
private abbrev R := T.rules
private abbrev E := T.sig.equations
abbrev Q := MsgE FV PV E
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev row (s : String) (xs : List Q) : GFact FV PV E := ⟨s,false,xs⟩

private def Born (tr : Trace FV PV E) (t : Rat) (args : List Q) : Prop :=
  ∃ q, q ≤ t ∧ (tr.actionOccursAt (row "StartChain" (args.take 3)) q ∨
    tr.actionOccursAt (row "CloneUser" ((args.drop 1).take 2)) q)

private theorem stateBorn {tr : Trace FV PV E} {t r σ} (fire : FiringAt T tr t r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (h : p.name = "UserState") :
    ∃ u, u < t ∧ Born tr u (p.inst E σ).args := by
  apply fire.tracked_premise ["UserState"] (fun u f => Born tr u f.args) _ p hp (by simp [h])
  intro name hn ep he t σ current ih
  obtain rfl := List.mem_singleton.mp hn
  change ep ∈ [(R[2],R[2].conclusions[0]), (R[3],R[3].conclusions[0]), (R[4],R[4].conclusions[0]), (R[5],R[5].conclusions[0]), (R[6],R[6].conclusions[0]), (R[8],R[8].conclusions[0]), (R[10],R[10].conclusions[0]), (R[12],R[12].conclusions[0]), (R[14],R[14].conclusions[0]), (R[15],R[15].conclusions[0]), (R[16],R[16].conclusions[0]), (R[17],R[17].conclusions[0]), (R[18],R[18].conclusions[0]), (R[19],R[19].conclusions[0]), (R[20],R[20].conclusions[0]), (R[21],R[21].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨t,Rat.le_refl,Or.inl (current.action R[2].actions[0] (List.getElem_mem ..))⟩
  · obtain ⟨_,lt,q,le,born⟩ := ih R[3].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact ⟨q,Rat.le_trans le (Rat.le_of_lt lt),born⟩
  · obtain ⟨_,lt,q,le,born⟩ := ih R[4].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact ⟨q,Rat.le_trans le (Rat.le_of_lt lt),born⟩
  · obtain ⟨_,lt,q,le,born⟩ := ih R[5].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact ⟨q,Rat.le_trans le (Rat.le_of_lt lt),born⟩
  · obtain ⟨_,lt,q,le,born⟩ := ih R[6].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact ⟨q,Rat.le_trans le (Rat.le_of_lt lt),born⟩
  · obtain ⟨_,lt,q,le,born⟩ := ih R[8].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact ⟨q,Rat.le_trans le (Rat.le_of_lt lt),born⟩
  · obtain ⟨_,lt,q,le,born⟩ := ih R[10].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact ⟨q,Rat.le_trans le (Rat.le_of_lt lt),born⟩
  · obtain ⟨_,lt,q,le,born⟩ := ih R[12].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact ⟨q,Rat.le_trans le (Rat.le_of_lt lt),born⟩
  · obtain ⟨_,lt,q,le,born⟩ := ih R[14].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact ⟨q,Rat.le_trans le (Rat.le_of_lt lt),born⟩
  · obtain ⟨_,lt,q,le,born⟩ := ih R[15].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact ⟨q,Rat.le_trans le (Rat.le_of_lt lt),born⟩
  · obtain ⟨_,lt,q,le,born⟩ := ih R[16].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact ⟨q,Rat.le_trans le (Rat.le_of_lt lt),born⟩
  · obtain ⟨_,lt,q,le,born⟩ := ih R[17].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact ⟨q,Rat.le_trans le (Rat.le_of_lt lt),born⟩
  · obtain ⟨_,lt,q,le,born⟩ := ih R[18].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact ⟨q,Rat.le_trans le (Rat.le_of_lt lt),born⟩
  · obtain ⟨_,lt,q,le,born⟩ := ih R[19].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact ⟨q,Rat.le_trans le (Rat.le_of_lt lt),born⟩
  · obtain ⟨_,lt,q,le,born⟩ := ih R[20].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact ⟨q,Rat.le_trans le (Rat.le_of_lt lt),born⟩
  · exact ⟨t,Rat.le_refl,Or.inr (current.action R[21].actions[1] (List.getElem_mem ..))⟩

theorem start_or_clone {tr : Trace FV PV E} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {t thread user partner} (seen : tr.actionOccursAt (row "Step" [thread,user,partner]) t) :
    ∃ q, q < t ∧ (tr.actionOccursAt (row "StartChain" [thread,user,partner]) q ∨
      tr.actionOccursAt (row "CloneUser" [user,partner]) q) := by
  obtain ⟨ep,he,σ,current,same⟩ := T.firing_of_action valid seen
  have fields := congrArg Fact.args same
  have carry : ∃ q, q < t ∧ (tr.actionOccursAt (row "StartChain" ((ep.2.inst E σ).args.take 3)) q ∨
      tr.actionOccursAt (row "CloneUser" (((ep.2.inst E σ).args.drop 1).take 2)) q) := by
    change ep ∈ [(R[3],R[3].actions[0]), (R[4],R[4].actions[2]), (R[5],R[5].actions[2]), (R[6],R[6].actions[6]), (R[8],R[8].actions[6]), (R[10],R[10].actions[4]), (R[12],R[12].actions[4]), (R[14],R[14].actions[4]), (R[15],R[15].actions[5]), (R[16],R[16].actions[3]), (R[17],R[17].actions[3]), (R[18],R[18].actions[2]), (R[19],R[19].actions[2]), (R[20],R[20].actions[1])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨_,lt,q,le,born⟩ := stateBorn current R[3].premises[0] (List.getElem_mem ..) rfl
      exact ⟨q,Std.lt_of_le_of_lt le lt,born⟩
    · obtain ⟨_,lt,q,le,born⟩ := stateBorn current R[4].premises[0] (List.getElem_mem ..) rfl
      exact ⟨q,Std.lt_of_le_of_lt le lt,born⟩
    · obtain ⟨_,lt,q,le,born⟩ := stateBorn current R[5].premises[0] (List.getElem_mem ..) rfl
      exact ⟨q,Std.lt_of_le_of_lt le lt,born⟩
    · obtain ⟨_,lt,q,le,born⟩ := stateBorn current R[6].premises[0] (List.getElem_mem ..) rfl
      exact ⟨q,Std.lt_of_le_of_lt le lt,born⟩
    · obtain ⟨_,lt,q,le,born⟩ := stateBorn current R[8].premises[0] (List.getElem_mem ..) rfl
      exact ⟨q,Std.lt_of_le_of_lt le lt,born⟩
    · obtain ⟨_,lt,q,le,born⟩ := stateBorn current R[10].premises[0] (List.getElem_mem ..) rfl
      exact ⟨q,Std.lt_of_le_of_lt le lt,born⟩
    · obtain ⟨_,lt,q,le,born⟩ := stateBorn current R[12].premises[0] (List.getElem_mem ..) rfl
      exact ⟨q,Std.lt_of_le_of_lt le lt,born⟩
    · obtain ⟨_,lt,q,le,born⟩ := stateBorn current R[14].premises[0] (List.getElem_mem ..) rfl
      exact ⟨q,Std.lt_of_le_of_lt le lt,born⟩
    · obtain ⟨_,lt,q,le,born⟩ := stateBorn current R[15].premises[0] (List.getElem_mem ..) rfl
      exact ⟨q,Std.lt_of_le_of_lt le lt,born⟩
    · obtain ⟨_,lt,q,le,born⟩ := stateBorn current R[16].premises[0] (List.getElem_mem ..) rfl
      exact ⟨q,Std.lt_of_le_of_lt le lt,born⟩
    · obtain ⟨_,lt,q,le,born⟩ := stateBorn current R[17].premises[0] (List.getElem_mem ..) rfl
      exact ⟨q,Std.lt_of_le_of_lt le lt,born⟩
    · obtain ⟨_,lt,q,le,born⟩ := stateBorn current R[18].premises[0] (List.getElem_mem ..) rfl
      exact ⟨q,Std.lt_of_le_of_lt le lt,born⟩
    · obtain ⟨_,lt,q,le,born⟩ := stateBorn current R[19].premises[0] (List.getElem_mem ..) rfl
      exact ⟨q,Std.lt_of_le_of_lt le lt,born⟩
    · obtain ⟨_,lt,q,le,born⟩ := stateBorn current R[20].premises[0] (List.getElem_mem ..) rfl
      exact ⟨q,Std.lt_of_le_of_lt le lt,born⟩
  rw [fields] at carry
  exact carry

end double_ratchet.ThreadOrigin
