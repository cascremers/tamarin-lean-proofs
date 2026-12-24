import External.imessage_pq3.model.RootInterval
import External.imessage_pq3.model.RootAcyclic

namespace iMessagePQ3.Auto_RootKeyConnectionInjectivity
open Tamarin.Semantics SessionIndex SessionEvents
variable {tr : Trace FV PV E}

private theorem keysAt (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {i ys}
    (seen : tr.actionOccursAt (row "PublicKeyRatchet" ys) i) :
    ∃ xs, tr.actionOccursAt (row "KeysUsed" xs) i ∧ atIndex xs 9 = atIndex ys 9 := by
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action valid seen
  have root := congrArg (fun f : GFact FV PV E => atIndex f.args 9) eq
  change ep ∈ [(R[12],R[12].actions[4]),(R[14],R[14].actions[10]),(R[18],R[18].actions[2]),(R[19],R[19].actions[2]),(R[20],R[20].actions[6]),(R[21],R[21].actions[7])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,fire.action R[12].actions[9] (List.getElem_mem ..),root⟩
  · exact ⟨_,fire.action R[14].actions[16] (List.getElem_mem ..),root⟩
  · exact ⟨_,fire.action R[18].actions[7] (List.getElem_mem ..),root⟩
  · exact ⟨_,fire.action R[19].actions[7] (List.getElem_mem ..),root⟩
  · exact ⟨_,fire.action R[20].actions[12] (List.getElem_mem ..),root⟩
  · exact ⟨_,fire.action R[21].actions[13] (List.getElem_mem ..),root⟩

private theorem distinct (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {i j id idx idx' a b ys}
    (lt : i < j)
    (first : tr.actionOccursAt (row "SessionInfo" [id,idx,a,b]) i)
    (public1 : tr.actionOccursAt (row "PublicKeyRatchet" ys) i)
    (last : tr.actionOccursAt (row "SessionInfo" [id,idx',a,b]) j)
    (public2 : tr.actionOccursAt (row "PublicKeyRatchet" ys) j) : False := by
  obtain ⟨xs,old,h⟩ := keysAt valid public1
  obtain ⟨zs,new,h'⟩ := keysAt valid public2
  obtain ⟨s,growth,must⟩ := RootInterval.ordered valid lt first old last new
  cases s with
  | false => exact must rfl _ public2
  | true =>
    rw [h,h'] at growth
    exact RootAcyclic.noReturn growth

theorem proof : iMessagePQ3.Auto_RootKeyConnectionInjectivity := by
  intro tr adm θ _ id _ i1 _ i2 _ me _ them _ theirIdPk _ myPk _ theirPk _ ecdhSS _ myKemPk _ maybeTheirKemPk _ maybeNewKemPk _ kemSS _ encapPk _ rk _ t1 t2 ⟨a,b,c,d⟩
  have h : ¬t1 < t2 := fun lt => distinct adm.1 lt a b c d
  have h' : ¬t2 < t1 := fun lt => distinct adm.1 lt c d a b
  exact Std.le_antisymm (Std.not_lt.mp h') (Std.not_lt.mp h)

#tamarin_check_axioms proof
end iMessagePQ3.Auto_RootKeyConnectionInjectivity
