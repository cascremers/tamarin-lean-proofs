import External.imessage_pq3.model.RatchetKeys

namespace iMessagePQ3.Auto_ChainKeySources
open Tamarin.Semantics SessionIndex RatchetKeys

theorem proof : iMessagePQ3.Auto_ChainKeySources := by
  intro tr adm θ _ msg_p _ msg_t _ time_x seen
  let R := sourceTheory.rules
  obtain ⟨ep,he,σ,current,same⟩ := sourceTheory.firing_of_action adm.1 seen
  change ep ∈ [(R[9],R[9].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨orig,ho,τ,u,_,before,stored⟩ := current.origin R[9].premises[0] (List.getElem_mem ..)
  have key : ∃ r d, Linked r d (cls msg_t) := by
    change orig ∈ [(R[12],R[12].conclusions[5]), (R[13],R[13].conclusions[2]), (R[14],R[14].conclusions[2]), (R[15],R[15].conclusions[1]), (R[18],R[18].conclusions[5]), (R[19],R[19].conclusions[5]), (R[20],R[20].conclusions[2]), (R[21],R[21].conclusions[2])] at ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := keysLink adm.1 (before.action R[12].actions[9] (List.getElem_mem ..))
      have link : ((R[12].actions[9].inst E τ).args[10]?) = some (cls msg_t) :=
        (congrArg (fun f : GFact FV PV E => f.args[3]?) stored).trans (congrArg (fun f : GFact FV PV E => f.args[1]?) same)
      change Linked _ _ (((R[12].actions[9].inst E τ).args[10]?).getD _) at h
      rw [link] at h
      exact ⟨_,_,h⟩
    · have h := keysLink adm.1 (before.action R[13].actions[5] (List.getElem_mem ..))
      have link : ((R[13].actions[5].inst E τ).args[10]?) = some (cls msg_t) :=
        (congrArg (fun f : GFact FV PV E => f.args[3]?) stored).trans (congrArg (fun f : GFact FV PV E => f.args[1]?) same)
      change Linked _ _ (((R[13].actions[5].inst E τ).args[10]?).getD _) at h
      rw [link] at h
      exact ⟨_,_,h⟩
    · have h := keysLink adm.1 (before.action R[14].actions[16] (List.getElem_mem ..))
      have link : ((R[14].actions[16].inst E τ).args[10]?) = some (cls msg_t) :=
        (congrArg (fun f : GFact FV PV E => f.args[3]?) stored).trans (congrArg (fun f : GFact FV PV E => f.args[1]?) same)
      change Linked _ _ (((R[14].actions[16].inst E τ).args[10]?).getD _) at h
      rw [link] at h
      exact ⟨_,_,h⟩
    · have h := keysLink adm.1 (before.action R[15].actions[9] (List.getElem_mem ..))
      have link : ((R[15].actions[9].inst E τ).args[10]?) = some (cls msg_t) :=
        (congrArg (fun f : GFact FV PV E => f.args[3]?) stored).trans (congrArg (fun f : GFact FV PV E => f.args[1]?) same)
      change Linked _ _ (((R[15].actions[9].inst E τ).args[10]?).getD _) at h
      rw [link] at h
      exact ⟨_,_,h⟩
    · have h := keysLink adm.1 (before.action R[18].actions[7] (List.getElem_mem ..))
      have link : ((R[18].actions[7].inst E τ).args[10]?) = some (cls msg_t) :=
        (congrArg (fun f : GFact FV PV E => f.args[3]?) stored).trans (congrArg (fun f : GFact FV PV E => f.args[1]?) same)
      change Linked _ _ (((R[18].actions[7].inst E τ).args[10]?).getD _) at h
      rw [link] at h
      exact ⟨_,_,h⟩
    · have h := keysLink adm.1 (before.action R[19].actions[7] (List.getElem_mem ..))
      have link : ((R[19].actions[7].inst E τ).args[10]?) = some (cls msg_t) :=
        (congrArg (fun f : GFact FV PV E => f.args[3]?) stored).trans (congrArg (fun f : GFact FV PV E => f.args[1]?) same)
      change Linked _ _ (((R[19].actions[7].inst E τ).args[10]?).getD _) at h
      rw [link] at h
      exact ⟨_,_,h⟩
    · have h := keysLink adm.1 (before.action R[20].actions[12] (List.getElem_mem ..))
      have link : ((R[20].actions[12].inst E τ).args[10]?) = some (cls msg_t) :=
        (congrArg (fun f : GFact FV PV E => f.args[3]?) stored).trans (congrArg (fun f : GFact FV PV E => f.args[1]?) same)
      change Linked _ _ (((R[20].actions[12].inst E τ).args[10]?).getD _) at h
      rw [link] at h
      exact ⟨_,_,h⟩
    · have h := keysLink adm.1 (before.action R[21].actions[13] (List.getElem_mem ..))
      have link : ((R[21].actions[13].inst E τ).args[10]?) = some (cls msg_t) :=
        (congrArg (fun f : GFact FV PV E => f.args[3]?) stored).trans (congrArg (fun f : GFact FV PV E => f.args[1]?) same)
      change Linked _ _ (((R[21].actions[13].inst E τ).args[10]?).getD _) at h
      rw [link] at h
      exact ⟨_,_,h⟩
  obtain ⟨r,d,h⟩ := key
  generalize eq : cls msg_t = ck at h
  cases h with
  | initial m =>
    exact Or.inr ⟨(derive m.dh m.previous).term,(derive m.dh m.previous).built,
      m.kem.term,m.kem.built,m.context.term,m.context.built,Msg.cls_eq_iff.mp eq⟩
  | advance ck _ =>
    exact Or.inl ⟨ck.term,ck.built,chainTag.term,chainTag.built,Msg.cls_eq_iff.mp eq,EqE.refl _⟩

#tamarin_check_axioms proof
end iMessagePQ3.Auto_ChainKeySources
