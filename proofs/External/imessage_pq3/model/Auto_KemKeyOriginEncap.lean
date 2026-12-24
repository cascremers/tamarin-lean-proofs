import External.imessage_pq3.model.KeyOrigin

namespace iMessagePQ3.Auto_KemKeyOriginEncap
open Tamarin.Semantics SessionIndex SessionEvents KeyOrigin

theorem proof : iMessagePQ3.Auto_KemKeyOriginEncap := by
  intro tr adm θ _ msg_id _ msg_i _ msg_me _ msg_them _ msg_theirIdPk _ msg_myPk _ msg_theirPk _ msg_ecdhSS _ msg_myKemPk _ msg_maybeTheirKemPk _ msg_maybeNewKemPk _ msg_kemSS _ msg_encapPk _ msg_rk _ msg_ck _ msg_mk _ time_t ⟨session,used,created,noNew⟩
  have earlier := theirAt adm.1 session used
  change OptionalSource tr time_t (cls msg_id) (cls msg_me) (cls msg_them) (cls msg_maybeTheirKemPk) at earlier
  have link : cls msg_maybeTheirKemPk = justKey msg_encapPk := by
    obtain ⟨ep,he,σ,fire,fields⟩ := T.firing_of_action adm.1 created
    change ep ∈ [(R[12],R[12].actions[11]),(R[18],R[18].actions[10])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · have eq := fire.identify_action "KeysUsed" rfl R[12].actions[9] (by rfl) used
      have pk := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) fields)
      have stored := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[5]?) eq)
      change cls (σ ⟨"theirKemPk",.msg⟩) = cls msg_encapPk at pk
      change justKey (σ ⟨"theirKemPk",.msg⟩) = cls msg_maybeTheirKemPk at stored
      exact stored.symm.trans (Msg.cls_eq_iff.mpr (EqE.cong "Just" [] [] (Msg.cls_eq_iff.mp pk)))
    · have eq := fire.identify_action "KeysUsed" rfl R[18].actions[7] (by rfl) used
      have pk := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) fields)
      have stored := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[5]?) eq)
      change cls (σ ⟨"theirKemPk",.msg⟩) = cls msg_encapPk at pk
      change justKey (σ ⟨"theirKemPk",.msg⟩) = cls msg_maybeTheirKemPk at stored
      exact stored.symm.trans (Msg.cls_eq_iff.mpr (EqE.cong "Just" [] [] (Msg.cls_eq_iff.mp pk)))
  rw [link] at earlier
  rcases earlier with recorded | noKey
  · exact recorded.strict noNew
  · exact (none_ne_just _ noKey.symm).elim

#tamarin_check_axioms proof
end iMessagePQ3.Auto_KemKeyOriginEncap
