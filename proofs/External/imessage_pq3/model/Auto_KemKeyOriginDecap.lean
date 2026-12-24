import External.imessage_pq3.model.OwnKey

namespace iMessagePQ3.Auto_KemKeyOriginDecap
open Tamarin.Semantics SessionIndex SessionEvents OwnKey

theorem proof : iMessagePQ3.Auto_KemKeyOriginDecap := by
  intro tr adm θ _ msg_id _ msg_i _ msg_me _ msg_them _ msg_theirIdPk _ msg_myPk _ msg_theirPk _ msg_ecdhSS _ msg_myKemPk _ msg_maybeTheirKemPk _ msg_maybeNewKemPk _ msg_kemSS _ msg_encapPk _ msg_rk _ msg_ck _ msg_mk _ time_t ⟨session,used,decap⟩
  have recorded := fromUse adm.1 session used
  change Recorded tr time_t (cls msg_id) (cls msg_me) (cls msg_them) (cls msg_myKemPk) at recorded
  have link : cls msg_myKemPk = cls msg_encapPk := by
    obtain ⟨ep,he,σ,fire,fields⟩ := T.firing_of_action adm.1 decap
    change ep ∈ [(R[14],R[14].actions[15]),(R[21],R[21].actions[15])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · have eq := fire.identify_action "KeysUsed" rfl R[14].actions[16] (by rfl) used
      have pk := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) fields)
      have own := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) eq)
      exact own.symm.trans pk
    · have eq := fire.identify_action "KeysUsed" rfl R[21].actions[13] (by rfl) used
      have pk := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) fields)
      have own := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) eq)
      exact own.symm.trans pk
  rw [link] at recorded
  rcases recorded with gen | pre
  · rw [justClass] at gen
    left
    apply gen.strict
    intro same
    exact Theory.exclusive_actions adm.1 "DecapKemSS" "KemKeyGen" rfl rfl (by decide +kernel) decap same
  · exact Or.inr pre

#tamarin_check_axioms proof
end iMessagePQ3.Auto_KemKeyOriginDecap
