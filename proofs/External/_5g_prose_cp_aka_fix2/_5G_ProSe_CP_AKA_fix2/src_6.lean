import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.Roles

namespace CP_5G_Prose_authentication_protocol.src_6
open Tamarin.Semantics Channel

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem proof : CP_5G_Prose_authentication_protocol.src_6 := by
  intro tr adm θ _ msg_AUTS _ time_i event
  obtain ⟨ep, he, σ, fire, same⟩ := Theory.firing_of_action adm.1 event
  change ep ∈ [(CP_5G_Prose_authentication_protocol.deep.rules[29], CP_5G_Prose_authentication_protocol.deep.rules[29].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args := congrArg Fact.args same
  change [cls (σ ⟨"AUTS", .msg⟩)] = [cls msg_AUTS] at args
  simp only [List.cons.injEq, and_true] at args
  have a0 := args
  have received := originFields fire CP_5G_Prose_authentication_protocol.deep.rules[29].premises[1] (List.getElem_mem ..) rfl "resync" msg_AUTS
    (congrArg some (pairClassCong rfl a0))
  rcases received with ⟨ep, mem, τ, prior, lt, sender, fields, payload⟩ | injected
  · change ep ∈ [(CP_5G_Prose_authentication_protocol.deep.rules[27], CP_5G_Prose_authentication_protocol.deep.rules[27].conclusions[0]), (CP_5G_Prose_authentication_protocol.deep.rules[29], CP_5G_Prose_authentication_protocol.deep.rules[29].conclusions[0])] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · have parts := Option.some.inj payload
      have s0 : cls ((CP_5G_Prose_authentication_protocol.deep.rules[27].actions[0].args[0]).inst τ) = cls msg_AUTS := (pairParts parts).2
      have observed := sender.action CP_5G_Prose_authentication_protocol.deep.rules[27].actions[0] (List.getElem_mem ..)
      change tr.actionOccursAt ⟨"Out_relay5", false, [cls ((CP_5G_Prose_authentication_protocol.deep.rules[27].actions[0].args[0]).inst τ)]⟩ prior at observed
      rw [s0] at observed
      exact Or.inl ⟨prior, observed, lt⟩
    · exact False.elim (Roles.distinct adm.1 fire sender
        (Option.some.inj (congrArg (fun xs => xs[1]?) fields)))
  · exact Or.inr injected

#tamarin_check_axioms proof
end CP_5G_Prose_authentication_protocol.src_6
