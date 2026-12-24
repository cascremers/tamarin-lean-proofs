import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.Channel

namespace CP_5G_Prose_authentication_protocol.src_4
open Tamarin.Semantics Channel

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem proof : CP_5G_Prose_authentication_protocol.src_4 := by
  intro tr adm θ _ msg_CP_PRUKID _ msg_K_NRprose _ msg_Nonce2 _ time_i event
  obtain ⟨ep, he, σ, fire, same⟩ := Theory.firing_of_action adm.1 event
  change ep ∈ [(CP_5G_Prose_authentication_protocol.deep.rules[31], CP_5G_Prose_authentication_protocol.deep.rules[31].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args := congrArg Fact.args same
  change [cls (.app "pair" [(σ ⟨"CP_PRUKID", .msg⟩), (.app "pair" [(σ ⟨"K_NRprose", .msg⟩), (σ ⟨"Nonce2", .fresh⟩)])])] = [cls (.app "pair" [msg_CP_PRUKID, (.app "pair" [msg_K_NRprose, msg_Nonce2])])] at args
  simp only [List.cons.injEq, and_true] at args
  have a0 := args
  have received := origin fire CP_5G_Prose_authentication_protocol.deep.rules[31].premises[1] (List.getElem_mem ..) rfl "ProseAuthenticateResponse2" (.app "pair" [msg_CP_PRUKID, (.app "pair" [msg_K_NRprose, msg_Nonce2])])
    (congrArg some (pairClassCong rfl a0))
  rcases received with ⟨ep, mem, τ, prior, lt, sender, payload⟩ | injected
  · change ep ∈ [(CP_5G_Prose_authentication_protocol.deep.rules[30], CP_5G_Prose_authentication_protocol.deep.rules[30].conclusions[1])] at mem
    obtain rfl := List.mem_singleton.mp mem
    have parts := Option.some.inj payload
    have s0 : cls ((CP_5G_Prose_authentication_protocol.deep.rules[30].actions[0].args[0]).inst τ) = cls (.app "pair" [msg_CP_PRUKID, (.app "pair" [msg_K_NRprose, msg_Nonce2])]) := (pairParts parts).2
    have observed := sender.action CP_5G_Prose_authentication_protocol.deep.rules[30].actions[0] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Out_HN2", false, [cls ((CP_5G_Prose_authentication_protocol.deep.rules[30].actions[0].args[0]).inst τ)]⟩ prior at observed
    rw [s0] at observed
    exact Or.inl ⟨prior, observed, lt⟩
  · exact Or.inr injected

#tamarin_check_axioms proof
end CP_5G_Prose_authentication_protocol.src_4
