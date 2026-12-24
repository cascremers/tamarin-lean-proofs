import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.Channel

namespace CP_5G_Prose_authentication_protocol.src_5
open Tamarin.Semantics Channel

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem proof : CP_5G_Prose_authentication_protocol.src_5 := by
  intro tr adm θ _ msg_XRES _ msg_AT_MAC_UE _ time_i event
  obtain ⟨ep, he, σ, fire, same⟩ := Theory.firing_of_action adm.1 event
  change ep ∈ [(CP_5G_Prose_authentication_protocol.deep.rules[28], CP_5G_Prose_authentication_protocol.deep.rules[28].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args := congrArg Fact.args same
  change [cls (σ ⟨"XRES", .msg⟩), cls (σ ⟨"AT_MAC_UE", .msg⟩)] = [cls msg_XRES, cls msg_AT_MAC_UE] at args
  simp only [List.cons.injEq, and_true] at args
  obtain ⟨a0, a1⟩ := args
  have received := origin fire CP_5G_Prose_authentication_protocol.deep.rules[28].premises[1] (List.getElem_mem ..) rfl "relayauthresponse" (.app "pair" [msg_XRES, msg_AT_MAC_UE])
    (congrArg some (pairClassCong rfl (pairClassCong a0 a1)))
  rcases received with ⟨ep, mem, τ, prior, lt, sender, payload⟩ | injected
  · change ep ∈ [(CP_5G_Prose_authentication_protocol.deep.rules[26], CP_5G_Prose_authentication_protocol.deep.rules[26].conclusions[1])] at mem
    obtain rfl := List.mem_singleton.mp mem
    have parts := Option.some.inj payload
    have s0 : cls ((CP_5G_Prose_authentication_protocol.deep.rules[26].actions[0].args[0]).inst τ) = cls msg_XRES := (pairParts (pairParts parts).2).1
    have s1 : cls ((CP_5G_Prose_authentication_protocol.deep.rules[26].actions[0].args[1]).inst τ) = cls msg_AT_MAC_UE := (pairParts (pairParts parts).2).2
    have observed := sender.action CP_5G_Prose_authentication_protocol.deep.rules[26].actions[0] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Out_relay4", false, [cls ((CP_5G_Prose_authentication_protocol.deep.rules[26].actions[0].args[0]).inst τ), cls ((CP_5G_Prose_authentication_protocol.deep.rules[26].actions[0].args[1]).inst τ)]⟩ prior at observed
    rw [s0, s1] at observed
    exact Or.inl ⟨prior, observed, lt⟩
  · exact Or.inr injected

#tamarin_check_axioms proof
end CP_5G_Prose_authentication_protocol.src_5
