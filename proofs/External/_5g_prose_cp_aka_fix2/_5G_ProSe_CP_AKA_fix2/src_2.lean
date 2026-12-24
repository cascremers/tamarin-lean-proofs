import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.Channel

namespace CP_5G_Prose_authentication_protocol.src_2
open Tamarin.Semantics Channel

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem proof : CP_5G_Prose_authentication_protocol.src_2 := by
  intro tr adm θ _ msg_RAND _ msg_AUTN _ msg_SNID _ msg_AT_MAC _ time_i event
  obtain ⟨ep, he, σ, fire, same⟩ := Theory.firing_of_action adm.1 event
  change ep ∈ [(CP_5G_Prose_authentication_protocol.deep.rules[22], CP_5G_Prose_authentication_protocol.deep.rules[22].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args := congrArg Fact.args same
  change [cls (.app "pair" [(σ ⟨"RAND", .msg⟩), (.app "pair" [(σ ⟨"AUTN", .msg⟩), (.app "pair" [(σ ⟨"SNID", .msg⟩), (σ ⟨"AT_MAC", .msg⟩)])])])] = [cls (.app "pair" [msg_RAND, (.app "pair" [msg_AUTN, (.app "pair" [msg_SNID, msg_AT_MAC])])])] at args
  simp only [List.cons.injEq, and_true] at args
  have a0 := args
  have received := origin fire CP_5G_Prose_authentication_protocol.deep.rules[22].premises[1] (List.getElem_mem ..) rfl "ProseAuthenticateResponse" (.app "pair" [msg_RAND, (.app "pair" [msg_AUTN, (.app "pair" [msg_SNID, msg_AT_MAC])])])
    (congrArg some (pairClassCong rfl a0))
  rcases received with ⟨ep, mem, τ, prior, lt, sender, payload⟩ | injected
  · change ep ∈ [(CP_5G_Prose_authentication_protocol.deep.rules[21], CP_5G_Prose_authentication_protocol.deep.rules[21].conclusions[2])] at mem
    obtain rfl := List.mem_singleton.mp mem
    have parts := Option.some.inj payload
    have s0 : cls ((CP_5G_Prose_authentication_protocol.deep.rules[21].actions[1].args[0]).inst τ) = cls (.app "pair" [msg_RAND, (.app "pair" [msg_AUTN, (.app "pair" [msg_SNID, msg_AT_MAC])])]) := (pairParts parts).2
    have observed := sender.action CP_5G_Prose_authentication_protocol.deep.rules[21].actions[1] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Out_HN", false, [cls ((CP_5G_Prose_authentication_protocol.deep.rules[21].actions[1].args[0]).inst τ)]⟩ prior at observed
    rw [s0] at observed
    exact Or.inl ⟨prior, observed, lt⟩
  · exact Or.inr injected

#tamarin_check_axioms proof
end CP_5G_Prose_authentication_protocol.src_2
