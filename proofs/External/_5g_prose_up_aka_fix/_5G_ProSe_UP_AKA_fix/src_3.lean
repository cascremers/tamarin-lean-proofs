import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.Channel

namespace UP_5G_Prose_authentication_protocol.src_3
open Tamarin.Semantics Channel

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem proof : UP_5G_Prose_authentication_protocol.src_3 := by
  intro tr adm θ _ msg_K_NRp _ msg_Nonce2 _ msg_UP_PRUKID _ msg_RAND _ msg_AUTN _ msg_P_TID _ msg_GPI_MAC _ time_i event
  obtain ⟨ep, he, σ, fire, same⟩ := Theory.firing_of_action adm.1 event
  change ep ∈ [(UP_5G_Prose_authentication_protocol.deep.rules[23], UP_5G_Prose_authentication_protocol.deep.rules[23].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args := congrArg Fact.args same
  change [cls (σ ⟨"K_NRp", .msg⟩), cls (σ ⟨"Nonce2", .fresh⟩), cls (σ ⟨"UP_PRUKID", .msg⟩), cls (.app "pair" [(σ ⟨"RAND", .msg⟩), (.app "pair" [(σ ⟨"AUTN", .msg⟩), (.app "pair" [(σ ⟨"P_TID", .msg⟩), (σ ⟨"GPI_MAC", .msg⟩)])])])] = [cls msg_K_NRp, cls msg_Nonce2, cls msg_UP_PRUKID, cls (.app "pair" [msg_RAND, (.app "pair" [msg_AUTN, (.app "pair" [msg_P_TID, msg_GPI_MAC])])])] at args
  simp only [List.cons.injEq, and_true] at args
  obtain ⟨a0, a1, a2, a3⟩ := args
  have received := origin fire UP_5G_Prose_authentication_protocol.deep.rules[23].premises[2] (List.getElem_mem ..) rfl "relay_auth_request" (.app "pair" [msg_K_NRp, (.app "pair" [msg_Nonce2, (.app "pair" [msg_UP_PRUKID, (.app "pair" [msg_RAND, (.app "pair" [msg_AUTN, (.app "pair" [msg_P_TID, msg_GPI_MAC])])])])])])
    (congrArg some (pairClassCong rfl (pairClassCong a0 (pairClassCong a1 (pairClassCong a2 a3)))))
  rcases received with ⟨ep, mem, τ, prior, lt, sender, payload⟩ | injected
  · change ep ∈ [(UP_5G_Prose_authentication_protocol.deep.rules[22], UP_5G_Prose_authentication_protocol.deep.rules[22].conclusions[1])] at mem
    obtain rfl := List.mem_singleton.mp mem
    have parts := Option.some.inj payload
    have s0 : cls ((UP_5G_Prose_authentication_protocol.deep.rules[22].actions[1].args[0]).inst τ) = cls msg_K_NRp := (pairParts (pairParts parts).2).1
    have s1 : cls ((UP_5G_Prose_authentication_protocol.deep.rules[22].actions[1].args[1]).inst τ) = cls msg_Nonce2 := (pairParts (pairParts (pairParts parts).2).2).1
    have s2 : cls ((UP_5G_Prose_authentication_protocol.deep.rules[22].actions[1].args[2]).inst τ) = cls msg_UP_PRUKID := (pairParts (pairParts (pairParts (pairParts parts).2).2).2).1
    have s3 : cls ((UP_5G_Prose_authentication_protocol.deep.rules[22].actions[1].args[3]).inst τ) = cls (.app "pair" [msg_RAND, (.app "pair" [msg_AUTN, (.app "pair" [msg_P_TID, msg_GPI_MAC])])]) := (pairParts (pairParts (pairParts (pairParts parts).2).2).2).2
    have observed := sender.action UP_5G_Prose_authentication_protocol.deep.rules[22].actions[1] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Out_PKMF2", false, [cls ((UP_5G_Prose_authentication_protocol.deep.rules[22].actions[1].args[0]).inst τ), cls ((UP_5G_Prose_authentication_protocol.deep.rules[22].actions[1].args[1]).inst τ), cls ((UP_5G_Prose_authentication_protocol.deep.rules[22].actions[1].args[2]).inst τ), cls ((UP_5G_Prose_authentication_protocol.deep.rules[22].actions[1].args[3]).inst τ)]⟩ prior at observed
    rw [s0, s1, s2, s3] at observed
    exact Or.inl ⟨prior, observed, lt⟩
  · exact Or.inr injected

#tamarin_check_axioms proof
end UP_5G_Prose_authentication_protocol.src_3
