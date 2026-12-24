import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.Channel

namespace UP_5G_Prose_authentication_protocol.src_1
open Tamarin.Semantics Channel

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem proof : UP_5G_Prose_authentication_protocol.src_1 := by
  intro tr adm θ _ msg_transactionid _ msg_suci _ msg_RSC _ msg_Nonce1 _ msg_PLMNID _ time_i event
  obtain ⟨ep, he, σ, fire, same⟩ := Theory.firing_of_action adm.1 event
  change ep ∈ [(UP_5G_Prose_authentication_protocol.deep.rules[20], UP_5G_Prose_authentication_protocol.deep.rules[20].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have args := congrArg Fact.args same
  change [cls (σ ⟨"transactionid", .msg⟩), cls (.app "pair" [(.app "aenc" [(.app "pair" [(σ ⟨"supi", .fresh⟩), (σ ⟨"R", .fresh⟩)]), (σ ⟨"pk_HN", .msg⟩)]), (σ ⟨"idHN", .msg⟩)]), cls (σ ⟨"RSC", .msg⟩), cls (σ ⟨"Nonce1", .msg⟩), cls (σ ⟨"PLMNID", .fresh⟩)] = [cls msg_transactionid, cls msg_suci, cls msg_RSC, cls msg_Nonce1, cls msg_PLMNID] at args
  simp only [List.cons.injEq, and_true] at args
  obtain ⟨a0, a1, a2, a3, a4⟩ := args
  have received := origin fire UP_5G_Prose_authentication_protocol.deep.rules[20].premises[3] (List.getElem_mem ..) rfl "relaykeyrequest" (.app "pair" [msg_transactionid, (.app "pair" [msg_suci, (.app "pair" [msg_RSC, (.app "pair" [msg_Nonce1, msg_PLMNID])])])])
    (congrArg some (pairClassCong rfl (pairClassCong a0 (pairClassCong a1 (pairClassCong a2 (pairClassCong a3 a4))))))
  rcases received with ⟨ep, mem, τ, prior, lt, sender, payload⟩ | injected
  · change ep ∈ [(UP_5G_Prose_authentication_protocol.deep.rules[19], UP_5G_Prose_authentication_protocol.deep.rules[19].conclusions[1])] at mem
    obtain rfl := List.mem_singleton.mp mem
    have parts := Option.some.inj payload
    have s0 : cls ((UP_5G_Prose_authentication_protocol.deep.rules[19].actions[0].args[0]).inst τ) = cls msg_transactionid := (pairParts (pairParts parts).2).1
    have s1 : cls ((UP_5G_Prose_authentication_protocol.deep.rules[19].actions[0].args[1]).inst τ) = cls msg_suci := (pairParts (pairParts (pairParts parts).2).2).1
    have s2 : cls ((UP_5G_Prose_authentication_protocol.deep.rules[19].actions[0].args[2]).inst τ) = cls msg_RSC := (pairParts (pairParts (pairParts (pairParts parts).2).2).2).1
    have s3 : cls ((UP_5G_Prose_authentication_protocol.deep.rules[19].actions[0].args[3]).inst τ) = cls msg_Nonce1 := (pairParts (pairParts (pairParts (pairParts (pairParts parts).2).2).2).2).1
    have s4 : cls ((UP_5G_Prose_authentication_protocol.deep.rules[19].actions[0].args[4]).inst τ) = cls msg_PLMNID := (pairParts (pairParts (pairParts (pairParts (pairParts parts).2).2).2).2).2
    have observed := sender.action UP_5G_Prose_authentication_protocol.deep.rules[19].actions[0] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Out_relay", false, [cls ((UP_5G_Prose_authentication_protocol.deep.rules[19].actions[0].args[0]).inst τ), cls ((UP_5G_Prose_authentication_protocol.deep.rules[19].actions[0].args[1]).inst τ), cls ((UP_5G_Prose_authentication_protocol.deep.rules[19].actions[0].args[2]).inst τ), cls ((UP_5G_Prose_authentication_protocol.deep.rules[19].actions[0].args[3]).inst τ), cls ((UP_5G_Prose_authentication_protocol.deep.rules[19].actions[0].args[4]).inst τ)]⟩ prior at observed
    rw [s0, s1, s2, s3, s4] at observed
    exact Or.inl ⟨prior, observed, lt⟩
  · exact Or.inr injected

#tamarin_check_axioms proof
end UP_5G_Prose_authentication_protocol.src_1
