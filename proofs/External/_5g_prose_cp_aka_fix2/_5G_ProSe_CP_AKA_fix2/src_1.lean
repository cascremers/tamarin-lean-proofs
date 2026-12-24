import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.Channel

namespace CP_5G_Prose_authentication_protocol.src_1
open Tamarin.Semantics Channel

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem proof : CP_5G_Prose_authentication_protocol.src_1 := by
  intro tr adm θ _ msg_transactionid _ msg_suci _ msg_RSC _ msg_Nonce1 _ time_i event
  obtain ⟨ep, he, σ, fire, same⟩ := Theory.firing_of_action adm.1 event
  change ep ∈ [(CP_5G_Prose_authentication_protocol.deep.rules[20], CP_5G_Prose_authentication_protocol.deep.rules[20].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have args := congrArg Fact.args same
  change [cls (σ ⟨"transactionid", .msg⟩), cls (.app "pair" [(.app "aenc" [(.app "pair" [(σ ⟨"supi", .fresh⟩), (σ ⟨"R", .fresh⟩)]), (σ ⟨"pk_HN", .msg⟩)]), (σ ⟨"idHN", .fresh⟩)]), cls (σ ⟨"RSC", .msg⟩), cls (σ ⟨"Nonce1", .msg⟩)] = [cls msg_transactionid, cls msg_suci, cls msg_RSC, cls msg_Nonce1] at args
  simp only [List.cons.injEq, and_true] at args
  obtain ⟨a0, a1, a2, a3⟩ := args
  have received := origin fire CP_5G_Prose_authentication_protocol.deep.rules[20].premises[3] (List.getElem_mem ..) rfl "relaykeyrequest" (.app "pair" [msg_transactionid, (.app "pair" [msg_suci, (.app "pair" [msg_RSC, msg_Nonce1])])])
    (congrArg some (pairClassCong rfl (pairClassCong a0 (pairClassCong a1 (pairClassCong a2 a3)))))
  rcases received with ⟨ep, mem, τ, prior, lt, sender, payload⟩ | injected
  · change ep ∈ [(CP_5G_Prose_authentication_protocol.deep.rules[19], CP_5G_Prose_authentication_protocol.deep.rules[19].conclusions[1])] at mem
    obtain rfl := List.mem_singleton.mp mem
    have parts := Option.some.inj payload
    have s0 : cls ((CP_5G_Prose_authentication_protocol.deep.rules[19].actions[0].args[0]).inst τ) = cls msg_transactionid := (pairParts (pairParts parts).2).1
    have s1 : cls ((CP_5G_Prose_authentication_protocol.deep.rules[19].actions[0].args[1]).inst τ) = cls msg_suci := (pairParts (pairParts (pairParts parts).2).2).1
    have s2 : cls ((CP_5G_Prose_authentication_protocol.deep.rules[19].actions[0].args[2]).inst τ) = cls msg_RSC := (pairParts (pairParts (pairParts (pairParts parts).2).2).2).1
    have s3 : cls ((CP_5G_Prose_authentication_protocol.deep.rules[19].actions[0].args[3]).inst τ) = cls msg_Nonce1 := (pairParts (pairParts (pairParts (pairParts parts).2).2).2).2
    have observed := sender.action CP_5G_Prose_authentication_protocol.deep.rules[19].actions[0] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Out_relay", false, [cls ((CP_5G_Prose_authentication_protocol.deep.rules[19].actions[0].args[0]).inst τ), cls ((CP_5G_Prose_authentication_protocol.deep.rules[19].actions[0].args[1]).inst τ), cls ((CP_5G_Prose_authentication_protocol.deep.rules[19].actions[0].args[2]).inst τ), cls ((CP_5G_Prose_authentication_protocol.deep.rules[19].actions[0].args[3]).inst τ)]⟩ prior at observed
    rw [s0, s1, s2, s3] at observed
    exact Or.inl ⟨prior, observed, lt⟩
  · exact Or.inr injected

#tamarin_check_axioms proof
end CP_5G_Prose_authentication_protocol.src_1
