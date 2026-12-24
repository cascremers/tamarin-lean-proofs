import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.Channel

namespace CP_5G_Prose_authentication_protocol.src_3
open Tamarin.Semantics Channel

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem proof : CP_5G_Prose_authentication_protocol.src_3 := by
  intro tr adm θ _ msg_transactionid _ msg_RAND _ msg_AUTN _ msg_SNID _ msg_AT_MAC _ time_i event
  obtain ⟨ep, he, σ, fire, same⟩ := Theory.firing_of_action adm.1 event
  change ep ∈ [(CP_5G_Prose_authentication_protocol.deep.rules[23], CP_5G_Prose_authentication_protocol.deep.rules[23].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args := congrArg Fact.args same
  change [cls (σ ⟨"transactionid", .fresh⟩), cls (σ ⟨"RAND", .msg⟩), cls (σ ⟨"AUTN", .msg⟩), cls (σ ⟨"SNID", .msg⟩), cls (σ ⟨"AT_MAC", .msg⟩)] = [cls msg_transactionid, cls msg_RAND, cls msg_AUTN, cls msg_SNID, cls msg_AT_MAC] at args
  simp only [List.cons.injEq, and_true] at args
  obtain ⟨a0, a1, a2, a3, a4⟩ := args
  have received := origin fire CP_5G_Prose_authentication_protocol.deep.rules[23].premises[1] (List.getElem_mem ..) rfl "relay_auth_request" (.app "pair" [msg_transactionid, (.app "pair" [msg_RAND, (.app "pair" [msg_AUTN, (.app "pair" [msg_SNID, msg_AT_MAC])])])])
    (congrArg some (pairClassCong rfl (pairClassCong a0 (pairClassCong a1 (pairClassCong a2 (pairClassCong a3 a4))))))
  rcases received with ⟨ep, mem, τ, prior, lt, sender, payload⟩ | injected
  · change ep ∈ [(CP_5G_Prose_authentication_protocol.deep.rules[22], CP_5G_Prose_authentication_protocol.deep.rules[22].conclusions[1])] at mem
    obtain rfl := List.mem_singleton.mp mem
    have parts := Option.some.inj payload
    have s0 : cls ((CP_5G_Prose_authentication_protocol.deep.rules[22].actions[1].args[0]).inst τ) = cls msg_transactionid := (pairParts (pairParts parts).2).1
    have s1 : cls ((CP_5G_Prose_authentication_protocol.deep.rules[22].actions[1].args[1]).inst τ) = cls msg_RAND := (pairParts (pairParts (pairParts parts).2).2).1
    have s2 : cls ((CP_5G_Prose_authentication_protocol.deep.rules[22].actions[1].args[2]).inst τ) = cls msg_AUTN := (pairParts (pairParts (pairParts (pairParts parts).2).2).2).1
    have s3 : cls ((CP_5G_Prose_authentication_protocol.deep.rules[22].actions[1].args[3]).inst τ) = cls msg_SNID := (pairParts (pairParts (pairParts (pairParts (pairParts parts).2).2).2).2).1
    have s4 : cls ((CP_5G_Prose_authentication_protocol.deep.rules[22].actions[1].args[4]).inst τ) = cls msg_AT_MAC := (pairParts (pairParts (pairParts (pairParts (pairParts parts).2).2).2).2).2
    have observed := sender.action CP_5G_Prose_authentication_protocol.deep.rules[22].actions[1] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Out_AMF2", false, [cls ((CP_5G_Prose_authentication_protocol.deep.rules[22].actions[1].args[0]).inst τ), cls ((CP_5G_Prose_authentication_protocol.deep.rules[22].actions[1].args[1]).inst τ), cls ((CP_5G_Prose_authentication_protocol.deep.rules[22].actions[1].args[2]).inst τ), cls ((CP_5G_Prose_authentication_protocol.deep.rules[22].actions[1].args[3]).inst τ), cls ((CP_5G_Prose_authentication_protocol.deep.rules[22].actions[1].args[4]).inst τ)]⟩ prior at observed
    rw [s0, s1, s2, s3, s4] at observed
    exact Or.inl ⟨prior, observed, lt⟩
  · exact Or.inr injected

#tamarin_check_axioms proof
end CP_5G_Prose_authentication_protocol.src_3
