import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.Roles

namespace UP_5G_Prose_authentication_protocol.src_4
open Tamarin.Semantics Channel

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem proof : UP_5G_Prose_authentication_protocol.src_4 := by
  intro tr adm θ _ msg_idHN _ msg_suci _ msg_RSC _ msg_Nonce1 _ msg_RAND _ msg_AUTS _ time_i event
  obtain ⟨ep, he, σ, fire, same⟩ := Theory.firing_of_action adm.1 event
  change ep ∈ [(UP_5G_Prose_authentication_protocol.deep.rules[31], UP_5G_Prose_authentication_protocol.deep.rules[31].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args := congrArg Fact.args same
  change [cls (σ ⟨"idHN", .msg⟩), cls (σ ⟨"suci", .msg⟩), cls (σ ⟨"RSC", .msg⟩), cls (σ ⟨"Nonce1", .msg⟩), cls (σ ⟨"RAND", .msg⟩), cls (σ ⟨"AUTS", .msg⟩)] = [cls msg_idHN, cls msg_suci, cls msg_RSC, cls msg_Nonce1, cls msg_RAND, cls msg_AUTS] at args
  simp only [List.cons.injEq, and_true] at args
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := args
  have received := originFields fire UP_5G_Prose_authentication_protocol.deep.rules[31].premises[1] (List.getElem_mem ..) rfl "resync" (.app "pair" [msg_idHN, (.app "pair" [msg_suci, (.app "pair" [msg_RSC, (.app "pair" [msg_Nonce1, (.app "pair" [msg_RAND, msg_AUTS])])])])])
    (congrArg some (pairClassCong rfl (pairClassCong a0 (pairClassCong a1 (pairClassCong a2 (pairClassCong a3 (pairClassCong a4 a5)))))))
  rcases received with ⟨ep, mem, τ, prior, lt, sender, fields, payload⟩ | injected
  · change ep ∈ [(UP_5G_Prose_authentication_protocol.deep.rules[30], UP_5G_Prose_authentication_protocol.deep.rules[30].conclusions[0]), (UP_5G_Prose_authentication_protocol.deep.rules[31], UP_5G_Prose_authentication_protocol.deep.rules[31].conclusions[0])] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · have parts := Option.some.inj payload
      have s0 : cls ((UP_5G_Prose_authentication_protocol.deep.rules[30].actions[0].args[0]).inst τ) = cls msg_idHN := (pairParts (pairParts parts).2).1
      have s1 : cls ((UP_5G_Prose_authentication_protocol.deep.rules[30].actions[0].args[1]).inst τ) = cls msg_suci := (pairParts (pairParts (pairParts parts).2).2).1
      have s2 : cls ((UP_5G_Prose_authentication_protocol.deep.rules[30].actions[0].args[2]).inst τ) = cls msg_RSC := (pairParts (pairParts (pairParts (pairParts parts).2).2).2).1
      have s3 : cls ((UP_5G_Prose_authentication_protocol.deep.rules[30].actions[0].args[3]).inst τ) = cls msg_Nonce1 := (pairParts (pairParts (pairParts (pairParts (pairParts parts).2).2).2).2).1
      have s4 : cls ((UP_5G_Prose_authentication_protocol.deep.rules[30].actions[0].args[4]).inst τ) = cls msg_RAND := (pairParts (pairParts (pairParts (pairParts (pairParts (pairParts parts).2).2).2).2).2).1
      have s5 : cls ((UP_5G_Prose_authentication_protocol.deep.rules[30].actions[0].args[5]).inst τ) = cls msg_AUTS := (pairParts (pairParts (pairParts (pairParts (pairParts (pairParts parts).2).2).2).2).2).2
      have observed := sender.action UP_5G_Prose_authentication_protocol.deep.rules[30].actions[0] (List.getElem_mem ..)
      change tr.actionOccursAt ⟨"Out_relay5", false, [cls ((UP_5G_Prose_authentication_protocol.deep.rules[30].actions[0].args[0]).inst τ), cls ((UP_5G_Prose_authentication_protocol.deep.rules[30].actions[0].args[1]).inst τ), cls ((UP_5G_Prose_authentication_protocol.deep.rules[30].actions[0].args[2]).inst τ), cls ((UP_5G_Prose_authentication_protocol.deep.rules[30].actions[0].args[3]).inst τ), cls ((UP_5G_Prose_authentication_protocol.deep.rules[30].actions[0].args[4]).inst τ), cls ((UP_5G_Prose_authentication_protocol.deep.rules[30].actions[0].args[5]).inst τ)]⟩ prior at observed
      rw [s0, s1, s2, s3, s4, s5] at observed
      exact Or.inl ⟨prior, observed, lt⟩
    · exact False.elim (Roles.distinct adm.1 fire sender
        (Option.some.inj (congrArg (fun xs => xs[1]?) fields)))
  · exact Or.inr injected

#tamarin_check_axioms proof
end UP_5G_Prose_authentication_protocol.src_4
