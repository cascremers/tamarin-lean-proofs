import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.Path
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace UP_5G_Prose_authentication_protocol.weakagreement_relay_PKMF_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
open Tamarin.Semantics TupleTags UP_5G_Prose_authentication_protocol.Path

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : UP_5G_Prose_authentication_protocol.weakagreement_relay_PKMF_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev := by
  intro tr adm θ _ msg_a _ msg_b _ msg_t _ time_i seen
  by_cases broken : Revealed tr
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (broken))))))
  apply Or.inl
  obtain ⟨ep, he, σ1, fire1, args1⟩ := Theory.taggedEmission adm.1 signature seen
    [⟨2, [.left], "relay"⟩, ⟨2, [.right, .left], "PKMF"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · change some (field [.left] (cls (pair (lit "relay") (pair (lit "PKMF") msg_t)))) = some (cls (lit "relay"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .left] (cls (pair (lit "relay") (pair (lit "PKMF") msg_t)))) = some (cls (lit "PKMF"))
        simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[23], sourceTheory.rules[23].actions[1]), (sourceTheory.rules[23], sourceTheory.rules[23].actions[2]), (sourceTheory.rules[23], sourceTheory.rules[23].actions[3])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · obtain ⟨ep, member, σ2, t2, lt2, fire2, args2⟩ := transmission broken fire1 sourceTheory.rules[23].premises[2] (List.getElem_mem ..) rfl
      "relay_auth_request" (pair (σ1 ⟨"K_NRp", .msg⟩) (pair (σ1 ⟨"Nonce2", .fresh⟩) (pair (σ1 ⟨"UP_PRUKID", .msg⟩) (pair (σ1 ⟨"RAND", .msg⟩) (pair (σ1 ⟨"AUTN", .msg⟩) (pair (σ1 ⟨"P_TID", .msg⟩) (σ1 ⟨"GPI_MAC", .msg⟩))))))) rfl
    change ep ∈ [(sourceTheory.rules[22], sourceTheory.rules[22].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    have eq0 : cls (σ1 ⟨"supi_relay", .fresh⟩) = cls msg_a := (List.cons.inj args1).1
    have eq1 : cls (σ1 ⟨"idPKMF", .fresh⟩) = cls msg_b := (List.cons.inj (List.cons.inj args1).2).1
    have eq6 : cls (σ2 ⟨"idPKMF", .fresh⟩) = cls (σ1 ⟨"idPKMF", .fresh⟩) := (List.cons.inj (List.cons.inj args2).2).1
    have eq7 : cls (σ2 ⟨"supi_relay", .msg⟩) = cls (σ1 ⟨"supi_relay", .fresh⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).1
    have witness := fire2.action sourceTheory.rules[22].actions[5] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Running",false,[cls (σ2 ⟨"idPKMF", .fresh⟩), cls (σ2 ⟨"supi_relay", .msg⟩), cls (pair (lit "relay") (pair (lit "PKMF") (pair (lit "RSC") (σ2 ⟨"RSC", .msg⟩))))]⟩ t2 at witness
    have arg0 : cls (σ2 ⟨"idPKMF", .fresh⟩) = cls msg_b := (eq6.trans eq1)
    have arg1 : cls (σ2 ⟨"supi_relay", .msg⟩) = cls msg_a := (eq7.trans eq0)
    have argsEq : [cls (σ2 ⟨"idPKMF", .fresh⟩), cls (σ2 ⟨"supi_relay", .msg⟩), cls (pair (lit "relay") (pair (lit "PKMF") (pair (lit "RSC") (σ2 ⟨"RSC", .msg⟩))))] = [cls msg_b, cls msg_a, cls (pair (lit "relay") (pair (lit "PKMF") (pair (lit "RSC") (σ2 ⟨"RSC", .msg⟩))))] := (congr (congrArg List.cons arg0) (congr (congrArg List.cons arg1) (congr (congrArg List.cons rfl) rfl)))
    rw [argsEq] at witness
    exact ⟨(pair (lit "relay") (pair (lit "PKMF") (pair (lit "RSC") (σ2 ⟨"RSC", .msg⟩)))), sourceTheory.built_term (by intro h; contradiction) fire2.sorted (.app "pair" [(.pub "relay"), (.app "pair" [(.pub "PKMF"), (.app "pair" [(.pub "RSC"), (.var ⟨"RSC", .msg⟩)])])]) (by decide +kernel), t2, witness⟩
  · obtain ⟨ep, member, σ2, t2, lt2, fire2, args2⟩ := transmission broken fire1 sourceTheory.rules[23].premises[2] (List.getElem_mem ..) rfl
      "relay_auth_request" (pair (σ1 ⟨"K_NRp", .msg⟩) (pair (σ1 ⟨"Nonce2", .fresh⟩) (pair (σ1 ⟨"UP_PRUKID", .msg⟩) (pair (σ1 ⟨"RAND", .msg⟩) (pair (σ1 ⟨"AUTN", .msg⟩) (pair (σ1 ⟨"P_TID", .msg⟩) (σ1 ⟨"GPI_MAC", .msg⟩))))))) rfl
    change ep ∈ [(sourceTheory.rules[22], sourceTheory.rules[22].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    have eq0 : cls (σ1 ⟨"supi_relay", .fresh⟩) = cls msg_a := (List.cons.inj args1).1
    have eq1 : cls (σ1 ⟨"idPKMF", .fresh⟩) = cls msg_b := (List.cons.inj (List.cons.inj args1).2).1
    have eq6 : cls (σ2 ⟨"idPKMF", .fresh⟩) = cls (σ1 ⟨"idPKMF", .fresh⟩) := (List.cons.inj (List.cons.inj args2).2).1
    have eq7 : cls (σ2 ⟨"supi_relay", .msg⟩) = cls (σ1 ⟨"supi_relay", .fresh⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).1
    have witness := fire2.action sourceTheory.rules[22].actions[5] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Running",false,[cls (σ2 ⟨"idPKMF", .fresh⟩), cls (σ2 ⟨"supi_relay", .msg⟩), cls (pair (lit "relay") (pair (lit "PKMF") (pair (lit "RSC") (σ2 ⟨"RSC", .msg⟩))))]⟩ t2 at witness
    have arg0 : cls (σ2 ⟨"idPKMF", .fresh⟩) = cls msg_b := (eq6.trans eq1)
    have arg1 : cls (σ2 ⟨"supi_relay", .msg⟩) = cls msg_a := (eq7.trans eq0)
    have argsEq : [cls (σ2 ⟨"idPKMF", .fresh⟩), cls (σ2 ⟨"supi_relay", .msg⟩), cls (pair (lit "relay") (pair (lit "PKMF") (pair (lit "RSC") (σ2 ⟨"RSC", .msg⟩))))] = [cls msg_b, cls msg_a, cls (pair (lit "relay") (pair (lit "PKMF") (pair (lit "RSC") (σ2 ⟨"RSC", .msg⟩))))] := (congr (congrArg List.cons arg0) (congr (congrArg List.cons arg1) (congr (congrArg List.cons rfl) rfl)))
    rw [argsEq] at witness
    exact ⟨(pair (lit "relay") (pair (lit "PKMF") (pair (lit "RSC") (σ2 ⟨"RSC", .msg⟩)))), sourceTheory.built_term (by intro h; contradiction) fire2.sorted (.app "pair" [(.pub "relay"), (.app "pair" [(.pub "PKMF"), (.app "pair" [(.pub "RSC"), (.var ⟨"RSC", .msg⟩)])])]) (by decide +kernel), t2, witness⟩
  · obtain ⟨ep, member, σ2, t2, lt2, fire2, args2⟩ := transmission broken fire1 sourceTheory.rules[23].premises[2] (List.getElem_mem ..) rfl
      "relay_auth_request" (pair (σ1 ⟨"K_NRp", .msg⟩) (pair (σ1 ⟨"Nonce2", .fresh⟩) (pair (σ1 ⟨"UP_PRUKID", .msg⟩) (pair (σ1 ⟨"RAND", .msg⟩) (pair (σ1 ⟨"AUTN", .msg⟩) (pair (σ1 ⟨"P_TID", .msg⟩) (σ1 ⟨"GPI_MAC", .msg⟩))))))) rfl
    change ep ∈ [(sourceTheory.rules[22], sourceTheory.rules[22].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    have eq0 : cls (σ1 ⟨"supi_relay", .fresh⟩) = cls msg_a := (List.cons.inj args1).1
    have eq1 : cls (σ1 ⟨"idPKMF", .fresh⟩) = cls msg_b := (List.cons.inj (List.cons.inj args1).2).1
    have eq6 : cls (σ2 ⟨"idPKMF", .fresh⟩) = cls (σ1 ⟨"idPKMF", .fresh⟩) := (List.cons.inj (List.cons.inj args2).2).1
    have eq7 : cls (σ2 ⟨"supi_relay", .msg⟩) = cls (σ1 ⟨"supi_relay", .fresh⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).1
    have witness := fire2.action sourceTheory.rules[22].actions[5] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Running",false,[cls (σ2 ⟨"idPKMF", .fresh⟩), cls (σ2 ⟨"supi_relay", .msg⟩), cls (pair (lit "relay") (pair (lit "PKMF") (pair (lit "RSC") (σ2 ⟨"RSC", .msg⟩))))]⟩ t2 at witness
    have arg0 : cls (σ2 ⟨"idPKMF", .fresh⟩) = cls msg_b := (eq6.trans eq1)
    have arg1 : cls (σ2 ⟨"supi_relay", .msg⟩) = cls msg_a := (eq7.trans eq0)
    have argsEq : [cls (σ2 ⟨"idPKMF", .fresh⟩), cls (σ2 ⟨"supi_relay", .msg⟩), cls (pair (lit "relay") (pair (lit "PKMF") (pair (lit "RSC") (σ2 ⟨"RSC", .msg⟩))))] = [cls msg_b, cls msg_a, cls (pair (lit "relay") (pair (lit "PKMF") (pair (lit "RSC") (σ2 ⟨"RSC", .msg⟩))))] := (congr (congrArg List.cons arg0) (congr (congrArg List.cons arg1) (congr (congrArg List.cons rfl) rfl)))
    rw [argsEq] at witness
    exact ⟨(pair (lit "relay") (pair (lit "PKMF") (pair (lit "RSC") (σ2 ⟨"RSC", .msg⟩)))), sourceTheory.built_term (by intro h; contradiction) fire2.sorted (.app "pair" [(.pub "relay"), (.app "pair" [(.pub "PKMF"), (.app "pair" [(.pub "RSC"), (.var ⟨"RSC", .msg⟩)])])]) (by decide +kernel), t2, witness⟩

#tamarin_check_axioms proof
end UP_5G_Prose_authentication_protocol.weakagreement_relay_PKMF_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
