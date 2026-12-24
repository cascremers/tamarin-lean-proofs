import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.Path
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace UP_5G_Prose_authentication_protocol.noninjectiveagreement_PKMF_relay_PLMNID_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
open Tamarin.Semantics TupleTags UP_5G_Prose_authentication_protocol.Path

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : UP_5G_Prose_authentication_protocol.noninjectiveagreement_PKMF_relay_PLMNID_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev := by
  intro tr adm θ _ msg_a _ msg_b _ msg_t _ time_i seen
  by_cases broken : Revealed tr
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (broken))))))
  apply Or.inl
  obtain ⟨ep, he, σ1, fire1, args1⟩ := Theory.taggedEmission adm.1 signature seen
    [⟨2, [.left], "PKMF"⟩, ⟨2, [.right, .left], "relay"⟩, ⟨2, [.right, .right, .left], "PLMNID"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl
      · change some (field [.left] (cls (pair (lit "PKMF") (pair (lit "relay") (pair (lit "PLMNID") msg_t))))) = some (cls (lit "PKMF"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .left] (cls (pair (lit "PKMF") (pair (lit "relay") (pair (lit "PLMNID") msg_t))))) = some (cls (lit "relay"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .right, .left] (cls (pair (lit "PKMF") (pair (lit "relay") (pair (lit "PLMNID") msg_t))))) = some (cls (lit "PLMNID"))
        simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[22], sourceTheory.rules[22].actions[10])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  obtain ⟨ep,member,σ2,t2,lt2,fire2,fact2⟩ := fire1.origin sourceTheory.rules[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[20], sourceTheory.rules[20].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  obtain ⟨ep, member, σ3, t3, lt3, fire3, args3⟩ := transmission broken fire2 sourceTheory.rules[20].premises[3] (List.getElem_mem ..) rfl
    "relaykeyrequest" (pair (σ2 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ2 ⟨"supi", .fresh⟩) (σ2 ⟨"R", .fresh⟩)), (σ2 ⟨"pk_HN", .msg⟩)]) (σ2 ⟨"idHN", .msg⟩)) (pair (σ2 ⟨"RSC", .msg⟩) (pair (σ2 ⟨"Nonce1", .msg⟩) (σ2 ⟨"PLMNID", .fresh⟩))))) rfl
  change ep ∈ [(sourceTheory.rules[19], sourceTheory.rules[19].conclusions[1])] at member
  obtain rfl := List.mem_singleton.mp member
  have eq0 : cls (σ1 ⟨"idPKMF", .fresh⟩) = cls msg_a := (List.cons.inj args1).1
  have eq1 : cls (σ1 ⟨"supi_relay", .msg⟩) = cls msg_b := (List.cons.inj (List.cons.inj args1).2).1
  have eq2 : cls (pair (lit "PKMF") (pair (lit "relay") (pair (lit "PLMNID") (σ1 ⟨"PLMNID", .fresh⟩)))) = cls (pair (lit "PKMF") (pair (lit "relay") (pair (lit "PLMNID") msg_t))) := (List.cons.inj (List.cons.inj (List.cons.inj args1).2).2).1
  have eq3 : cls (pair (lit "relay") (pair (lit "PLMNID") (σ1 ⟨"PLMNID", .fresh⟩))) = cls (pair (lit "relay") (pair (lit "PLMNID") msg_t)) := (parts eq2).2
  have eq4 : cls (pair (lit "PLMNID") (σ1 ⟨"PLMNID", .fresh⟩)) = cls (pair (lit "PLMNID") msg_t) := (parts eq3).2
  have eq5 : cls (σ1 ⟨"PLMNID", .fresh⟩) = cls msg_t := (parts eq4).2
  have eq10 : cls (σ2 ⟨"idPKMF", .fresh⟩) = cls (σ1 ⟨"idPKMF", .fresh⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).2).1
  have eq11 : cls (σ2 ⟨"supi_relay", .msg⟩) = cls (σ1 ⟨"supi_relay", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).2).2).1
  have eq16 : cls (σ2 ⟨"PLMNID", .fresh⟩) = cls (σ1 ⟨"PLMNID", .fresh⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).2).2).2).2).2).2).2).1
  have eq18 : cls (σ3 ⟨"supi_relay", .fresh⟩) = cls (σ2 ⟨"supi_relay", .msg⟩) := (List.cons.inj (List.cons.inj args3).2).1
  have eq19 : cls (σ3 ⟨"idPKMF", .fresh⟩) = cls (σ2 ⟨"idPKMF", .fresh⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).1
  have eq20 : cls (pair (lit "relaykeyrequest") (pair (σ3 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ3 ⟨"supi", .fresh⟩) (σ3 ⟨"R", .fresh⟩)), (σ3 ⟨"pk_HN", .msg⟩)]) (σ3 ⟨"idHN", .fresh⟩)) (pair (σ3 ⟨"RSC", .fresh⟩) (pair (σ3 ⟨"Nonce1", .msg⟩) (σ3 ⟨"PLMNID", .fresh⟩)))))) = cls (pair (lit "relaykeyrequest") (pair (σ2 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ2 ⟨"supi", .fresh⟩) (σ2 ⟨"R", .fresh⟩)), (σ2 ⟨"pk_HN", .msg⟩)]) (σ2 ⟨"idHN", .msg⟩)) (pair (σ2 ⟨"RSC", .msg⟩) (pair (σ2 ⟨"Nonce1", .msg⟩) (σ2 ⟨"PLMNID", .fresh⟩)))))) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).2).1
  have eq21 : cls (pair (σ3 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ3 ⟨"supi", .fresh⟩) (σ3 ⟨"R", .fresh⟩)), (σ3 ⟨"pk_HN", .msg⟩)]) (σ3 ⟨"idHN", .fresh⟩)) (pair (σ3 ⟨"RSC", .fresh⟩) (pair (σ3 ⟨"Nonce1", .msg⟩) (σ3 ⟨"PLMNID", .fresh⟩))))) = cls (pair (σ2 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ2 ⟨"supi", .fresh⟩) (σ2 ⟨"R", .fresh⟩)), (σ2 ⟨"pk_HN", .msg⟩)]) (σ2 ⟨"idHN", .msg⟩)) (pair (σ2 ⟨"RSC", .msg⟩) (pair (σ2 ⟨"Nonce1", .msg⟩) (σ2 ⟨"PLMNID", .fresh⟩))))) := (parts eq20).2
  have eq22 : cls (pair (pair (.app "aenc" [(pair (σ3 ⟨"supi", .fresh⟩) (σ3 ⟨"R", .fresh⟩)), (σ3 ⟨"pk_HN", .msg⟩)]) (σ3 ⟨"idHN", .fresh⟩)) (pair (σ3 ⟨"RSC", .fresh⟩) (pair (σ3 ⟨"Nonce1", .msg⟩) (σ3 ⟨"PLMNID", .fresh⟩)))) = cls (pair (pair (.app "aenc" [(pair (σ2 ⟨"supi", .fresh⟩) (σ2 ⟨"R", .fresh⟩)), (σ2 ⟨"pk_HN", .msg⟩)]) (σ2 ⟨"idHN", .msg⟩)) (pair (σ2 ⟨"RSC", .msg⟩) (pair (σ2 ⟨"Nonce1", .msg⟩) (σ2 ⟨"PLMNID", .fresh⟩)))) := (parts eq21).2
  have eq26 : cls (pair (σ3 ⟨"RSC", .fresh⟩) (pair (σ3 ⟨"Nonce1", .msg⟩) (σ3 ⟨"PLMNID", .fresh⟩))) = cls (pair (σ2 ⟨"RSC", .msg⟩) (pair (σ2 ⟨"Nonce1", .msg⟩) (σ2 ⟨"PLMNID", .fresh⟩))) := (parts eq22).2
  have eq28 : cls (pair (σ3 ⟨"Nonce1", .msg⟩) (σ3 ⟨"PLMNID", .fresh⟩)) = cls (pair (σ2 ⟨"Nonce1", .msg⟩) (σ2 ⟨"PLMNID", .fresh⟩)) := (parts eq26).2
  have eq30 : cls (σ3 ⟨"PLMNID", .fresh⟩) = cls (σ2 ⟨"PLMNID", .fresh⟩) := (parts eq28).2
  have witness := fire3.action sourceTheory.rules[19].actions[4] (List.getElem_mem ..)
  change tr.actionOccursAt ⟨"Running",false,[cls (σ3 ⟨"supi_relay", .fresh⟩), cls (σ3 ⟨"idPKMF", .fresh⟩), cls (pair (lit "PKMF") (pair (lit "relay") (pair (lit "PLMNID") (σ3 ⟨"PLMNID", .fresh⟩))))]⟩ t3 at witness
  have arg0 : cls (σ3 ⟨"supi_relay", .fresh⟩) = cls msg_b := ((eq18.trans eq11).trans eq1)
  have arg1 : cls (σ3 ⟨"idPKMF", .fresh⟩) = cls msg_a := ((eq19.trans eq10).trans eq0)
  have arg2 : cls (pair (lit "PKMF") (pair (lit "relay") (pair (lit "PLMNID") (σ3 ⟨"PLMNID", .fresh⟩)))) = cls (pair (lit "PKMF") (pair (lit "relay") (pair (lit "PLMNID") msg_t))) := (pairClassCong rfl (pairClassCong rfl (pairClassCong rfl ((eq30.trans eq16).trans eq5))))
  have argsEq : [cls (σ3 ⟨"supi_relay", .fresh⟩), cls (σ3 ⟨"idPKMF", .fresh⟩), cls (pair (lit "PKMF") (pair (lit "relay") (pair (lit "PLMNID") (σ3 ⟨"PLMNID", .fresh⟩))))] = [cls msg_b, cls msg_a, cls (pair (lit "PKMF") (pair (lit "relay") (pair (lit "PLMNID") msg_t)))] := (congr (congrArg List.cons arg0) (congr (congrArg List.cons arg1) (congr (congrArg List.cons arg2) rfl)))
  rw [argsEq] at witness
  exact ⟨t3, witness⟩

#tamarin_check_axioms proof
end UP_5G_Prose_authentication_protocol.noninjectiveagreement_PKMF_relay_PLMNID_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
