import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.SessionPaths

namespace UP_5G_Prose_authentication_protocol.noninjectiveagreement_relay_PKMF_RSC_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
open Tamarin.Semantics TupleTags UP_5G_Prose_authentication_protocol.Path

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : UP_5G_Prose_authentication_protocol.noninjectiveagreement_relay_PKMF_RSC_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev := by
  intro tr adm θ _ msg_a hmsg_a msg_b hmsg_b msg_t hmsg_t time_i seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases broken : Revealed ex.trace
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (broken))))))
  apply Or.inl
  obtain ⟨ep,he,σ1,i1,fire1,tm1,args1⟩ := Execution.firedTagged valid signature seen
    [⟨2, [.left], "relay"⟩, ⟨2, [.right, .left], "PKMF"⟩, ⟨2, [.right, .right, .left], "RSC"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl
      · change some (field [.left] (cls (pair (lit "relay") (pair (lit "PKMF") (pair (lit "RSC") msg_t))))) = some (cls (lit "relay"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .left] (cls (pair (lit "relay") (pair (lit "PKMF") (pair (lit "RSC") msg_t))))) = some (cls (lit "PKMF"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .right, .left] (cls (pair (lit "relay") (pair (lit "PKMF") (pair (lit "RSC") msg_t))))) = some (cls (lit "RSC"))
        simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[23], sourceTheory.rules[23].actions[1])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  obtain ⟨ep,member,σ2,i2,lt2,fire2,fact2⟩ := fire1.origin valid sourceTheory.rules[23].premises[1] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[19], sourceTheory.rules[19].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  obtain ⟨ep,member,σ3,i3,lt3,fire3,args3⟩ := sessionTransmission valid broken fire1 sourceTheory.rules[23].premises[2] (List.getElem_mem ..) rfl
    "relay_auth_request" (pair (σ1 ⟨"K_NRp", .msg⟩) (pair (σ1 ⟨"Nonce2", .fresh⟩) (pair (σ1 ⟨"UP_PRUKID", .msg⟩) (pair (σ1 ⟨"RAND", .msg⟩) (pair (σ1 ⟨"AUTN", .msg⟩) (pair (σ1 ⟨"P_TID", .msg⟩) (σ1 ⟨"GPI_MAC", .msg⟩))))))) rfl
  change ep ∈ [(sourceTheory.rules[22], sourceTheory.rules[22].conclusions[1])] at member
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨ep,member,σ6,i6,lt6,fire6,fact6⟩ := fire3.origin valid sourceTheory.rules[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[20], sourceTheory.rules[20].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args6 := congrArg (fun f : GFact FV PV E => f.args) fact6
  obtain ⟨ep,member,σ11,i11,lt11,fire11,args11⟩ := sessionTransmission valid broken fire6 sourceTheory.rules[20].premises[3] (List.getElem_mem ..) rfl
    "relaykeyrequest" (pair (σ6 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ6 ⟨"supi", .fresh⟩) (σ6 ⟨"R", .fresh⟩)), (σ6 ⟨"pk_HN", .msg⟩)]) (σ6 ⟨"idHN", .msg⟩)) (pair (σ6 ⟨"RSC", .msg⟩) (pair (σ6 ⟨"Nonce1", .msg⟩) (σ6 ⟨"PLMNID", .fresh⟩))))) rfl
  change ep ∈ [(sourceTheory.rules[19], sourceTheory.rules[19].conclusions[1])] at member
  obtain rfl := List.mem_singleton.mp member
  have field0 := congrArg (fun xs : List Q => xs[1]?) args3
  change some (cls (σ3 ⟨"idPKMF", .fresh⟩)) = some (cls (σ1 ⟨"idPKMF", .fresh⟩)) at field0
  have eq2 : cls (σ3 ⟨"idPKMF", .fresh⟩) = cls (σ1 ⟨"idPKMF", .fresh⟩) := Option.some.inj field0
  have field3 := congrArg (fun xs : List Q => xs[1]?) args1
  change some (cls (σ1 ⟨"idPKMF", .fresh⟩)) = some (cls msg_b) at field3
  have eq5 : cls (σ1 ⟨"idPKMF", .fresh⟩) = cls msg_b := Option.some.inj field3
  have eq6 : cls (σ3 ⟨"idPKMF", .fresh⟩) = cls msg_b := (eq2.trans eq5)
  have field7 := congrArg (fun xs : List Q => xs[2]?) args3
  change some (cls (σ3 ⟨"supi_relay", .msg⟩)) = some (cls (σ1 ⟨"supi_relay", .fresh⟩)) at field7
  have eq9 : cls (σ3 ⟨"supi_relay", .msg⟩) = cls (σ1 ⟨"supi_relay", .fresh⟩) := Option.some.inj field7
  have field10 := congrArg (fun xs : List Q => xs[0]?) args1
  change some (cls (σ1 ⟨"supi_relay", .fresh⟩)) = some (cls msg_a) at field10
  have eq12 : cls (σ1 ⟨"supi_relay", .fresh⟩) = cls msg_a := Option.some.inj field10
  have eq13 : cls (σ3 ⟨"supi_relay", .msg⟩) = cls msg_a := (eq9.trans eq12)
  have field14 := congrArg (fun xs : List Q => xs[2]?) args1
  change some (cls (pair (lit "relay") (pair (lit "PKMF") (pair (lit "RSC") (σ1 ⟨"RSC", .fresh⟩))))) = some (cls (pair (lit "relay") (pair (lit "PKMF") (pair (lit "RSC") msg_t)))) at field14
  have eq16 : cls (pair (lit "relay") (pair (lit "PKMF") (pair (lit "RSC") (σ1 ⟨"RSC", .fresh⟩)))) = cls (pair (lit "relay") (pair (lit "PKMF") (pair (lit "RSC") msg_t))) := Option.some.inj field14
  have eq17 : cls (pair (lit "PKMF") (pair (lit "RSC") msg_t)) = cls (pair (lit "PKMF") (pair (lit "RSC") (σ1 ⟨"RSC", .fresh⟩))) := (parts eq16.symm).2
  have eq18 : cls (pair (lit "RSC") msg_t) = cls (pair (lit "RSC") (σ1 ⟨"RSC", .fresh⟩)) := (parts eq17).2
  have eq19 : cls msg_t = cls (σ1 ⟨"RSC", .fresh⟩) := (parts eq18).2
  have field20 := congrArg (fun xs : List Q => xs[7]?) args2
  change some (cls (σ2 ⟨"RSC", .fresh⟩)) = some (cls (σ1 ⟨"RSC", .fresh⟩)) at field20
  have eq22 : cls (σ2 ⟨"RSC", .fresh⟩) = cls (σ1 ⟨"RSC", .fresh⟩) := Option.some.inj field20
  have field23 := congrArg (fun xs : List Q => xs[0]?) args2
  change some (cls (σ2 ⟨"transactionid", .fresh⟩)) = some (cls (σ1 ⟨"transactionid", .fresh⟩)) at field23
  have eq25 : cls (σ2 ⟨"transactionid", .fresh⟩) = cls (σ1 ⟨"transactionid", .fresh⟩) := Option.some.inj field23
  have field26 := congrArg (fun xs : List Q => xs[0]?) args3
  change some (cls (σ3 ⟨"transactionid", .msg⟩)) = some (cls (σ1 ⟨"transactionid", .fresh⟩)) at field26
  have eq28 : cls (σ3 ⟨"transactionid", .msg⟩) = cls (σ1 ⟨"transactionid", .fresh⟩) := Option.some.inj field26
  have field29 := congrArg (fun xs : List Q => xs[0]?) args6
  change some (cls (σ6 ⟨"transactionid", .msg⟩)) = some (cls (σ3 ⟨"transactionid", .msg⟩)) at field29
  have eq31 : cls (σ6 ⟨"transactionid", .msg⟩) = cls (σ3 ⟨"transactionid", .msg⟩) := Option.some.inj field29
  have field32 := congrArg (fun xs : List Q => xs[0]?) args11
  change some (cls (σ11 ⟨"transactionid", .fresh⟩)) = some (cls (σ6 ⟨"transactionid", .msg⟩)) at field32
  have eq34 : cls (σ11 ⟨"transactionid", .fresh⟩) = cls (σ6 ⟨"transactionid", .msg⟩) := Option.some.inj field32
  have eq35 : cls (σ2 ⟨"transactionid", .fresh⟩) = cls (σ11 ⟨"transactionid", .fresh⟩) := (((eq25.trans eq28.symm).trans eq31.symm).trans eq34.symm)
  have same2_11 := fire2.sameAllocation fire11 valid (by decide +kernel) eq35 (List.getElem_mem (n := 0) (by change 0 < 5; decide)) (List.getElem_mem (n := 0) (by change 0 < 5; decide))
  have project37 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[3]?.bind (fun (f : GFact FV PV E) => f.args[0]?)) same2_11
  change some (cls (σ2 ⟨"RSC", .fresh⟩)) = some (cls (σ11 ⟨"RSC", .fresh⟩)) at project37
  have eq39 : cls (σ2 ⟨"RSC", .fresh⟩) = cls (σ11 ⟨"RSC", .fresh⟩) := Option.some.inj project37
  have field40 := congrArg (fun xs : List Q => xs[3]?) args11
  change some (cls (pair (lit "relaykeyrequest") (pair (σ11 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ11 ⟨"supi", .fresh⟩) (σ11 ⟨"R", .fresh⟩)), (σ11 ⟨"pk_HN", .msg⟩)]) (σ11 ⟨"idHN", .fresh⟩)) (pair (σ11 ⟨"RSC", .fresh⟩) (pair (σ11 ⟨"Nonce1", .msg⟩) (σ11 ⟨"PLMNID", .fresh⟩))))))) = some (cls (pair (lit "relaykeyrequest") (pair (σ6 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ6 ⟨"supi", .fresh⟩) (σ6 ⟨"R", .fresh⟩)), (σ6 ⟨"pk_HN", .msg⟩)]) (σ6 ⟨"idHN", .msg⟩)) (pair (σ6 ⟨"RSC", .msg⟩) (pair (σ6 ⟨"Nonce1", .msg⟩) (σ6 ⟨"PLMNID", .fresh⟩))))))) at field40
  have eq42 : cls (pair (lit "relaykeyrequest") (pair (σ11 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ11 ⟨"supi", .fresh⟩) (σ11 ⟨"R", .fresh⟩)), (σ11 ⟨"pk_HN", .msg⟩)]) (σ11 ⟨"idHN", .fresh⟩)) (pair (σ11 ⟨"RSC", .fresh⟩) (pair (σ11 ⟨"Nonce1", .msg⟩) (σ11 ⟨"PLMNID", .fresh⟩)))))) = cls (pair (lit "relaykeyrequest") (pair (σ6 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ6 ⟨"supi", .fresh⟩) (σ6 ⟨"R", .fresh⟩)), (σ6 ⟨"pk_HN", .msg⟩)]) (σ6 ⟨"idHN", .msg⟩)) (pair (σ6 ⟨"RSC", .msg⟩) (pair (σ6 ⟨"Nonce1", .msg⟩) (σ6 ⟨"PLMNID", .fresh⟩)))))) := Option.some.inj field40
  have eq43 : cls (pair (σ6 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ6 ⟨"supi", .fresh⟩) (σ6 ⟨"R", .fresh⟩)), (σ6 ⟨"pk_HN", .msg⟩)]) (σ6 ⟨"idHN", .msg⟩)) (pair (σ6 ⟨"RSC", .msg⟩) (pair (σ6 ⟨"Nonce1", .msg⟩) (σ6 ⟨"PLMNID", .fresh⟩))))) = cls (pair (σ11 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ11 ⟨"supi", .fresh⟩) (σ11 ⟨"R", .fresh⟩)), (σ11 ⟨"pk_HN", .msg⟩)]) (σ11 ⟨"idHN", .fresh⟩)) (pair (σ11 ⟨"RSC", .fresh⟩) (pair (σ11 ⟨"Nonce1", .msg⟩) (σ11 ⟨"PLMNID", .fresh⟩))))) := (parts eq42.symm).2
  have eq44 : cls (pair (pair (.app "aenc" [(pair (σ6 ⟨"supi", .fresh⟩) (σ6 ⟨"R", .fresh⟩)), (σ6 ⟨"pk_HN", .msg⟩)]) (σ6 ⟨"idHN", .msg⟩)) (pair (σ6 ⟨"RSC", .msg⟩) (pair (σ6 ⟨"Nonce1", .msg⟩) (σ6 ⟨"PLMNID", .fresh⟩)))) = cls (pair (pair (.app "aenc" [(pair (σ11 ⟨"supi", .fresh⟩) (σ11 ⟨"R", .fresh⟩)), (σ11 ⟨"pk_HN", .msg⟩)]) (σ11 ⟨"idHN", .fresh⟩)) (pair (σ11 ⟨"RSC", .fresh⟩) (pair (σ11 ⟨"Nonce1", .msg⟩) (σ11 ⟨"PLMNID", .fresh⟩)))) := (parts eq43).2
  have eq45 : cls (pair (σ6 ⟨"RSC", .msg⟩) (pair (σ6 ⟨"Nonce1", .msg⟩) (σ6 ⟨"PLMNID", .fresh⟩))) = cls (pair (σ11 ⟨"RSC", .fresh⟩) (pair (σ11 ⟨"Nonce1", .msg⟩) (σ11 ⟨"PLMNID", .fresh⟩))) := (parts eq44).2
  have eq46 : cls (σ6 ⟨"RSC", .msg⟩) = cls (σ11 ⟨"RSC", .fresh⟩) := (parts eq45).1
  have field47 := congrArg (fun xs : List Q => xs[7]?) args6
  change some (cls (σ6 ⟨"RSC", .msg⟩)) = some (cls (σ3 ⟨"RSC", .msg⟩)) at field47
  have eq49 : cls (σ6 ⟨"RSC", .msg⟩) = cls (σ3 ⟨"RSC", .msg⟩) := Option.some.inj field47
  have eq50 : cls msg_t = cls (σ3 ⟨"RSC", .msg⟩) := ((((eq19.trans eq22.symm).trans eq39).trans eq46.symm).trans eq49)
  have eq51 : cls (pair (lit "RSC") msg_t) = cls (pair (lit "RSC") (σ3 ⟨"RSC", .msg⟩)) := TamarinDyLean.cls_app_congr "pair" [] [(lit "RSC"), msg_t] [(lit "RSC"), (σ3 ⟨"RSC", .msg⟩)] (show [cls (lit "RSC"), cls msg_t] = [cls (lit "RSC"), cls (σ3 ⟨"RSC", .msg⟩)] from (congr (congrArg List.cons rfl) (congr (congrArg List.cons eq50) rfl)))
  have eq52 : cls (pair (lit "PKMF") (pair (lit "RSC") msg_t)) = cls (pair (lit "PKMF") (pair (lit "RSC") (σ3 ⟨"RSC", .msg⟩))) := TamarinDyLean.cls_app_congr "pair" [] [(lit "PKMF"), (pair (lit "RSC") msg_t)] [(lit "PKMF"), (pair (lit "RSC") (σ3 ⟨"RSC", .msg⟩))] (show [cls (lit "PKMF"), cls (pair (lit "RSC") msg_t)] = [cls (lit "PKMF"), cls (pair (lit "RSC") (σ3 ⟨"RSC", .msg⟩))] from (congr (congrArg List.cons rfl) (congr (congrArg List.cons eq51) rfl)))
  have eq53 : cls (pair (lit "relay") (pair (lit "PKMF") (pair (lit "RSC") msg_t))) = cls (pair (lit "relay") (pair (lit "PKMF") (pair (lit "RSC") (σ3 ⟨"RSC", .msg⟩)))) := TamarinDyLean.cls_app_congr "pair" [] [(lit "relay"), (pair (lit "PKMF") (pair (lit "RSC") msg_t))] [(lit "relay"), (pair (lit "PKMF") (pair (lit "RSC") (σ3 ⟨"RSC", .msg⟩)))] (show [cls (lit "relay"), cls (pair (lit "PKMF") (pair (lit "RSC") msg_t))] = [cls (lit "relay"), cls (pair (lit "PKMF") (pair (lit "RSC") (σ3 ⟨"RSC", .msg⟩)))] from (congr (congrArg List.cons rfl) (congr (congrArg List.cons eq52) rfl)))
  have witness := (fire3.firingAt valid).action sourceTheory.rules[22].actions[5] (List.getElem_mem ..)
  change ex.trace.actionOccursAt ⟨"Running",false,[cls (σ3 ⟨"idPKMF", .fresh⟩), cls (σ3 ⟨"supi_relay", .msg⟩), cls (pair (lit "relay") (pair (lit "PKMF") (pair (lit "RSC") (σ3 ⟨"RSC", .msg⟩))))]⟩ ((i3+1 : Nat) : Rat) at witness
  have argsEq : [cls (σ3 ⟨"idPKMF", .fresh⟩), cls (σ3 ⟨"supi_relay", .msg⟩), cls (pair (lit "relay") (pair (lit "PKMF") (pair (lit "RSC") (σ3 ⟨"RSC", .msg⟩))))] = [cls msg_b, cls msg_a, cls (pair (lit "relay") (pair (lit "PKMF") (pair (lit "RSC") msg_t)))] := (congr (congrArg List.cons eq6) (congr (congrArg List.cons eq13) (congr (congrArg List.cons eq53.symm) rfl)))
  rw [argsEq] at witness
  exact ⟨((i3+1 : Nat) : Rat), witness⟩

#tamarin_check_axioms proof
end UP_5G_Prose_authentication_protocol.noninjectiveagreement_relay_PKMF_RSC_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
