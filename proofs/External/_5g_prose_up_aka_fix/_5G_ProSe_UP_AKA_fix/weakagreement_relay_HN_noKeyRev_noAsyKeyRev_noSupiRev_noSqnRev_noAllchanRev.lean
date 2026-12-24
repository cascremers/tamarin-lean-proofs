import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.SessionPaths

namespace UP_5G_Prose_authentication_protocol.weakagreement_relay_HN_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
open Tamarin.Semantics TupleTags UP_5G_Prose_authentication_protocol.Path

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : UP_5G_Prose_authentication_protocol.weakagreement_relay_HN_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev := by
  intro tr adm θ _ msg_a hmsg_a msg_b hmsg_b msg_t hmsg_t time_i seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases broken : Revealed ex.trace
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (broken))))))
  apply Or.inl
  obtain ⟨ep,he,σ1,i1,fire1,tm1,args1⟩ := Execution.firedTagged valid signature seen
    [⟨2, [.left], "relay"⟩, ⟨2, [.right, .left], "HN"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · change some (field [.left] (cls (pair (lit "relay") (pair (lit "HN") msg_t)))) = some (cls (lit "relay"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .left] (cls (pair (lit "relay") (pair (lit "HN") msg_t)))) = some (cls (lit "HN"))
        simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[23], sourceTheory.rules[23].actions[4]), (sourceTheory.rules[23], sourceTheory.rules[23].actions[5]), (sourceTheory.rules[23], sourceTheory.rules[23].actions[6])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · obtain ⟨ep,member,σ2,i2,lt2,fire2,fact2⟩ := fire1.origin valid sourceTheory.rules[23].premises[1] (List.getElem_mem ..)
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
    obtain ⟨ep,member,σ7,i7,lt7,fire7,args7⟩ := sessionTransmission valid broken fire3 sourceTheory.rules[22].premises[1] (List.getElem_mem ..) rfl
      "ProseAuthenticateResponse" (pair (σ3 ⟨"K_NRp", .msg⟩) (pair (σ3 ⟨"Nonce2", .fresh⟩) (pair (σ3 ⟨"UP_PRUKID", .msg⟩) (pair (σ3 ⟨"RAND", .msg⟩) (pair (σ3 ⟨"AUTN", .msg⟩) (pair (σ3 ⟨"P_TID", .msg⟩) (σ3 ⟨"GPI_MAC", .msg⟩))))))) rfl
    change ep ∈ [(sourceTheory.rules[21], sourceTheory.rules[21].conclusions[2])] at member
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨ep,member,σ11,i11,lt11,fire11,args11⟩ := sessionTransmission valid broken fire6 sourceTheory.rules[20].premises[3] (List.getElem_mem ..) rfl
      "relaykeyrequest" (pair (σ6 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ6 ⟨"supi", .fresh⟩) (σ6 ⟨"R", .fresh⟩)), (σ6 ⟨"pk_HN", .msg⟩)]) (σ6 ⟨"idHN", .msg⟩)) (pair (σ6 ⟨"RSC", .msg⟩) (pair (σ6 ⟨"Nonce1", .msg⟩) (σ6 ⟨"PLMNID", .fresh⟩))))) rfl
    change ep ∈ [(sourceTheory.rules[19], sourceTheory.rules[19].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨ep,member,σ13,i13,lt13,fire13,args13⟩ := sessionTransmission valid broken fire7 sourceTheory.rules[21].premises[1] (List.getElem_mem ..) rfl
      "ProseAuthenticateRequest" (pair (pair (.app "aenc" [(pair (σ7 ⟨"supi", .fresh⟩) (σ7 ⟨"R", .fresh⟩)), (.app "pk" [(σ7 ⟨"sk_HN", .fresh⟩)])]) (σ7 ⟨"idHN", .fresh⟩)) (pair (σ7 ⟨"RSC", .fresh⟩) (pair (σ7 ⟨"Nonce1", .msg⟩) (pair (σ7 ⟨"supi_relay", .fresh⟩) (σ7 ⟨"PLMNID", .fresh⟩))))) rfl
    change ep ∈ [(sourceTheory.rules[20], sourceTheory.rules[20].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    have field0 := congrArg (fun xs : List Q => xs[1]?) args7
    change some (cls (σ7 ⟨"idHN", .fresh⟩)) = some (cls (σ3 ⟨"idHN", .msg⟩)) at field0
    have eq2 : cls (σ7 ⟨"idHN", .fresh⟩) = cls (σ3 ⟨"idHN", .msg⟩) := Option.some.inj field0
    have field3 := congrArg (fun xs : List Q => xs[6]?) args6
    change some (cls (σ6 ⟨"idHN", .msg⟩)) = some (cls (σ3 ⟨"idHN", .msg⟩)) at field3
    have eq5 : cls (σ6 ⟨"idHN", .msg⟩) = cls (σ3 ⟨"idHN", .msg⟩) := Option.some.inj field3
    have field6 := congrArg (fun xs : List Q => xs[3]?) args11
    change some (cls (pair (lit "relaykeyrequest") (pair (σ11 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ11 ⟨"supi", .fresh⟩) (σ11 ⟨"R", .fresh⟩)), (σ11 ⟨"pk_HN", .msg⟩)]) (σ11 ⟨"idHN", .fresh⟩)) (pair (σ11 ⟨"RSC", .fresh⟩) (pair (σ11 ⟨"Nonce1", .msg⟩) (σ11 ⟨"PLMNID", .fresh⟩))))))) = some (cls (pair (lit "relaykeyrequest") (pair (σ6 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ6 ⟨"supi", .fresh⟩) (σ6 ⟨"R", .fresh⟩)), (σ6 ⟨"pk_HN", .msg⟩)]) (σ6 ⟨"idHN", .msg⟩)) (pair (σ6 ⟨"RSC", .msg⟩) (pair (σ6 ⟨"Nonce1", .msg⟩) (σ6 ⟨"PLMNID", .fresh⟩))))))) at field6
    have eq8 : cls (pair (lit "relaykeyrequest") (pair (σ11 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ11 ⟨"supi", .fresh⟩) (σ11 ⟨"R", .fresh⟩)), (σ11 ⟨"pk_HN", .msg⟩)]) (σ11 ⟨"idHN", .fresh⟩)) (pair (σ11 ⟨"RSC", .fresh⟩) (pair (σ11 ⟨"Nonce1", .msg⟩) (σ11 ⟨"PLMNID", .fresh⟩)))))) = cls (pair (lit "relaykeyrequest") (pair (σ6 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ6 ⟨"supi", .fresh⟩) (σ6 ⟨"R", .fresh⟩)), (σ6 ⟨"pk_HN", .msg⟩)]) (σ6 ⟨"idHN", .msg⟩)) (pair (σ6 ⟨"RSC", .msg⟩) (pair (σ6 ⟨"Nonce1", .msg⟩) (σ6 ⟨"PLMNID", .fresh⟩)))))) := Option.some.inj field6
    have eq9 : cls (pair (σ6 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ6 ⟨"supi", .fresh⟩) (σ6 ⟨"R", .fresh⟩)), (σ6 ⟨"pk_HN", .msg⟩)]) (σ6 ⟨"idHN", .msg⟩)) (pair (σ6 ⟨"RSC", .msg⟩) (pair (σ6 ⟨"Nonce1", .msg⟩) (σ6 ⟨"PLMNID", .fresh⟩))))) = cls (pair (σ11 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ11 ⟨"supi", .fresh⟩) (σ11 ⟨"R", .fresh⟩)), (σ11 ⟨"pk_HN", .msg⟩)]) (σ11 ⟨"idHN", .fresh⟩)) (pair (σ11 ⟨"RSC", .fresh⟩) (pair (σ11 ⟨"Nonce1", .msg⟩) (σ11 ⟨"PLMNID", .fresh⟩))))) := (parts eq8.symm).2
    have eq10 : cls (pair (pair (.app "aenc" [(pair (σ6 ⟨"supi", .fresh⟩) (σ6 ⟨"R", .fresh⟩)), (σ6 ⟨"pk_HN", .msg⟩)]) (σ6 ⟨"idHN", .msg⟩)) (pair (σ6 ⟨"RSC", .msg⟩) (pair (σ6 ⟨"Nonce1", .msg⟩) (σ6 ⟨"PLMNID", .fresh⟩)))) = cls (pair (pair (.app "aenc" [(pair (σ11 ⟨"supi", .fresh⟩) (σ11 ⟨"R", .fresh⟩)), (σ11 ⟨"pk_HN", .msg⟩)]) (σ11 ⟨"idHN", .fresh⟩)) (pair (σ11 ⟨"RSC", .fresh⟩) (pair (σ11 ⟨"Nonce1", .msg⟩) (σ11 ⟨"PLMNID", .fresh⟩)))) := (parts eq9).2
    have eq11 : cls (pair (.app "aenc" [(pair (σ6 ⟨"supi", .fresh⟩) (σ6 ⟨"R", .fresh⟩)), (σ6 ⟨"pk_HN", .msg⟩)]) (σ6 ⟨"idHN", .msg⟩)) = cls (pair (.app "aenc" [(pair (σ11 ⟨"supi", .fresh⟩) (σ11 ⟨"R", .fresh⟩)), (σ11 ⟨"pk_HN", .msg⟩)]) (σ11 ⟨"idHN", .fresh⟩)) := (parts eq10).1
    have eq12 : cls (σ6 ⟨"idHN", .msg⟩) = cls (σ11 ⟨"idHN", .fresh⟩) := (parts eq11).2
    have field13 := congrArg (fun xs : List Q => xs[0]?) args2
    change some (cls (σ2 ⟨"transactionid", .fresh⟩)) = some (cls (σ1 ⟨"transactionid", .fresh⟩)) at field13
    have eq15 : cls (σ2 ⟨"transactionid", .fresh⟩) = cls (σ1 ⟨"transactionid", .fresh⟩) := Option.some.inj field13
    have field16 := congrArg (fun xs : List Q => xs[0]?) args3
    change some (cls (σ3 ⟨"transactionid", .msg⟩)) = some (cls (σ1 ⟨"transactionid", .fresh⟩)) at field16
    have eq18 : cls (σ3 ⟨"transactionid", .msg⟩) = cls (σ1 ⟨"transactionid", .fresh⟩) := Option.some.inj field16
    have field19 := congrArg (fun xs : List Q => xs[0]?) args6
    change some (cls (σ6 ⟨"transactionid", .msg⟩)) = some (cls (σ3 ⟨"transactionid", .msg⟩)) at field19
    have eq21 : cls (σ6 ⟨"transactionid", .msg⟩) = cls (σ3 ⟨"transactionid", .msg⟩) := Option.some.inj field19
    have field22 := congrArg (fun xs : List Q => xs[0]?) args11
    change some (cls (σ11 ⟨"transactionid", .fresh⟩)) = some (cls (σ6 ⟨"transactionid", .msg⟩)) at field22
    have eq24 : cls (σ11 ⟨"transactionid", .fresh⟩) = cls (σ6 ⟨"transactionid", .msg⟩) := Option.some.inj field22
    have eq25 : cls (σ2 ⟨"transactionid", .fresh⟩) = cls (σ11 ⟨"transactionid", .fresh⟩) := (((eq15.trans eq18.symm).trans eq21.symm).trans eq24.symm)
    have same2_11 := fire2.sameAllocation fire11 valid (by decide +kernel) eq25 (List.getElem_mem (n := 0) (by change 0 < 5; decide)) (List.getElem_mem (n := 0) (by change 0 < 5; decide))
    have project27 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind (fun (f : GFact FV PV E) => f.args[5]?)) same2_11
    change some (cls (σ2 ⟨"idHN", .fresh⟩)) = some (cls (σ11 ⟨"idHN", .fresh⟩)) at project27
    have eq29 : cls (σ2 ⟨"idHN", .fresh⟩) = cls (σ11 ⟨"idHN", .fresh⟩) := Option.some.inj project27
    have field30 := congrArg (fun xs : List Q => xs[5]?) args2
    change some (cls (σ2 ⟨"idHN", .fresh⟩)) = some (cls (σ1 ⟨"idHN", .msg⟩)) at field30
    have eq32 : cls (σ2 ⟨"idHN", .fresh⟩) = cls (σ1 ⟨"idHN", .msg⟩) := Option.some.inj field30
    have field33 := congrArg (fun xs : List Q => xs[1]?) args1
    change some (cls (σ1 ⟨"idHN", .msg⟩)) = some (cls msg_b) at field33
    have eq35 : cls (σ1 ⟨"idHN", .msg⟩) = cls msg_b := Option.some.inj field33
    have eq36 : cls (σ7 ⟨"idHN", .fresh⟩) = cls msg_b := (((((eq2.trans eq5.symm).trans eq12).trans eq29.symm).trans eq32).trans eq35)
    have field37 := congrArg (fun xs : List Q => xs[3]?) args13
    change some (cls (pair (lit "ProseAuthenticateRequest") (pair (pair (.app "aenc" [(pair (σ13 ⟨"supi", .fresh⟩) (σ13 ⟨"R", .fresh⟩)), (σ13 ⟨"pk_HN", .msg⟩)]) (σ13 ⟨"idHN", .msg⟩)) (pair (σ13 ⟨"RSC", .msg⟩) (pair (σ13 ⟨"Nonce1", .msg⟩) (pair (σ13 ⟨"supi_relay", .msg⟩) (σ13 ⟨"PLMNID", .fresh⟩))))))) = some (cls (pair (lit "ProseAuthenticateRequest") (pair (pair (.app "aenc" [(pair (σ7 ⟨"supi", .fresh⟩) (σ7 ⟨"R", .fresh⟩)), (.app "pk" [(σ7 ⟨"sk_HN", .fresh⟩)])]) (σ7 ⟨"idHN", .fresh⟩)) (pair (σ7 ⟨"RSC", .fresh⟩) (pair (σ7 ⟨"Nonce1", .msg⟩) (pair (σ7 ⟨"supi_relay", .fresh⟩) (σ7 ⟨"PLMNID", .fresh⟩))))))) at field37
    have eq39 : cls (pair (lit "ProseAuthenticateRequest") (pair (pair (.app "aenc" [(pair (σ13 ⟨"supi", .fresh⟩) (σ13 ⟨"R", .fresh⟩)), (σ13 ⟨"pk_HN", .msg⟩)]) (σ13 ⟨"idHN", .msg⟩)) (pair (σ13 ⟨"RSC", .msg⟩) (pair (σ13 ⟨"Nonce1", .msg⟩) (pair (σ13 ⟨"supi_relay", .msg⟩) (σ13 ⟨"PLMNID", .fresh⟩)))))) = cls (pair (lit "ProseAuthenticateRequest") (pair (pair (.app "aenc" [(pair (σ7 ⟨"supi", .fresh⟩) (σ7 ⟨"R", .fresh⟩)), (.app "pk" [(σ7 ⟨"sk_HN", .fresh⟩)])]) (σ7 ⟨"idHN", .fresh⟩)) (pair (σ7 ⟨"RSC", .fresh⟩) (pair (σ7 ⟨"Nonce1", .msg⟩) (pair (σ7 ⟨"supi_relay", .fresh⟩) (σ7 ⟨"PLMNID", .fresh⟩)))))) := Option.some.inj field37
    have eq40 : cls (pair (pair (.app "aenc" [(pair (σ7 ⟨"supi", .fresh⟩) (σ7 ⟨"R", .fresh⟩)), (.app "pk" [(σ7 ⟨"sk_HN", .fresh⟩)])]) (σ7 ⟨"idHN", .fresh⟩)) (pair (σ7 ⟨"RSC", .fresh⟩) (pair (σ7 ⟨"Nonce1", .msg⟩) (pair (σ7 ⟨"supi_relay", .fresh⟩) (σ7 ⟨"PLMNID", .fresh⟩))))) = cls (pair (pair (.app "aenc" [(pair (σ13 ⟨"supi", .fresh⟩) (σ13 ⟨"R", .fresh⟩)), (σ13 ⟨"pk_HN", .msg⟩)]) (σ13 ⟨"idHN", .msg⟩)) (pair (σ13 ⟨"RSC", .msg⟩) (pair (σ13 ⟨"Nonce1", .msg⟩) (pair (σ13 ⟨"supi_relay", .msg⟩) (σ13 ⟨"PLMNID", .fresh⟩))))) := (parts eq39.symm).2
    have eq41 : cls (pair (σ7 ⟨"RSC", .fresh⟩) (pair (σ7 ⟨"Nonce1", .msg⟩) (pair (σ7 ⟨"supi_relay", .fresh⟩) (σ7 ⟨"PLMNID", .fresh⟩)))) = cls (pair (σ13 ⟨"RSC", .msg⟩) (pair (σ13 ⟨"Nonce1", .msg⟩) (pair (σ13 ⟨"supi_relay", .msg⟩) (σ13 ⟨"PLMNID", .fresh⟩)))) := (parts eq40).2
    have eq42 : cls (pair (σ7 ⟨"Nonce1", .msg⟩) (pair (σ7 ⟨"supi_relay", .fresh⟩) (σ7 ⟨"PLMNID", .fresh⟩))) = cls (pair (σ13 ⟨"Nonce1", .msg⟩) (pair (σ13 ⟨"supi_relay", .msg⟩) (σ13 ⟨"PLMNID", .fresh⟩))) := (parts eq41).2
    have eq43 : cls (pair (σ7 ⟨"supi_relay", .fresh⟩) (σ7 ⟨"PLMNID", .fresh⟩)) = cls (pair (σ13 ⟨"supi_relay", .msg⟩) (σ13 ⟨"PLMNID", .fresh⟩)) := (parts eq42).2
    have eq44 : cls (σ7 ⟨"supi_relay", .fresh⟩) = cls (σ13 ⟨"supi_relay", .msg⟩) := (parts eq43).1
    have field45 := congrArg (fun xs : List Q => xs[9]?) args6
    change some (cls (σ6 ⟨"cid", .fresh⟩)) = some (cls (σ3 ⟨"cid", .fresh⟩)) at field45
    have eq47 : cls (σ6 ⟨"cid", .fresh⟩) = cls (σ3 ⟨"cid", .fresh⟩) := Option.some.inj field45
    have field48 := congrArg (fun xs : List Q => xs[0]?) args7
    change some (cls (σ7 ⟨"cid", .fresh⟩)) = some (cls (σ3 ⟨"cid", .fresh⟩)) at field48
    have eq50 : cls (σ7 ⟨"cid", .fresh⟩) = cls (σ3 ⟨"cid", .fresh⟩) := Option.some.inj field48
    have field51 := congrArg (fun xs : List Q => xs[0]?) args13
    change some (cls (σ13 ⟨"cid", .fresh⟩)) = some (cls (σ7 ⟨"cid", .fresh⟩)) at field51
    have eq53 : cls (σ13 ⟨"cid", .fresh⟩) = cls (σ7 ⟨"cid", .fresh⟩) := Option.some.inj field51
    have eq54 : cls (σ6 ⟨"cid", .fresh⟩) = cls (σ13 ⟨"cid", .fresh⟩) := ((eq47.trans eq50.symm).trans eq53.symm)
    have same6_13 := fire6.sameAllocation fire13 valid (by decide +kernel) eq54 (List.getElem_mem (n := 1) (by change 1 < 4; decide)) (List.getElem_mem (n := 1) (by change 1 < 4; decide))
    have project56 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[2]?.bind (fun (f : GFact FV PV E) => f.args[1]?)) same6_13
    change some (cls (σ6 ⟨"supi_relay", .msg⟩)) = some (cls (σ13 ⟨"supi_relay", .msg⟩)) at project56
    have eq58 : cls (σ6 ⟨"supi_relay", .msg⟩) = cls (σ13 ⟨"supi_relay", .msg⟩) := Option.some.inj project56
    have field59 := congrArg (fun xs : List Q => xs[5]?) args6
    change some (cls (σ6 ⟨"supi_relay", .msg⟩)) = some (cls (σ3 ⟨"supi_relay", .msg⟩)) at field59
    have eq61 : cls (σ6 ⟨"supi_relay", .msg⟩) = cls (σ3 ⟨"supi_relay", .msg⟩) := Option.some.inj field59
    have field62 := congrArg (fun xs : List Q => xs[2]?) args3
    change some (cls (σ3 ⟨"supi_relay", .msg⟩)) = some (cls (σ1 ⟨"supi_relay", .fresh⟩)) at field62
    have eq64 : cls (σ3 ⟨"supi_relay", .msg⟩) = cls (σ1 ⟨"supi_relay", .fresh⟩) := Option.some.inj field62
    have field65 := congrArg (fun xs : List Q => xs[0]?) args1
    change some (cls (σ1 ⟨"supi_relay", .fresh⟩)) = some (cls msg_a) at field65
    have eq67 : cls (σ1 ⟨"supi_relay", .fresh⟩) = cls msg_a := Option.some.inj field65
    have eq68 : cls (σ7 ⟨"supi_relay", .fresh⟩) = cls msg_a := ((((eq44.trans eq58.symm).trans eq61).trans eq64).trans eq67)
    have witness := (fire7.firingAt valid).action sourceTheory.rules[21].actions[14] (List.getElem_mem ..)
    change ex.trace.actionOccursAt ⟨"Running",false,[cls (σ7 ⟨"idHN", .fresh⟩), cls (σ7 ⟨"supi_relay", .fresh⟩), cls (pair (lit "relay") (pair (lit "HN") (pair (lit "RSC") (σ7 ⟨"RSC", .fresh⟩))))]⟩ ((i7+1 : Nat) : Rat) at witness
    have argsEq : [cls (σ7 ⟨"idHN", .fresh⟩), cls (σ7 ⟨"supi_relay", .fresh⟩), cls (pair (lit "relay") (pair (lit "HN") (pair (lit "RSC") (σ7 ⟨"RSC", .fresh⟩))))] = [cls msg_b, cls msg_a, cls (pair (lit "relay") (pair (lit "HN") (pair (lit "RSC") (σ7 ⟨"RSC", .fresh⟩))))] := (congr (congrArg List.cons eq36) (congr (congrArg List.cons eq68) (congr (congrArg List.cons rfl) rfl)))
    rw [argsEq] at witness
    exact ⟨(pair (lit "relay") (pair (lit "HN") (pair (lit "RSC") (σ7 ⟨"RSC", .fresh⟩)))), (sourceTheory.built_term (by intro h; contradiction) fire7.sorted (.app "pair" [(.pub "relay"), (.app "pair" [(.pub "HN"), (.app "pair" [(.pub "RSC"), (.var ⟨"RSC", .fresh⟩)])])]) (by decide +kernel)), ((i7+1 : Nat) : Rat), witness⟩
  · obtain ⟨ep,member,σ2,i2,lt2,fire2,fact2⟩ := fire1.origin valid sourceTheory.rules[23].premises[1] (List.getElem_mem ..)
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
    obtain ⟨ep,member,σ7,i7,lt7,fire7,args7⟩ := sessionTransmission valid broken fire3 sourceTheory.rules[22].premises[1] (List.getElem_mem ..) rfl
      "ProseAuthenticateResponse" (pair (σ3 ⟨"K_NRp", .msg⟩) (pair (σ3 ⟨"Nonce2", .fresh⟩) (pair (σ3 ⟨"UP_PRUKID", .msg⟩) (pair (σ3 ⟨"RAND", .msg⟩) (pair (σ3 ⟨"AUTN", .msg⟩) (pair (σ3 ⟨"P_TID", .msg⟩) (σ3 ⟨"GPI_MAC", .msg⟩))))))) rfl
    change ep ∈ [(sourceTheory.rules[21], sourceTheory.rules[21].conclusions[2])] at member
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨ep,member,σ11,i11,lt11,fire11,args11⟩ := sessionTransmission valid broken fire6 sourceTheory.rules[20].premises[3] (List.getElem_mem ..) rfl
      "relaykeyrequest" (pair (σ6 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ6 ⟨"supi", .fresh⟩) (σ6 ⟨"R", .fresh⟩)), (σ6 ⟨"pk_HN", .msg⟩)]) (σ6 ⟨"idHN", .msg⟩)) (pair (σ6 ⟨"RSC", .msg⟩) (pair (σ6 ⟨"Nonce1", .msg⟩) (σ6 ⟨"PLMNID", .fresh⟩))))) rfl
    change ep ∈ [(sourceTheory.rules[19], sourceTheory.rules[19].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨ep,member,σ13,i13,lt13,fire13,args13⟩ := sessionTransmission valid broken fire7 sourceTheory.rules[21].premises[1] (List.getElem_mem ..) rfl
      "ProseAuthenticateRequest" (pair (pair (.app "aenc" [(pair (σ7 ⟨"supi", .fresh⟩) (σ7 ⟨"R", .fresh⟩)), (.app "pk" [(σ7 ⟨"sk_HN", .fresh⟩)])]) (σ7 ⟨"idHN", .fresh⟩)) (pair (σ7 ⟨"RSC", .fresh⟩) (pair (σ7 ⟨"Nonce1", .msg⟩) (pair (σ7 ⟨"supi_relay", .fresh⟩) (σ7 ⟨"PLMNID", .fresh⟩))))) rfl
    change ep ∈ [(sourceTheory.rules[20], sourceTheory.rules[20].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    have field0 := congrArg (fun xs : List Q => xs[1]?) args7
    change some (cls (σ7 ⟨"idHN", .fresh⟩)) = some (cls (σ3 ⟨"idHN", .msg⟩)) at field0
    have eq2 : cls (σ7 ⟨"idHN", .fresh⟩) = cls (σ3 ⟨"idHN", .msg⟩) := Option.some.inj field0
    have field3 := congrArg (fun xs : List Q => xs[6]?) args6
    change some (cls (σ6 ⟨"idHN", .msg⟩)) = some (cls (σ3 ⟨"idHN", .msg⟩)) at field3
    have eq5 : cls (σ6 ⟨"idHN", .msg⟩) = cls (σ3 ⟨"idHN", .msg⟩) := Option.some.inj field3
    have field6 := congrArg (fun xs : List Q => xs[3]?) args11
    change some (cls (pair (lit "relaykeyrequest") (pair (σ11 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ11 ⟨"supi", .fresh⟩) (σ11 ⟨"R", .fresh⟩)), (σ11 ⟨"pk_HN", .msg⟩)]) (σ11 ⟨"idHN", .fresh⟩)) (pair (σ11 ⟨"RSC", .fresh⟩) (pair (σ11 ⟨"Nonce1", .msg⟩) (σ11 ⟨"PLMNID", .fresh⟩))))))) = some (cls (pair (lit "relaykeyrequest") (pair (σ6 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ6 ⟨"supi", .fresh⟩) (σ6 ⟨"R", .fresh⟩)), (σ6 ⟨"pk_HN", .msg⟩)]) (σ6 ⟨"idHN", .msg⟩)) (pair (σ6 ⟨"RSC", .msg⟩) (pair (σ6 ⟨"Nonce1", .msg⟩) (σ6 ⟨"PLMNID", .fresh⟩))))))) at field6
    have eq8 : cls (pair (lit "relaykeyrequest") (pair (σ11 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ11 ⟨"supi", .fresh⟩) (σ11 ⟨"R", .fresh⟩)), (σ11 ⟨"pk_HN", .msg⟩)]) (σ11 ⟨"idHN", .fresh⟩)) (pair (σ11 ⟨"RSC", .fresh⟩) (pair (σ11 ⟨"Nonce1", .msg⟩) (σ11 ⟨"PLMNID", .fresh⟩)))))) = cls (pair (lit "relaykeyrequest") (pair (σ6 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ6 ⟨"supi", .fresh⟩) (σ6 ⟨"R", .fresh⟩)), (σ6 ⟨"pk_HN", .msg⟩)]) (σ6 ⟨"idHN", .msg⟩)) (pair (σ6 ⟨"RSC", .msg⟩) (pair (σ6 ⟨"Nonce1", .msg⟩) (σ6 ⟨"PLMNID", .fresh⟩)))))) := Option.some.inj field6
    have eq9 : cls (pair (σ6 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ6 ⟨"supi", .fresh⟩) (σ6 ⟨"R", .fresh⟩)), (σ6 ⟨"pk_HN", .msg⟩)]) (σ6 ⟨"idHN", .msg⟩)) (pair (σ6 ⟨"RSC", .msg⟩) (pair (σ6 ⟨"Nonce1", .msg⟩) (σ6 ⟨"PLMNID", .fresh⟩))))) = cls (pair (σ11 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ11 ⟨"supi", .fresh⟩) (σ11 ⟨"R", .fresh⟩)), (σ11 ⟨"pk_HN", .msg⟩)]) (σ11 ⟨"idHN", .fresh⟩)) (pair (σ11 ⟨"RSC", .fresh⟩) (pair (σ11 ⟨"Nonce1", .msg⟩) (σ11 ⟨"PLMNID", .fresh⟩))))) := (parts eq8.symm).2
    have eq10 : cls (pair (pair (.app "aenc" [(pair (σ6 ⟨"supi", .fresh⟩) (σ6 ⟨"R", .fresh⟩)), (σ6 ⟨"pk_HN", .msg⟩)]) (σ6 ⟨"idHN", .msg⟩)) (pair (σ6 ⟨"RSC", .msg⟩) (pair (σ6 ⟨"Nonce1", .msg⟩) (σ6 ⟨"PLMNID", .fresh⟩)))) = cls (pair (pair (.app "aenc" [(pair (σ11 ⟨"supi", .fresh⟩) (σ11 ⟨"R", .fresh⟩)), (σ11 ⟨"pk_HN", .msg⟩)]) (σ11 ⟨"idHN", .fresh⟩)) (pair (σ11 ⟨"RSC", .fresh⟩) (pair (σ11 ⟨"Nonce1", .msg⟩) (σ11 ⟨"PLMNID", .fresh⟩)))) := (parts eq9).2
    have eq11 : cls (pair (.app "aenc" [(pair (σ6 ⟨"supi", .fresh⟩) (σ6 ⟨"R", .fresh⟩)), (σ6 ⟨"pk_HN", .msg⟩)]) (σ6 ⟨"idHN", .msg⟩)) = cls (pair (.app "aenc" [(pair (σ11 ⟨"supi", .fresh⟩) (σ11 ⟨"R", .fresh⟩)), (σ11 ⟨"pk_HN", .msg⟩)]) (σ11 ⟨"idHN", .fresh⟩)) := (parts eq10).1
    have eq12 : cls (σ6 ⟨"idHN", .msg⟩) = cls (σ11 ⟨"idHN", .fresh⟩) := (parts eq11).2
    have field13 := congrArg (fun xs : List Q => xs[0]?) args2
    change some (cls (σ2 ⟨"transactionid", .fresh⟩)) = some (cls (σ1 ⟨"transactionid", .fresh⟩)) at field13
    have eq15 : cls (σ2 ⟨"transactionid", .fresh⟩) = cls (σ1 ⟨"transactionid", .fresh⟩) := Option.some.inj field13
    have field16 := congrArg (fun xs : List Q => xs[0]?) args3
    change some (cls (σ3 ⟨"transactionid", .msg⟩)) = some (cls (σ1 ⟨"transactionid", .fresh⟩)) at field16
    have eq18 : cls (σ3 ⟨"transactionid", .msg⟩) = cls (σ1 ⟨"transactionid", .fresh⟩) := Option.some.inj field16
    have field19 := congrArg (fun xs : List Q => xs[0]?) args6
    change some (cls (σ6 ⟨"transactionid", .msg⟩)) = some (cls (σ3 ⟨"transactionid", .msg⟩)) at field19
    have eq21 : cls (σ6 ⟨"transactionid", .msg⟩) = cls (σ3 ⟨"transactionid", .msg⟩) := Option.some.inj field19
    have field22 := congrArg (fun xs : List Q => xs[0]?) args11
    change some (cls (σ11 ⟨"transactionid", .fresh⟩)) = some (cls (σ6 ⟨"transactionid", .msg⟩)) at field22
    have eq24 : cls (σ11 ⟨"transactionid", .fresh⟩) = cls (σ6 ⟨"transactionid", .msg⟩) := Option.some.inj field22
    have eq25 : cls (σ2 ⟨"transactionid", .fresh⟩) = cls (σ11 ⟨"transactionid", .fresh⟩) := (((eq15.trans eq18.symm).trans eq21.symm).trans eq24.symm)
    have same2_11 := fire2.sameAllocation fire11 valid (by decide +kernel) eq25 (List.getElem_mem (n := 0) (by change 0 < 5; decide)) (List.getElem_mem (n := 0) (by change 0 < 5; decide))
    have project27 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind (fun (f : GFact FV PV E) => f.args[5]?)) same2_11
    change some (cls (σ2 ⟨"idHN", .fresh⟩)) = some (cls (σ11 ⟨"idHN", .fresh⟩)) at project27
    have eq29 : cls (σ2 ⟨"idHN", .fresh⟩) = cls (σ11 ⟨"idHN", .fresh⟩) := Option.some.inj project27
    have field30 := congrArg (fun xs : List Q => xs[5]?) args2
    change some (cls (σ2 ⟨"idHN", .fresh⟩)) = some (cls (σ1 ⟨"idHN", .msg⟩)) at field30
    have eq32 : cls (σ2 ⟨"idHN", .fresh⟩) = cls (σ1 ⟨"idHN", .msg⟩) := Option.some.inj field30
    have field33 := congrArg (fun xs : List Q => xs[1]?) args1
    change some (cls (σ1 ⟨"idHN", .msg⟩)) = some (cls msg_b) at field33
    have eq35 : cls (σ1 ⟨"idHN", .msg⟩) = cls msg_b := Option.some.inj field33
    have eq36 : cls (σ7 ⟨"idHN", .fresh⟩) = cls msg_b := (((((eq2.trans eq5.symm).trans eq12).trans eq29.symm).trans eq32).trans eq35)
    have field37 := congrArg (fun xs : List Q => xs[3]?) args13
    change some (cls (pair (lit "ProseAuthenticateRequest") (pair (pair (.app "aenc" [(pair (σ13 ⟨"supi", .fresh⟩) (σ13 ⟨"R", .fresh⟩)), (σ13 ⟨"pk_HN", .msg⟩)]) (σ13 ⟨"idHN", .msg⟩)) (pair (σ13 ⟨"RSC", .msg⟩) (pair (σ13 ⟨"Nonce1", .msg⟩) (pair (σ13 ⟨"supi_relay", .msg⟩) (σ13 ⟨"PLMNID", .fresh⟩))))))) = some (cls (pair (lit "ProseAuthenticateRequest") (pair (pair (.app "aenc" [(pair (σ7 ⟨"supi", .fresh⟩) (σ7 ⟨"R", .fresh⟩)), (.app "pk" [(σ7 ⟨"sk_HN", .fresh⟩)])]) (σ7 ⟨"idHN", .fresh⟩)) (pair (σ7 ⟨"RSC", .fresh⟩) (pair (σ7 ⟨"Nonce1", .msg⟩) (pair (σ7 ⟨"supi_relay", .fresh⟩) (σ7 ⟨"PLMNID", .fresh⟩))))))) at field37
    have eq39 : cls (pair (lit "ProseAuthenticateRequest") (pair (pair (.app "aenc" [(pair (σ13 ⟨"supi", .fresh⟩) (σ13 ⟨"R", .fresh⟩)), (σ13 ⟨"pk_HN", .msg⟩)]) (σ13 ⟨"idHN", .msg⟩)) (pair (σ13 ⟨"RSC", .msg⟩) (pair (σ13 ⟨"Nonce1", .msg⟩) (pair (σ13 ⟨"supi_relay", .msg⟩) (σ13 ⟨"PLMNID", .fresh⟩)))))) = cls (pair (lit "ProseAuthenticateRequest") (pair (pair (.app "aenc" [(pair (σ7 ⟨"supi", .fresh⟩) (σ7 ⟨"R", .fresh⟩)), (.app "pk" [(σ7 ⟨"sk_HN", .fresh⟩)])]) (σ7 ⟨"idHN", .fresh⟩)) (pair (σ7 ⟨"RSC", .fresh⟩) (pair (σ7 ⟨"Nonce1", .msg⟩) (pair (σ7 ⟨"supi_relay", .fresh⟩) (σ7 ⟨"PLMNID", .fresh⟩)))))) := Option.some.inj field37
    have eq40 : cls (pair (pair (.app "aenc" [(pair (σ7 ⟨"supi", .fresh⟩) (σ7 ⟨"R", .fresh⟩)), (.app "pk" [(σ7 ⟨"sk_HN", .fresh⟩)])]) (σ7 ⟨"idHN", .fresh⟩)) (pair (σ7 ⟨"RSC", .fresh⟩) (pair (σ7 ⟨"Nonce1", .msg⟩) (pair (σ7 ⟨"supi_relay", .fresh⟩) (σ7 ⟨"PLMNID", .fresh⟩))))) = cls (pair (pair (.app "aenc" [(pair (σ13 ⟨"supi", .fresh⟩) (σ13 ⟨"R", .fresh⟩)), (σ13 ⟨"pk_HN", .msg⟩)]) (σ13 ⟨"idHN", .msg⟩)) (pair (σ13 ⟨"RSC", .msg⟩) (pair (σ13 ⟨"Nonce1", .msg⟩) (pair (σ13 ⟨"supi_relay", .msg⟩) (σ13 ⟨"PLMNID", .fresh⟩))))) := (parts eq39.symm).2
    have eq41 : cls (pair (σ7 ⟨"RSC", .fresh⟩) (pair (σ7 ⟨"Nonce1", .msg⟩) (pair (σ7 ⟨"supi_relay", .fresh⟩) (σ7 ⟨"PLMNID", .fresh⟩)))) = cls (pair (σ13 ⟨"RSC", .msg⟩) (pair (σ13 ⟨"Nonce1", .msg⟩) (pair (σ13 ⟨"supi_relay", .msg⟩) (σ13 ⟨"PLMNID", .fresh⟩)))) := (parts eq40).2
    have eq42 : cls (pair (σ7 ⟨"Nonce1", .msg⟩) (pair (σ7 ⟨"supi_relay", .fresh⟩) (σ7 ⟨"PLMNID", .fresh⟩))) = cls (pair (σ13 ⟨"Nonce1", .msg⟩) (pair (σ13 ⟨"supi_relay", .msg⟩) (σ13 ⟨"PLMNID", .fresh⟩))) := (parts eq41).2
    have eq43 : cls (pair (σ7 ⟨"supi_relay", .fresh⟩) (σ7 ⟨"PLMNID", .fresh⟩)) = cls (pair (σ13 ⟨"supi_relay", .msg⟩) (σ13 ⟨"PLMNID", .fresh⟩)) := (parts eq42).2
    have eq44 : cls (σ7 ⟨"supi_relay", .fresh⟩) = cls (σ13 ⟨"supi_relay", .msg⟩) := (parts eq43).1
    have field45 := congrArg (fun xs : List Q => xs[9]?) args6
    change some (cls (σ6 ⟨"cid", .fresh⟩)) = some (cls (σ3 ⟨"cid", .fresh⟩)) at field45
    have eq47 : cls (σ6 ⟨"cid", .fresh⟩) = cls (σ3 ⟨"cid", .fresh⟩) := Option.some.inj field45
    have field48 := congrArg (fun xs : List Q => xs[0]?) args7
    change some (cls (σ7 ⟨"cid", .fresh⟩)) = some (cls (σ3 ⟨"cid", .fresh⟩)) at field48
    have eq50 : cls (σ7 ⟨"cid", .fresh⟩) = cls (σ3 ⟨"cid", .fresh⟩) := Option.some.inj field48
    have field51 := congrArg (fun xs : List Q => xs[0]?) args13
    change some (cls (σ13 ⟨"cid", .fresh⟩)) = some (cls (σ7 ⟨"cid", .fresh⟩)) at field51
    have eq53 : cls (σ13 ⟨"cid", .fresh⟩) = cls (σ7 ⟨"cid", .fresh⟩) := Option.some.inj field51
    have eq54 : cls (σ6 ⟨"cid", .fresh⟩) = cls (σ13 ⟨"cid", .fresh⟩) := ((eq47.trans eq50.symm).trans eq53.symm)
    have same6_13 := fire6.sameAllocation fire13 valid (by decide +kernel) eq54 (List.getElem_mem (n := 1) (by change 1 < 4; decide)) (List.getElem_mem (n := 1) (by change 1 < 4; decide))
    have project56 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[2]?.bind (fun (f : GFact FV PV E) => f.args[1]?)) same6_13
    change some (cls (σ6 ⟨"supi_relay", .msg⟩)) = some (cls (σ13 ⟨"supi_relay", .msg⟩)) at project56
    have eq58 : cls (σ6 ⟨"supi_relay", .msg⟩) = cls (σ13 ⟨"supi_relay", .msg⟩) := Option.some.inj project56
    have field59 := congrArg (fun xs : List Q => xs[5]?) args6
    change some (cls (σ6 ⟨"supi_relay", .msg⟩)) = some (cls (σ3 ⟨"supi_relay", .msg⟩)) at field59
    have eq61 : cls (σ6 ⟨"supi_relay", .msg⟩) = cls (σ3 ⟨"supi_relay", .msg⟩) := Option.some.inj field59
    have field62 := congrArg (fun xs : List Q => xs[2]?) args3
    change some (cls (σ3 ⟨"supi_relay", .msg⟩)) = some (cls (σ1 ⟨"supi_relay", .fresh⟩)) at field62
    have eq64 : cls (σ3 ⟨"supi_relay", .msg⟩) = cls (σ1 ⟨"supi_relay", .fresh⟩) := Option.some.inj field62
    have field65 := congrArg (fun xs : List Q => xs[0]?) args1
    change some (cls (σ1 ⟨"supi_relay", .fresh⟩)) = some (cls msg_a) at field65
    have eq67 : cls (σ1 ⟨"supi_relay", .fresh⟩) = cls msg_a := Option.some.inj field65
    have eq68 : cls (σ7 ⟨"supi_relay", .fresh⟩) = cls msg_a := ((((eq44.trans eq58.symm).trans eq61).trans eq64).trans eq67)
    have witness := (fire7.firingAt valid).action sourceTheory.rules[21].actions[14] (List.getElem_mem ..)
    change ex.trace.actionOccursAt ⟨"Running",false,[cls (σ7 ⟨"idHN", .fresh⟩), cls (σ7 ⟨"supi_relay", .fresh⟩), cls (pair (lit "relay") (pair (lit "HN") (pair (lit "RSC") (σ7 ⟨"RSC", .fresh⟩))))]⟩ ((i7+1 : Nat) : Rat) at witness
    have argsEq : [cls (σ7 ⟨"idHN", .fresh⟩), cls (σ7 ⟨"supi_relay", .fresh⟩), cls (pair (lit "relay") (pair (lit "HN") (pair (lit "RSC") (σ7 ⟨"RSC", .fresh⟩))))] = [cls msg_b, cls msg_a, cls (pair (lit "relay") (pair (lit "HN") (pair (lit "RSC") (σ7 ⟨"RSC", .fresh⟩))))] := (congr (congrArg List.cons eq36) (congr (congrArg List.cons eq68) (congr (congrArg List.cons rfl) rfl)))
    rw [argsEq] at witness
    exact ⟨(pair (lit "relay") (pair (lit "HN") (pair (lit "RSC") (σ7 ⟨"RSC", .fresh⟩)))), (sourceTheory.built_term (by intro h; contradiction) fire7.sorted (.app "pair" [(.pub "relay"), (.app "pair" [(.pub "HN"), (.app "pair" [(.pub "RSC"), (.var ⟨"RSC", .fresh⟩)])])]) (by decide +kernel)), ((i7+1 : Nat) : Rat), witness⟩
  · obtain ⟨ep,member,σ2,i2,lt2,fire2,fact2⟩ := fire1.origin valid sourceTheory.rules[23].premises[1] (List.getElem_mem ..)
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
    obtain ⟨ep,member,σ7,i7,lt7,fire7,args7⟩ := sessionTransmission valid broken fire3 sourceTheory.rules[22].premises[1] (List.getElem_mem ..) rfl
      "ProseAuthenticateResponse" (pair (σ3 ⟨"K_NRp", .msg⟩) (pair (σ3 ⟨"Nonce2", .fresh⟩) (pair (σ3 ⟨"UP_PRUKID", .msg⟩) (pair (σ3 ⟨"RAND", .msg⟩) (pair (σ3 ⟨"AUTN", .msg⟩) (pair (σ3 ⟨"P_TID", .msg⟩) (σ3 ⟨"GPI_MAC", .msg⟩))))))) rfl
    change ep ∈ [(sourceTheory.rules[21], sourceTheory.rules[21].conclusions[2])] at member
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨ep,member,σ11,i11,lt11,fire11,args11⟩ := sessionTransmission valid broken fire6 sourceTheory.rules[20].premises[3] (List.getElem_mem ..) rfl
      "relaykeyrequest" (pair (σ6 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ6 ⟨"supi", .fresh⟩) (σ6 ⟨"R", .fresh⟩)), (σ6 ⟨"pk_HN", .msg⟩)]) (σ6 ⟨"idHN", .msg⟩)) (pair (σ6 ⟨"RSC", .msg⟩) (pair (σ6 ⟨"Nonce1", .msg⟩) (σ6 ⟨"PLMNID", .fresh⟩))))) rfl
    change ep ∈ [(sourceTheory.rules[19], sourceTheory.rules[19].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨ep,member,σ13,i13,lt13,fire13,args13⟩ := sessionTransmission valid broken fire7 sourceTheory.rules[21].premises[1] (List.getElem_mem ..) rfl
      "ProseAuthenticateRequest" (pair (pair (.app "aenc" [(pair (σ7 ⟨"supi", .fresh⟩) (σ7 ⟨"R", .fresh⟩)), (.app "pk" [(σ7 ⟨"sk_HN", .fresh⟩)])]) (σ7 ⟨"idHN", .fresh⟩)) (pair (σ7 ⟨"RSC", .fresh⟩) (pair (σ7 ⟨"Nonce1", .msg⟩) (pair (σ7 ⟨"supi_relay", .fresh⟩) (σ7 ⟨"PLMNID", .fresh⟩))))) rfl
    change ep ∈ [(sourceTheory.rules[20], sourceTheory.rules[20].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    have field0 := congrArg (fun xs : List Q => xs[1]?) args7
    change some (cls (σ7 ⟨"idHN", .fresh⟩)) = some (cls (σ3 ⟨"idHN", .msg⟩)) at field0
    have eq2 : cls (σ7 ⟨"idHN", .fresh⟩) = cls (σ3 ⟨"idHN", .msg⟩) := Option.some.inj field0
    have field3 := congrArg (fun xs : List Q => xs[6]?) args6
    change some (cls (σ6 ⟨"idHN", .msg⟩)) = some (cls (σ3 ⟨"idHN", .msg⟩)) at field3
    have eq5 : cls (σ6 ⟨"idHN", .msg⟩) = cls (σ3 ⟨"idHN", .msg⟩) := Option.some.inj field3
    have field6 := congrArg (fun xs : List Q => xs[3]?) args11
    change some (cls (pair (lit "relaykeyrequest") (pair (σ11 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ11 ⟨"supi", .fresh⟩) (σ11 ⟨"R", .fresh⟩)), (σ11 ⟨"pk_HN", .msg⟩)]) (σ11 ⟨"idHN", .fresh⟩)) (pair (σ11 ⟨"RSC", .fresh⟩) (pair (σ11 ⟨"Nonce1", .msg⟩) (σ11 ⟨"PLMNID", .fresh⟩))))))) = some (cls (pair (lit "relaykeyrequest") (pair (σ6 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ6 ⟨"supi", .fresh⟩) (σ6 ⟨"R", .fresh⟩)), (σ6 ⟨"pk_HN", .msg⟩)]) (σ6 ⟨"idHN", .msg⟩)) (pair (σ6 ⟨"RSC", .msg⟩) (pair (σ6 ⟨"Nonce1", .msg⟩) (σ6 ⟨"PLMNID", .fresh⟩))))))) at field6
    have eq8 : cls (pair (lit "relaykeyrequest") (pair (σ11 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ11 ⟨"supi", .fresh⟩) (σ11 ⟨"R", .fresh⟩)), (σ11 ⟨"pk_HN", .msg⟩)]) (σ11 ⟨"idHN", .fresh⟩)) (pair (σ11 ⟨"RSC", .fresh⟩) (pair (σ11 ⟨"Nonce1", .msg⟩) (σ11 ⟨"PLMNID", .fresh⟩)))))) = cls (pair (lit "relaykeyrequest") (pair (σ6 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ6 ⟨"supi", .fresh⟩) (σ6 ⟨"R", .fresh⟩)), (σ6 ⟨"pk_HN", .msg⟩)]) (σ6 ⟨"idHN", .msg⟩)) (pair (σ6 ⟨"RSC", .msg⟩) (pair (σ6 ⟨"Nonce1", .msg⟩) (σ6 ⟨"PLMNID", .fresh⟩)))))) := Option.some.inj field6
    have eq9 : cls (pair (σ6 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ6 ⟨"supi", .fresh⟩) (σ6 ⟨"R", .fresh⟩)), (σ6 ⟨"pk_HN", .msg⟩)]) (σ6 ⟨"idHN", .msg⟩)) (pair (σ6 ⟨"RSC", .msg⟩) (pair (σ6 ⟨"Nonce1", .msg⟩) (σ6 ⟨"PLMNID", .fresh⟩))))) = cls (pair (σ11 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ11 ⟨"supi", .fresh⟩) (σ11 ⟨"R", .fresh⟩)), (σ11 ⟨"pk_HN", .msg⟩)]) (σ11 ⟨"idHN", .fresh⟩)) (pair (σ11 ⟨"RSC", .fresh⟩) (pair (σ11 ⟨"Nonce1", .msg⟩) (σ11 ⟨"PLMNID", .fresh⟩))))) := (parts eq8.symm).2
    have eq10 : cls (pair (pair (.app "aenc" [(pair (σ6 ⟨"supi", .fresh⟩) (σ6 ⟨"R", .fresh⟩)), (σ6 ⟨"pk_HN", .msg⟩)]) (σ6 ⟨"idHN", .msg⟩)) (pair (σ6 ⟨"RSC", .msg⟩) (pair (σ6 ⟨"Nonce1", .msg⟩) (σ6 ⟨"PLMNID", .fresh⟩)))) = cls (pair (pair (.app "aenc" [(pair (σ11 ⟨"supi", .fresh⟩) (σ11 ⟨"R", .fresh⟩)), (σ11 ⟨"pk_HN", .msg⟩)]) (σ11 ⟨"idHN", .fresh⟩)) (pair (σ11 ⟨"RSC", .fresh⟩) (pair (σ11 ⟨"Nonce1", .msg⟩) (σ11 ⟨"PLMNID", .fresh⟩)))) := (parts eq9).2
    have eq11 : cls (pair (.app "aenc" [(pair (σ6 ⟨"supi", .fresh⟩) (σ6 ⟨"R", .fresh⟩)), (σ6 ⟨"pk_HN", .msg⟩)]) (σ6 ⟨"idHN", .msg⟩)) = cls (pair (.app "aenc" [(pair (σ11 ⟨"supi", .fresh⟩) (σ11 ⟨"R", .fresh⟩)), (σ11 ⟨"pk_HN", .msg⟩)]) (σ11 ⟨"idHN", .fresh⟩)) := (parts eq10).1
    have eq12 : cls (σ6 ⟨"idHN", .msg⟩) = cls (σ11 ⟨"idHN", .fresh⟩) := (parts eq11).2
    have field13 := congrArg (fun xs : List Q => xs[0]?) args2
    change some (cls (σ2 ⟨"transactionid", .fresh⟩)) = some (cls (σ1 ⟨"transactionid", .fresh⟩)) at field13
    have eq15 : cls (σ2 ⟨"transactionid", .fresh⟩) = cls (σ1 ⟨"transactionid", .fresh⟩) := Option.some.inj field13
    have field16 := congrArg (fun xs : List Q => xs[0]?) args3
    change some (cls (σ3 ⟨"transactionid", .msg⟩)) = some (cls (σ1 ⟨"transactionid", .fresh⟩)) at field16
    have eq18 : cls (σ3 ⟨"transactionid", .msg⟩) = cls (σ1 ⟨"transactionid", .fresh⟩) := Option.some.inj field16
    have field19 := congrArg (fun xs : List Q => xs[0]?) args6
    change some (cls (σ6 ⟨"transactionid", .msg⟩)) = some (cls (σ3 ⟨"transactionid", .msg⟩)) at field19
    have eq21 : cls (σ6 ⟨"transactionid", .msg⟩) = cls (σ3 ⟨"transactionid", .msg⟩) := Option.some.inj field19
    have field22 := congrArg (fun xs : List Q => xs[0]?) args11
    change some (cls (σ11 ⟨"transactionid", .fresh⟩)) = some (cls (σ6 ⟨"transactionid", .msg⟩)) at field22
    have eq24 : cls (σ11 ⟨"transactionid", .fresh⟩) = cls (σ6 ⟨"transactionid", .msg⟩) := Option.some.inj field22
    have eq25 : cls (σ2 ⟨"transactionid", .fresh⟩) = cls (σ11 ⟨"transactionid", .fresh⟩) := (((eq15.trans eq18.symm).trans eq21.symm).trans eq24.symm)
    have same2_11 := fire2.sameAllocation fire11 valid (by decide +kernel) eq25 (List.getElem_mem (n := 0) (by change 0 < 5; decide)) (List.getElem_mem (n := 0) (by change 0 < 5; decide))
    have project27 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind (fun (f : GFact FV PV E) => f.args[5]?)) same2_11
    change some (cls (σ2 ⟨"idHN", .fresh⟩)) = some (cls (σ11 ⟨"idHN", .fresh⟩)) at project27
    have eq29 : cls (σ2 ⟨"idHN", .fresh⟩) = cls (σ11 ⟨"idHN", .fresh⟩) := Option.some.inj project27
    have field30 := congrArg (fun xs : List Q => xs[5]?) args2
    change some (cls (σ2 ⟨"idHN", .fresh⟩)) = some (cls (σ1 ⟨"idHN", .msg⟩)) at field30
    have eq32 : cls (σ2 ⟨"idHN", .fresh⟩) = cls (σ1 ⟨"idHN", .msg⟩) := Option.some.inj field30
    have field33 := congrArg (fun xs : List Q => xs[1]?) args1
    change some (cls (σ1 ⟨"idHN", .msg⟩)) = some (cls msg_b) at field33
    have eq35 : cls (σ1 ⟨"idHN", .msg⟩) = cls msg_b := Option.some.inj field33
    have eq36 : cls (σ7 ⟨"idHN", .fresh⟩) = cls msg_b := (((((eq2.trans eq5.symm).trans eq12).trans eq29.symm).trans eq32).trans eq35)
    have field37 := congrArg (fun xs : List Q => xs[3]?) args13
    change some (cls (pair (lit "ProseAuthenticateRequest") (pair (pair (.app "aenc" [(pair (σ13 ⟨"supi", .fresh⟩) (σ13 ⟨"R", .fresh⟩)), (σ13 ⟨"pk_HN", .msg⟩)]) (σ13 ⟨"idHN", .msg⟩)) (pair (σ13 ⟨"RSC", .msg⟩) (pair (σ13 ⟨"Nonce1", .msg⟩) (pair (σ13 ⟨"supi_relay", .msg⟩) (σ13 ⟨"PLMNID", .fresh⟩))))))) = some (cls (pair (lit "ProseAuthenticateRequest") (pair (pair (.app "aenc" [(pair (σ7 ⟨"supi", .fresh⟩) (σ7 ⟨"R", .fresh⟩)), (.app "pk" [(σ7 ⟨"sk_HN", .fresh⟩)])]) (σ7 ⟨"idHN", .fresh⟩)) (pair (σ7 ⟨"RSC", .fresh⟩) (pair (σ7 ⟨"Nonce1", .msg⟩) (pair (σ7 ⟨"supi_relay", .fresh⟩) (σ7 ⟨"PLMNID", .fresh⟩))))))) at field37
    have eq39 : cls (pair (lit "ProseAuthenticateRequest") (pair (pair (.app "aenc" [(pair (σ13 ⟨"supi", .fresh⟩) (σ13 ⟨"R", .fresh⟩)), (σ13 ⟨"pk_HN", .msg⟩)]) (σ13 ⟨"idHN", .msg⟩)) (pair (σ13 ⟨"RSC", .msg⟩) (pair (σ13 ⟨"Nonce1", .msg⟩) (pair (σ13 ⟨"supi_relay", .msg⟩) (σ13 ⟨"PLMNID", .fresh⟩)))))) = cls (pair (lit "ProseAuthenticateRequest") (pair (pair (.app "aenc" [(pair (σ7 ⟨"supi", .fresh⟩) (σ7 ⟨"R", .fresh⟩)), (.app "pk" [(σ7 ⟨"sk_HN", .fresh⟩)])]) (σ7 ⟨"idHN", .fresh⟩)) (pair (σ7 ⟨"RSC", .fresh⟩) (pair (σ7 ⟨"Nonce1", .msg⟩) (pair (σ7 ⟨"supi_relay", .fresh⟩) (σ7 ⟨"PLMNID", .fresh⟩)))))) := Option.some.inj field37
    have eq40 : cls (pair (pair (.app "aenc" [(pair (σ7 ⟨"supi", .fresh⟩) (σ7 ⟨"R", .fresh⟩)), (.app "pk" [(σ7 ⟨"sk_HN", .fresh⟩)])]) (σ7 ⟨"idHN", .fresh⟩)) (pair (σ7 ⟨"RSC", .fresh⟩) (pair (σ7 ⟨"Nonce1", .msg⟩) (pair (σ7 ⟨"supi_relay", .fresh⟩) (σ7 ⟨"PLMNID", .fresh⟩))))) = cls (pair (pair (.app "aenc" [(pair (σ13 ⟨"supi", .fresh⟩) (σ13 ⟨"R", .fresh⟩)), (σ13 ⟨"pk_HN", .msg⟩)]) (σ13 ⟨"idHN", .msg⟩)) (pair (σ13 ⟨"RSC", .msg⟩) (pair (σ13 ⟨"Nonce1", .msg⟩) (pair (σ13 ⟨"supi_relay", .msg⟩) (σ13 ⟨"PLMNID", .fresh⟩))))) := (parts eq39.symm).2
    have eq41 : cls (pair (σ7 ⟨"RSC", .fresh⟩) (pair (σ7 ⟨"Nonce1", .msg⟩) (pair (σ7 ⟨"supi_relay", .fresh⟩) (σ7 ⟨"PLMNID", .fresh⟩)))) = cls (pair (σ13 ⟨"RSC", .msg⟩) (pair (σ13 ⟨"Nonce1", .msg⟩) (pair (σ13 ⟨"supi_relay", .msg⟩) (σ13 ⟨"PLMNID", .fresh⟩)))) := (parts eq40).2
    have eq42 : cls (pair (σ7 ⟨"Nonce1", .msg⟩) (pair (σ7 ⟨"supi_relay", .fresh⟩) (σ7 ⟨"PLMNID", .fresh⟩))) = cls (pair (σ13 ⟨"Nonce1", .msg⟩) (pair (σ13 ⟨"supi_relay", .msg⟩) (σ13 ⟨"PLMNID", .fresh⟩))) := (parts eq41).2
    have eq43 : cls (pair (σ7 ⟨"supi_relay", .fresh⟩) (σ7 ⟨"PLMNID", .fresh⟩)) = cls (pair (σ13 ⟨"supi_relay", .msg⟩) (σ13 ⟨"PLMNID", .fresh⟩)) := (parts eq42).2
    have eq44 : cls (σ7 ⟨"supi_relay", .fresh⟩) = cls (σ13 ⟨"supi_relay", .msg⟩) := (parts eq43).1
    have field45 := congrArg (fun xs : List Q => xs[9]?) args6
    change some (cls (σ6 ⟨"cid", .fresh⟩)) = some (cls (σ3 ⟨"cid", .fresh⟩)) at field45
    have eq47 : cls (σ6 ⟨"cid", .fresh⟩) = cls (σ3 ⟨"cid", .fresh⟩) := Option.some.inj field45
    have field48 := congrArg (fun xs : List Q => xs[0]?) args7
    change some (cls (σ7 ⟨"cid", .fresh⟩)) = some (cls (σ3 ⟨"cid", .fresh⟩)) at field48
    have eq50 : cls (σ7 ⟨"cid", .fresh⟩) = cls (σ3 ⟨"cid", .fresh⟩) := Option.some.inj field48
    have field51 := congrArg (fun xs : List Q => xs[0]?) args13
    change some (cls (σ13 ⟨"cid", .fresh⟩)) = some (cls (σ7 ⟨"cid", .fresh⟩)) at field51
    have eq53 : cls (σ13 ⟨"cid", .fresh⟩) = cls (σ7 ⟨"cid", .fresh⟩) := Option.some.inj field51
    have eq54 : cls (σ6 ⟨"cid", .fresh⟩) = cls (σ13 ⟨"cid", .fresh⟩) := ((eq47.trans eq50.symm).trans eq53.symm)
    have same6_13 := fire6.sameAllocation fire13 valid (by decide +kernel) eq54 (List.getElem_mem (n := 1) (by change 1 < 4; decide)) (List.getElem_mem (n := 1) (by change 1 < 4; decide))
    have project56 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[2]?.bind (fun (f : GFact FV PV E) => f.args[1]?)) same6_13
    change some (cls (σ6 ⟨"supi_relay", .msg⟩)) = some (cls (σ13 ⟨"supi_relay", .msg⟩)) at project56
    have eq58 : cls (σ6 ⟨"supi_relay", .msg⟩) = cls (σ13 ⟨"supi_relay", .msg⟩) := Option.some.inj project56
    have field59 := congrArg (fun xs : List Q => xs[5]?) args6
    change some (cls (σ6 ⟨"supi_relay", .msg⟩)) = some (cls (σ3 ⟨"supi_relay", .msg⟩)) at field59
    have eq61 : cls (σ6 ⟨"supi_relay", .msg⟩) = cls (σ3 ⟨"supi_relay", .msg⟩) := Option.some.inj field59
    have field62 := congrArg (fun xs : List Q => xs[2]?) args3
    change some (cls (σ3 ⟨"supi_relay", .msg⟩)) = some (cls (σ1 ⟨"supi_relay", .fresh⟩)) at field62
    have eq64 : cls (σ3 ⟨"supi_relay", .msg⟩) = cls (σ1 ⟨"supi_relay", .fresh⟩) := Option.some.inj field62
    have field65 := congrArg (fun xs : List Q => xs[0]?) args1
    change some (cls (σ1 ⟨"supi_relay", .fresh⟩)) = some (cls msg_a) at field65
    have eq67 : cls (σ1 ⟨"supi_relay", .fresh⟩) = cls msg_a := Option.some.inj field65
    have eq68 : cls (σ7 ⟨"supi_relay", .fresh⟩) = cls msg_a := ((((eq44.trans eq58.symm).trans eq61).trans eq64).trans eq67)
    have witness := (fire7.firingAt valid).action sourceTheory.rules[21].actions[14] (List.getElem_mem ..)
    change ex.trace.actionOccursAt ⟨"Running",false,[cls (σ7 ⟨"idHN", .fresh⟩), cls (σ7 ⟨"supi_relay", .fresh⟩), cls (pair (lit "relay") (pair (lit "HN") (pair (lit "RSC") (σ7 ⟨"RSC", .fresh⟩))))]⟩ ((i7+1 : Nat) : Rat) at witness
    have argsEq : [cls (σ7 ⟨"idHN", .fresh⟩), cls (σ7 ⟨"supi_relay", .fresh⟩), cls (pair (lit "relay") (pair (lit "HN") (pair (lit "RSC") (σ7 ⟨"RSC", .fresh⟩))))] = [cls msg_b, cls msg_a, cls (pair (lit "relay") (pair (lit "HN") (pair (lit "RSC") (σ7 ⟨"RSC", .fresh⟩))))] := (congr (congrArg List.cons eq36) (congr (congrArg List.cons eq68) (congr (congrArg List.cons rfl) rfl)))
    rw [argsEq] at witness
    exact ⟨(pair (lit "relay") (pair (lit "HN") (pair (lit "RSC") (σ7 ⟨"RSC", .fresh⟩)))), (sourceTheory.built_term (by intro h; contradiction) fire7.sorted (.app "pair" [(.pub "relay"), (.app "pair" [(.pub "HN"), (.app "pair" [(.pub "RSC"), (.var ⟨"RSC", .fresh⟩)])])]) (by decide +kernel)), ((i7+1 : Nat) : Rat), witness⟩

#tamarin_check_axioms proof
end UP_5G_Prose_authentication_protocol.weakagreement_relay_HN_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
