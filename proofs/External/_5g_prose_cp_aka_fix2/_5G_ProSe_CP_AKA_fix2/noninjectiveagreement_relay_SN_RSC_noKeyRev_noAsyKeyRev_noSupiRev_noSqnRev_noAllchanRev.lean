import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.SessionPaths

namespace CP_5G_Prose_authentication_protocol.noninjectiveagreement_relay_SN_RSC_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
open Tamarin.Semantics TupleTags CP_5G_Prose_authentication_protocol.Path

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : CP_5G_Prose_authentication_protocol.noninjectiveagreement_relay_SN_RSC_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev := by
  intro tr adm θ _ msg_a hmsg_a msg_b hmsg_b msg_t hmsg_t time_i seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases broken : Revealed ex.trace
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (broken))))))
  apply Or.inl
  obtain ⟨ep,he,σ1,i1,fire1,tm1,args1⟩ := Execution.firedTagged valid signature seen
    [⟨2, [.left], "relay"⟩, ⟨2, [.right, .left], "SN"⟩, ⟨2, [.right, .right, .left], "RSC"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl
      · change some (field [.left] (cls (pair (lit "relay") (pair (lit "SN") (pair (lit "RSC") msg_t))))) = some (cls (lit "relay"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .left] (cls (pair (lit "relay") (pair (lit "SN") (pair (lit "RSC") msg_t))))) = some (cls (lit "SN"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .right, .left] (cls (pair (lit "relay") (pair (lit "SN") (pair (lit "RSC") msg_t))))) = some (cls (lit "RSC"))
        simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[35], sourceTheory.rules[35].actions[11])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  obtain ⟨ep,member,σ2,i2,lt2,fire2,fact2⟩ := fire1.origin valid sourceTheory.rules[35].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[32], sourceTheory.rules[32].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  obtain ⟨ep,member,σ3,i3,lt3,fire3,fact3⟩ := fire2.origin valid sourceTheory.rules[32].premises[1] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[26], sourceTheory.rules[26].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args3 := congrArg (fun f : GFact FV PV E => f.args) fact3
  obtain ⟨ep,member,σ4,i4,lt4,fire4,args4⟩ := sessionTransmission valid broken fire2 sourceTheory.rules[32].premises[2] (List.getElem_mem ..) rfl
    "relaykeyresponse" (pair (σ2 ⟨"CP_PRUKID", .msg⟩) (pair (σ2 ⟨"K_NRprose", .msg⟩) (σ2 ⟨"Nonce2", .fresh⟩))) rfl
  change ep ∈ [(sourceTheory.rules[31], sourceTheory.rules[31].conclusions[1])] at member
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨ep,member,σ5,i5,lt5,fire5,fact5⟩ := fire3.origin valid sourceTheory.rules[26].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[23], sourceTheory.rules[23].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args5 := congrArg (fun f : GFact FV PV E => f.args) fact5
  obtain ⟨ep,member,σ6,i6,lt6,fire6,fact6⟩ := fire4.origin valid sourceTheory.rules[31].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[28], sourceTheory.rules[28].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args6 := congrArg (fun f : GFact FV PV E => f.args) fact6
  obtain ⟨ep,member,σ8,i8,lt8,fire8,fact8⟩ := fire5.origin valid sourceTheory.rules[23].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[19], sourceTheory.rules[19].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args8 := congrArg (fun f : GFact FV PV E => f.args) fact8
  obtain ⟨ep,member,σ10,i10,lt10,fire10,fact10⟩ := fire6.origin valid sourceTheory.rules[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[22], sourceTheory.rules[22].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args10 := congrArg (fun f : GFact FV PV E => f.args) fact10
  obtain ⟨ep,member,σ18,i18,lt18,fire18,fact18⟩ := fire10.origin valid sourceTheory.rules[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[20], sourceTheory.rules[20].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args18 := congrArg (fun f : GFact FV PV E => f.args) fact18
  obtain ⟨ep,member,σ37,i37,lt37,fire37,args37⟩ := sessionTransmission valid broken fire18 sourceTheory.rules[20].premises[3] (List.getElem_mem ..) rfl
    "relaykeyrequest" (pair (σ18 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ18 ⟨"supi", .fresh⟩) (σ18 ⟨"R", .fresh⟩)), (σ18 ⟨"pk_HN", .msg⟩)]) (σ18 ⟨"idHN", .fresh⟩)) (pair (σ18 ⟨"RSC", .msg⟩) (σ18 ⟨"Nonce1", .msg⟩)))) rfl
  change ep ∈ [(sourceTheory.rules[19], sourceTheory.rules[19].conclusions[1])] at member
  obtain rfl := List.mem_singleton.mp member
  have field0 := congrArg (fun xs : List Q => xs[1]?) args6
  change some (cls (σ6 ⟨"idSN", .fresh⟩)) = some (cls (σ4 ⟨"idSN", .fresh⟩)) at field0
  have eq2 : cls (σ6 ⟨"idSN", .fresh⟩) = cls (σ4 ⟨"idSN", .fresh⟩) := Option.some.inj field0
  have field3 := congrArg (fun xs : List Q => xs[1]?) args4
  change some (cls (σ4 ⟨"idSN", .fresh⟩)) = some (cls (σ2 ⟨"idSN", .fresh⟩)) at field3
  have eq5 : cls (σ4 ⟨"idSN", .fresh⟩) = cls (σ2 ⟨"idSN", .fresh⟩) := Option.some.inj field3
  have field6 := congrArg (fun xs : List Q => xs[4]?) args2
  change some (cls (σ2 ⟨"idSN", .fresh⟩)) = some (cls (σ1 ⟨"idSN", .fresh⟩)) at field6
  have eq8 : cls (σ2 ⟨"idSN", .fresh⟩) = cls (σ1 ⟨"idSN", .fresh⟩) := Option.some.inj field6
  have field9 := congrArg (fun xs : List Q => xs[1]?) args1
  change some (cls (σ1 ⟨"idSN", .fresh⟩)) = some (cls msg_b) at field9
  have eq11 : cls (σ1 ⟨"idSN", .fresh⟩) = cls msg_b := Option.some.inj field9
  have eq12 : cls (σ6 ⟨"idSN", .fresh⟩) = cls msg_b := (((eq2.trans eq5).trans eq8).trans eq11)
  have field13 := congrArg (fun xs : List Q => xs[3]?) args6
  change some (cls (σ6 ⟨"supi_relay", .msg⟩)) = some (cls (σ4 ⟨"supi_relay", .msg⟩)) at field13
  have eq15 : cls (σ6 ⟨"supi_relay", .msg⟩) = cls (σ4 ⟨"supi_relay", .msg⟩) := Option.some.inj field13
  have field16 := congrArg (fun xs : List Q => xs[2]?) args4
  change some (cls (σ4 ⟨"supi_relay", .msg⟩)) = some (cls (σ2 ⟨"supi_relay", .fresh⟩)) at field16
  have eq18 : cls (σ4 ⟨"supi_relay", .msg⟩) = cls (σ2 ⟨"supi_relay", .fresh⟩) := Option.some.inj field16
  have field19 := congrArg (fun xs : List Q => xs[6]?) args2
  change some (cls (σ2 ⟨"supi_relay", .fresh⟩)) = some (cls (σ1 ⟨"supi_relay", .fresh⟩)) at field19
  have eq21 : cls (σ2 ⟨"supi_relay", .fresh⟩) = cls (σ1 ⟨"supi_relay", .fresh⟩) := Option.some.inj field19
  have field22 := congrArg (fun xs : List Q => xs[0]?) args1
  change some (cls (σ1 ⟨"supi_relay", .fresh⟩)) = some (cls msg_a) at field22
  have eq24 : cls (σ1 ⟨"supi_relay", .fresh⟩) = cls msg_a := Option.some.inj field22
  have eq25 : cls (σ6 ⟨"supi_relay", .msg⟩) = cls msg_a := (((eq15.trans eq18).trans eq21).trans eq24)
  have field26 := congrArg (fun xs : List Q => xs[2]?) args1
  change some (cls (pair (lit "relay") (pair (lit "SN") (pair (lit "RSC") (σ1 ⟨"RSC", .fresh⟩))))) = some (cls (pair (lit "relay") (pair (lit "SN") (pair (lit "RSC") msg_t)))) at field26
  have eq28 : cls (pair (lit "relay") (pair (lit "SN") (pair (lit "RSC") (σ1 ⟨"RSC", .fresh⟩)))) = cls (pair (lit "relay") (pair (lit "SN") (pair (lit "RSC") msg_t))) := Option.some.inj field26
  have eq29 : cls (pair (lit "SN") (pair (lit "RSC") msg_t)) = cls (pair (lit "SN") (pair (lit "RSC") (σ1 ⟨"RSC", .fresh⟩))) := (parts eq28.symm).2
  have eq30 : cls (pair (lit "RSC") msg_t) = cls (pair (lit "RSC") (σ1 ⟨"RSC", .fresh⟩)) := (parts eq29).2
  have eq31 : cls msg_t = cls (σ1 ⟨"RSC", .fresh⟩) := (parts eq30).2
  have field32 := congrArg (fun xs : List Q => xs[7]?) args2
  change some (cls (σ2 ⟨"RSC", .fresh⟩)) = some (cls (σ1 ⟨"RSC", .fresh⟩)) at field32
  have eq34 : cls (σ2 ⟨"RSC", .fresh⟩) = cls (σ1 ⟨"RSC", .fresh⟩) := Option.some.inj field32
  have field35 := congrArg (fun xs : List Q => xs[7]?) args3
  change some (cls (σ3 ⟨"RSC", .fresh⟩)) = some (cls (σ2 ⟨"RSC", .fresh⟩)) at field35
  have eq37 : cls (σ3 ⟨"RSC", .fresh⟩) = cls (σ2 ⟨"RSC", .fresh⟩) := Option.some.inj field35
  have field38 := congrArg (fun xs : List Q => xs[7]?) args5
  change some (cls (σ5 ⟨"RSC", .fresh⟩)) = some (cls (σ3 ⟨"RSC", .fresh⟩)) at field38
  have eq40 : cls (σ5 ⟨"RSC", .fresh⟩) = cls (σ3 ⟨"RSC", .fresh⟩) := Option.some.inj field38
  have field41 := congrArg (fun xs : List Q => xs[7]?) args8
  change some (cls (σ8 ⟨"RSC", .fresh⟩)) = some (cls (σ5 ⟨"RSC", .fresh⟩)) at field41
  have eq43 : cls (σ8 ⟨"RSC", .fresh⟩) = cls (σ5 ⟨"RSC", .fresh⟩) := Option.some.inj field41
  have field44 := congrArg (fun xs : List Q => xs[0]?) args8
  change some (cls (σ8 ⟨"transactionid", .fresh⟩)) = some (cls (σ5 ⟨"transactionid", .fresh⟩)) at field44
  have eq46 : cls (σ8 ⟨"transactionid", .fresh⟩) = cls (σ5 ⟨"transactionid", .fresh⟩) := Option.some.inj field44
  have field47 := congrArg (fun xs : List Q => xs[0]?) args5
  change some (cls (σ5 ⟨"transactionid", .fresh⟩)) = some (cls (σ3 ⟨"transactionid", .fresh⟩)) at field47
  have eq49 : cls (σ5 ⟨"transactionid", .fresh⟩) = cls (σ3 ⟨"transactionid", .fresh⟩) := Option.some.inj field47
  have field50 := congrArg (fun xs : List Q => xs[0]?) args3
  change some (cls (σ3 ⟨"transactionid", .fresh⟩)) = some (cls (σ2 ⟨"transactionid", .fresh⟩)) at field50
  have eq52 : cls (σ3 ⟨"transactionid", .fresh⟩) = cls (σ2 ⟨"transactionid", .fresh⟩) := Option.some.inj field50
  have field53 := congrArg (fun xs : List Q => xs[0]?) args4
  change some (cls (σ4 ⟨"transactionid", .msg⟩)) = some (cls (σ2 ⟨"transactionid", .fresh⟩)) at field53
  have eq55 : cls (σ4 ⟨"transactionid", .msg⟩) = cls (σ2 ⟨"transactionid", .fresh⟩) := Option.some.inj field53
  have field56 := congrArg (fun xs : List Q => xs[0]?) args6
  change some (cls (σ6 ⟨"transactionid", .msg⟩)) = some (cls (σ4 ⟨"transactionid", .msg⟩)) at field56
  have eq58 : cls (σ6 ⟨"transactionid", .msg⟩) = cls (σ4 ⟨"transactionid", .msg⟩) := Option.some.inj field56
  have field59 := congrArg (fun xs : List Q => xs[0]?) args10
  change some (cls (σ10 ⟨"transactionid", .msg⟩)) = some (cls (σ6 ⟨"transactionid", .msg⟩)) at field59
  have eq61 : cls (σ10 ⟨"transactionid", .msg⟩) = cls (σ6 ⟨"transactionid", .msg⟩) := Option.some.inj field59
  have field62 := congrArg (fun xs : List Q => xs[0]?) args18
  change some (cls (σ18 ⟨"transactionid", .msg⟩)) = some (cls (σ10 ⟨"transactionid", .msg⟩)) at field62
  have eq64 : cls (σ18 ⟨"transactionid", .msg⟩) = cls (σ10 ⟨"transactionid", .msg⟩) := Option.some.inj field62
  have field65 := congrArg (fun xs : List Q => xs[0]?) args37
  change some (cls (σ37 ⟨"transactionid", .fresh⟩)) = some (cls (σ18 ⟨"transactionid", .msg⟩)) at field65
  have eq67 : cls (σ37 ⟨"transactionid", .fresh⟩) = cls (σ18 ⟨"transactionid", .msg⟩) := Option.some.inj field65
  have eq68 : cls (σ8 ⟨"transactionid", .fresh⟩) = cls (σ37 ⟨"transactionid", .fresh⟩) := (((((((eq46.trans eq49).trans eq52).trans eq55.symm).trans eq58.symm).trans eq61.symm).trans eq64.symm).trans eq67.symm)
  have same8_37 := fire8.sameAllocation fire37 valid (by decide +kernel) eq68 (List.getElem_mem (n := 0) (by change 0 < 4; decide)) (List.getElem_mem (n := 0) (by change 0 < 4; decide))
  have project70 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[2]?.bind (fun (f : GFact FV PV E) => f.args[0]?)) same8_37
  change some (cls (σ8 ⟨"RSC", .fresh⟩)) = some (cls (σ37 ⟨"RSC", .fresh⟩)) at project70
  have eq72 : cls (σ8 ⟨"RSC", .fresh⟩) = cls (σ37 ⟨"RSC", .fresh⟩) := Option.some.inj project70
  have field73 := congrArg (fun xs : List Q => xs[3]?) args37
  change some (cls (pair (lit "relaykeyrequest") (pair (σ37 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ37 ⟨"supi", .fresh⟩) (σ37 ⟨"R", .fresh⟩)), (σ37 ⟨"pk_HN", .msg⟩)]) (σ37 ⟨"idHN", .fresh⟩)) (pair (σ37 ⟨"RSC", .fresh⟩) (σ37 ⟨"Nonce1", .msg⟩)))))) = some (cls (pair (lit "relaykeyrequest") (pair (σ18 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ18 ⟨"supi", .fresh⟩) (σ18 ⟨"R", .fresh⟩)), (σ18 ⟨"pk_HN", .msg⟩)]) (σ18 ⟨"idHN", .fresh⟩)) (pair (σ18 ⟨"RSC", .msg⟩) (σ18 ⟨"Nonce1", .msg⟩)))))) at field73
  have eq75 : cls (pair (lit "relaykeyrequest") (pair (σ37 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ37 ⟨"supi", .fresh⟩) (σ37 ⟨"R", .fresh⟩)), (σ37 ⟨"pk_HN", .msg⟩)]) (σ37 ⟨"idHN", .fresh⟩)) (pair (σ37 ⟨"RSC", .fresh⟩) (σ37 ⟨"Nonce1", .msg⟩))))) = cls (pair (lit "relaykeyrequest") (pair (σ18 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ18 ⟨"supi", .fresh⟩) (σ18 ⟨"R", .fresh⟩)), (σ18 ⟨"pk_HN", .msg⟩)]) (σ18 ⟨"idHN", .fresh⟩)) (pair (σ18 ⟨"RSC", .msg⟩) (σ18 ⟨"Nonce1", .msg⟩))))) := Option.some.inj field73
  have eq76 : cls (pair (σ18 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ18 ⟨"supi", .fresh⟩) (σ18 ⟨"R", .fresh⟩)), (σ18 ⟨"pk_HN", .msg⟩)]) (σ18 ⟨"idHN", .fresh⟩)) (pair (σ18 ⟨"RSC", .msg⟩) (σ18 ⟨"Nonce1", .msg⟩)))) = cls (pair (σ37 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ37 ⟨"supi", .fresh⟩) (σ37 ⟨"R", .fresh⟩)), (σ37 ⟨"pk_HN", .msg⟩)]) (σ37 ⟨"idHN", .fresh⟩)) (pair (σ37 ⟨"RSC", .fresh⟩) (σ37 ⟨"Nonce1", .msg⟩)))) := (parts eq75.symm).2
  have eq77 : cls (pair (pair (.app "aenc" [(pair (σ18 ⟨"supi", .fresh⟩) (σ18 ⟨"R", .fresh⟩)), (σ18 ⟨"pk_HN", .msg⟩)]) (σ18 ⟨"idHN", .fresh⟩)) (pair (σ18 ⟨"RSC", .msg⟩) (σ18 ⟨"Nonce1", .msg⟩))) = cls (pair (pair (.app "aenc" [(pair (σ37 ⟨"supi", .fresh⟩) (σ37 ⟨"R", .fresh⟩)), (σ37 ⟨"pk_HN", .msg⟩)]) (σ37 ⟨"idHN", .fresh⟩)) (pair (σ37 ⟨"RSC", .fresh⟩) (σ37 ⟨"Nonce1", .msg⟩))) := (parts eq76).2
  have eq78 : cls (pair (σ18 ⟨"RSC", .msg⟩) (σ18 ⟨"Nonce1", .msg⟩)) = cls (pair (σ37 ⟨"RSC", .fresh⟩) (σ37 ⟨"Nonce1", .msg⟩)) := (parts eq77).2
  have eq79 : cls (σ18 ⟨"RSC", .msg⟩) = cls (σ37 ⟨"RSC", .fresh⟩) := (parts eq78).1
  have field80 := congrArg (fun xs : List Q => xs[5]?) args18
  change some (cls (σ18 ⟨"RSC", .msg⟩)) = some (cls (σ10 ⟨"RSC", .msg⟩)) at field80
  have eq82 : cls (σ18 ⟨"RSC", .msg⟩) = cls (σ10 ⟨"RSC", .msg⟩) := Option.some.inj field80
  have field83 := congrArg (fun xs : List Q => xs[5]?) args10
  change some (cls (σ10 ⟨"RSC", .msg⟩)) = some (cls (σ6 ⟨"RSC", .msg⟩)) at field83
  have eq85 : cls (σ10 ⟨"RSC", .msg⟩) = cls (σ6 ⟨"RSC", .msg⟩) := Option.some.inj field83
  have eq86 : cls msg_t = cls (σ6 ⟨"RSC", .msg⟩) := ((((((((eq31.trans eq34.symm).trans eq37.symm).trans eq40.symm).trans eq43.symm).trans eq72).trans eq79.symm).trans eq82).trans eq85)
  have eq87 : cls (pair (lit "RSC") msg_t) = cls (pair (lit "RSC") (σ6 ⟨"RSC", .msg⟩)) := TamarinDyLean.cls_app_congr "pair" [] [(lit "RSC"), msg_t] [(lit "RSC"), (σ6 ⟨"RSC", .msg⟩)] (show [cls (lit "RSC"), cls msg_t] = [cls (lit "RSC"), cls (σ6 ⟨"RSC", .msg⟩)] from (congr (congrArg List.cons rfl) (congr (congrArg List.cons eq86) rfl)))
  have eq88 : cls (pair (lit "SN") (pair (lit "RSC") msg_t)) = cls (pair (lit "SN") (pair (lit "RSC") (σ6 ⟨"RSC", .msg⟩))) := TamarinDyLean.cls_app_congr "pair" [] [(lit "SN"), (pair (lit "RSC") msg_t)] [(lit "SN"), (pair (lit "RSC") (σ6 ⟨"RSC", .msg⟩))] (show [cls (lit "SN"), cls (pair (lit "RSC") msg_t)] = [cls (lit "SN"), cls (pair (lit "RSC") (σ6 ⟨"RSC", .msg⟩))] from (congr (congrArg List.cons rfl) (congr (congrArg List.cons eq87) rfl)))
  have eq89 : cls (pair (lit "relay") (pair (lit "SN") (pair (lit "RSC") msg_t))) = cls (pair (lit "relay") (pair (lit "SN") (pair (lit "RSC") (σ6 ⟨"RSC", .msg⟩)))) := TamarinDyLean.cls_app_congr "pair" [] [(lit "relay"), (pair (lit "SN") (pair (lit "RSC") msg_t))] [(lit "relay"), (pair (lit "SN") (pair (lit "RSC") (σ6 ⟨"RSC", .msg⟩)))] (show [cls (lit "relay"), cls (pair (lit "SN") (pair (lit "RSC") msg_t))] = [cls (lit "relay"), cls (pair (lit "SN") (pair (lit "RSC") (σ6 ⟨"RSC", .msg⟩)))] from (congr (congrArg List.cons rfl) (congr (congrArg List.cons eq88) rfl)))
  have witness := (fire6.firingAt valid).action sourceTheory.rules[28].actions[3] (List.getElem_mem ..)
  change ex.trace.actionOccursAt ⟨"Running",false,[cls (σ6 ⟨"idSN", .fresh⟩), cls (σ6 ⟨"supi_relay", .msg⟩), cls (pair (lit "relay") (pair (lit "SN") (pair (lit "RSC") (σ6 ⟨"RSC", .msg⟩))))]⟩ ((i6+1 : Nat) : Rat) at witness
  have argsEq : [cls (σ6 ⟨"idSN", .fresh⟩), cls (σ6 ⟨"supi_relay", .msg⟩), cls (pair (lit "relay") (pair (lit "SN") (pair (lit "RSC") (σ6 ⟨"RSC", .msg⟩))))] = [cls msg_b, cls msg_a, cls (pair (lit "relay") (pair (lit "SN") (pair (lit "RSC") msg_t)))] := (congr (congrArg List.cons eq12) (congr (congrArg List.cons eq25) (congr (congrArg List.cons eq89.symm) rfl)))
  rw [argsEq] at witness
  exact ⟨((i6+1 : Nat) : Rat), witness⟩

#tamarin_check_axioms proof
end CP_5G_Prose_authentication_protocol.noninjectiveagreement_relay_SN_RSC_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
