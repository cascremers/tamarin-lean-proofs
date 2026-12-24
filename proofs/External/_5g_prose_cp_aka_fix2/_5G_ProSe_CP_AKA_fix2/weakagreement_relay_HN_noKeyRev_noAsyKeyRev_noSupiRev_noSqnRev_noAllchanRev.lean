import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.SessionPaths

namespace CP_5G_Prose_authentication_protocol.weakagreement_relay_HN_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
open Tamarin.Semantics TupleTags CP_5G_Prose_authentication_protocol.Path

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : CP_5G_Prose_authentication_protocol.weakagreement_relay_HN_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev := by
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
  change ep ∈ [(sourceTheory.rules[35], sourceTheory.rules[35].actions[13]), (sourceTheory.rules[35], sourceTheory.rules[35].actions[14]), (sourceTheory.rules[35], sourceTheory.rules[35].actions[15])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · obtain ⟨ep,member,σ2,i2,lt2,fire2,fact2⟩ := fire1.origin valid sourceTheory.rules[35].premises[0] (List.getElem_mem ..)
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
    obtain ⟨ep,member,σ7,i7,lt7,fire7,args7⟩ := sessionTransmission valid broken fire4 sourceTheory.rules[31].premises[1] (List.getElem_mem ..) rfl
      "ProseAuthenticateResponse2" (pair (σ4 ⟨"CP_PRUKID", .msg⟩) (pair (σ4 ⟨"K_NRprose", .msg⟩) (σ4 ⟨"Nonce2", .fresh⟩))) rfl
    change ep ∈ [(sourceTheory.rules[30], sourceTheory.rules[30].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨ep,member,σ8,i8,lt8,fire8,fact8⟩ := fire5.origin valid sourceTheory.rules[23].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[19], sourceTheory.rules[19].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args8 := congrArg (fun f : GFact FV PV E => f.args) fact8
    obtain ⟨ep,member,σ10,i10,lt10,fire10,fact10⟩ := fire6.origin valid sourceTheory.rules[28].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[22], sourceTheory.rules[22].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args10 := congrArg (fun f : GFact FV PV E => f.args) fact10
    obtain ⟨ep,member,σ12,i12,lt12,fire12,fact12⟩ := fire7.origin valid sourceTheory.rules[30].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[21], sourceTheory.rules[21].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args12 := congrArg (fun f : GFact FV PV E => f.args) fact12
    obtain ⟨ep,member,σ18,i18,lt18,fire18,fact18⟩ := fire10.origin valid sourceTheory.rules[22].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[20], sourceTheory.rules[20].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args18 := congrArg (fun f : GFact FV PV E => f.args) fact18
    obtain ⟨ep,member,σ22,i22,lt22,fire22,args22⟩ := sessionTransmission valid broken fire12 sourceTheory.rules[21].premises[1] (List.getElem_mem ..) rfl
      "ProseAuthenticateRequest" (pair (pair (.app "aenc" [(pair (σ12 ⟨"supi", .fresh⟩) (σ12 ⟨"R", .fresh⟩)), (.app "pk" [(σ12 ⟨"sk_HN", .fresh⟩)])]) (σ12 ⟨"idHN", .fresh⟩)) (pair (σ12 ⟨"RSC", .fresh⟩) (pair (σ12 ⟨"Nonce1", .msg⟩) (pair (pair (lit "5G") (σ12 ⟨"idSN", .msg⟩)) (σ12 ⟨"supi_relay", .fresh⟩))))) rfl
    change ep ∈ [(sourceTheory.rules[20], sourceTheory.rules[20].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨ep,member,σ37,i37,lt37,fire37,args37⟩ := sessionTransmission valid broken fire18 sourceTheory.rules[20].premises[3] (List.getElem_mem ..) rfl
      "relaykeyrequest" (pair (σ18 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ18 ⟨"supi", .fresh⟩) (σ18 ⟨"R", .fresh⟩)), (σ18 ⟨"pk_HN", .msg⟩)]) (σ18 ⟨"idHN", .fresh⟩)) (pair (σ18 ⟨"RSC", .msg⟩) (σ18 ⟨"Nonce1", .msg⟩)))) rfl
    change ep ∈ [(sourceTheory.rules[19], sourceTheory.rules[19].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    have field0 := congrArg (fun xs : List Q => xs[1]?) args7
    change some (cls (σ7 ⟨"idHN", .fresh⟩)) = some (cls (σ4 ⟨"idHN", .msg⟩)) at field0
    have eq2 : cls (σ7 ⟨"idHN", .fresh⟩) = cls (σ4 ⟨"idHN", .msg⟩) := Option.some.inj field0
    have field3 := congrArg (fun xs : List Q => xs[4]?) args6
    change some (cls (σ6 ⟨"idHN", .msg⟩)) = some (cls (σ4 ⟨"idHN", .msg⟩)) at field3
    have eq5 : cls (σ6 ⟨"idHN", .msg⟩) = cls (σ4 ⟨"idHN", .msg⟩) := Option.some.inj field3
    have field6 := congrArg (fun xs : List Q => xs[4]?) args10
    change some (cls (σ10 ⟨"idHN", .msg⟩)) = some (cls (σ6 ⟨"idHN", .msg⟩)) at field6
    have eq8 : cls (σ10 ⟨"idHN", .msg⟩) = cls (σ6 ⟨"idHN", .msg⟩) := Option.some.inj field6
    have field9 := congrArg (fun xs : List Q => xs[4]?) args18
    change some (cls (σ18 ⟨"idHN", .fresh⟩)) = some (cls (σ10 ⟨"idHN", .msg⟩)) at field9
    have eq11 : cls (σ18 ⟨"idHN", .fresh⟩) = cls (σ10 ⟨"idHN", .msg⟩) := Option.some.inj field9
    have field12 := congrArg (fun xs : List Q => xs[3]?) args37
    change some (cls (pair (lit "relaykeyrequest") (pair (σ37 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ37 ⟨"supi", .fresh⟩) (σ37 ⟨"R", .fresh⟩)), (σ37 ⟨"pk_HN", .msg⟩)]) (σ37 ⟨"idHN", .fresh⟩)) (pair (σ37 ⟨"RSC", .fresh⟩) (σ37 ⟨"Nonce1", .msg⟩)))))) = some (cls (pair (lit "relaykeyrequest") (pair (σ18 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ18 ⟨"supi", .fresh⟩) (σ18 ⟨"R", .fresh⟩)), (σ18 ⟨"pk_HN", .msg⟩)]) (σ18 ⟨"idHN", .fresh⟩)) (pair (σ18 ⟨"RSC", .msg⟩) (σ18 ⟨"Nonce1", .msg⟩)))))) at field12
    have eq14 : cls (pair (lit "relaykeyrequest") (pair (σ37 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ37 ⟨"supi", .fresh⟩) (σ37 ⟨"R", .fresh⟩)), (σ37 ⟨"pk_HN", .msg⟩)]) (σ37 ⟨"idHN", .fresh⟩)) (pair (σ37 ⟨"RSC", .fresh⟩) (σ37 ⟨"Nonce1", .msg⟩))))) = cls (pair (lit "relaykeyrequest") (pair (σ18 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ18 ⟨"supi", .fresh⟩) (σ18 ⟨"R", .fresh⟩)), (σ18 ⟨"pk_HN", .msg⟩)]) (σ18 ⟨"idHN", .fresh⟩)) (pair (σ18 ⟨"RSC", .msg⟩) (σ18 ⟨"Nonce1", .msg⟩))))) := Option.some.inj field12
    have eq15 : cls (pair (σ18 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ18 ⟨"supi", .fresh⟩) (σ18 ⟨"R", .fresh⟩)), (σ18 ⟨"pk_HN", .msg⟩)]) (σ18 ⟨"idHN", .fresh⟩)) (pair (σ18 ⟨"RSC", .msg⟩) (σ18 ⟨"Nonce1", .msg⟩)))) = cls (pair (σ37 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ37 ⟨"supi", .fresh⟩) (σ37 ⟨"R", .fresh⟩)), (σ37 ⟨"pk_HN", .msg⟩)]) (σ37 ⟨"idHN", .fresh⟩)) (pair (σ37 ⟨"RSC", .fresh⟩) (σ37 ⟨"Nonce1", .msg⟩)))) := (parts eq14.symm).2
    have eq16 : cls (pair (pair (.app "aenc" [(pair (σ18 ⟨"supi", .fresh⟩) (σ18 ⟨"R", .fresh⟩)), (σ18 ⟨"pk_HN", .msg⟩)]) (σ18 ⟨"idHN", .fresh⟩)) (pair (σ18 ⟨"RSC", .msg⟩) (σ18 ⟨"Nonce1", .msg⟩))) = cls (pair (pair (.app "aenc" [(pair (σ37 ⟨"supi", .fresh⟩) (σ37 ⟨"R", .fresh⟩)), (σ37 ⟨"pk_HN", .msg⟩)]) (σ37 ⟨"idHN", .fresh⟩)) (pair (σ37 ⟨"RSC", .fresh⟩) (σ37 ⟨"Nonce1", .msg⟩))) := (parts eq15).2
    have eq17 : cls (pair (.app "aenc" [(pair (σ18 ⟨"supi", .fresh⟩) (σ18 ⟨"R", .fresh⟩)), (σ18 ⟨"pk_HN", .msg⟩)]) (σ18 ⟨"idHN", .fresh⟩)) = cls (pair (.app "aenc" [(pair (σ37 ⟨"supi", .fresh⟩) (σ37 ⟨"R", .fresh⟩)), (σ37 ⟨"pk_HN", .msg⟩)]) (σ37 ⟨"idHN", .fresh⟩)) := (parts eq16).1
    have eq18 : cls (σ18 ⟨"idHN", .fresh⟩) = cls (σ37 ⟨"idHN", .fresh⟩) := (parts eq17).2
    have field19 := congrArg (fun xs : List Q => xs[0]?) args8
    change some (cls (σ8 ⟨"transactionid", .fresh⟩)) = some (cls (σ5 ⟨"transactionid", .fresh⟩)) at field19
    have eq21 : cls (σ8 ⟨"transactionid", .fresh⟩) = cls (σ5 ⟨"transactionid", .fresh⟩) := Option.some.inj field19
    have field22 := congrArg (fun xs : List Q => xs[0]?) args5
    change some (cls (σ5 ⟨"transactionid", .fresh⟩)) = some (cls (σ3 ⟨"transactionid", .fresh⟩)) at field22
    have eq24 : cls (σ5 ⟨"transactionid", .fresh⟩) = cls (σ3 ⟨"transactionid", .fresh⟩) := Option.some.inj field22
    have field25 := congrArg (fun xs : List Q => xs[0]?) args3
    change some (cls (σ3 ⟨"transactionid", .fresh⟩)) = some (cls (σ2 ⟨"transactionid", .fresh⟩)) at field25
    have eq27 : cls (σ3 ⟨"transactionid", .fresh⟩) = cls (σ2 ⟨"transactionid", .fresh⟩) := Option.some.inj field25
    have field28 := congrArg (fun xs : List Q => xs[0]?) args4
    change some (cls (σ4 ⟨"transactionid", .msg⟩)) = some (cls (σ2 ⟨"transactionid", .fresh⟩)) at field28
    have eq30 : cls (σ4 ⟨"transactionid", .msg⟩) = cls (σ2 ⟨"transactionid", .fresh⟩) := Option.some.inj field28
    have field31 := congrArg (fun xs : List Q => xs[0]?) args6
    change some (cls (σ6 ⟨"transactionid", .msg⟩)) = some (cls (σ4 ⟨"transactionid", .msg⟩)) at field31
    have eq33 : cls (σ6 ⟨"transactionid", .msg⟩) = cls (σ4 ⟨"transactionid", .msg⟩) := Option.some.inj field31
    have field34 := congrArg (fun xs : List Q => xs[0]?) args10
    change some (cls (σ10 ⟨"transactionid", .msg⟩)) = some (cls (σ6 ⟨"transactionid", .msg⟩)) at field34
    have eq36 : cls (σ10 ⟨"transactionid", .msg⟩) = cls (σ6 ⟨"transactionid", .msg⟩) := Option.some.inj field34
    have field37 := congrArg (fun xs : List Q => xs[0]?) args18
    change some (cls (σ18 ⟨"transactionid", .msg⟩)) = some (cls (σ10 ⟨"transactionid", .msg⟩)) at field37
    have eq39 : cls (σ18 ⟨"transactionid", .msg⟩) = cls (σ10 ⟨"transactionid", .msg⟩) := Option.some.inj field37
    have field40 := congrArg (fun xs : List Q => xs[0]?) args37
    change some (cls (σ37 ⟨"transactionid", .fresh⟩)) = some (cls (σ18 ⟨"transactionid", .msg⟩)) at field40
    have eq42 : cls (σ37 ⟨"transactionid", .fresh⟩) = cls (σ18 ⟨"transactionid", .msg⟩) := Option.some.inj field40
    have eq43 : cls (σ8 ⟨"transactionid", .fresh⟩) = cls (σ37 ⟨"transactionid", .fresh⟩) := (((((((eq21.trans eq24).trans eq27).trans eq30.symm).trans eq33.symm).trans eq36.symm).trans eq39.symm).trans eq42.symm)
    have same8_37 := fire8.sameAllocation fire37 valid (by decide +kernel) eq43 (List.getElem_mem (n := 0) (by change 0 < 4; decide)) (List.getElem_mem (n := 0) (by change 0 < 4; decide))
    have project45 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind (fun (f : GFact FV PV E) => f.args[5]?)) same8_37
    change some (cls (σ8 ⟨"idHN", .fresh⟩)) = some (cls (σ37 ⟨"idHN", .fresh⟩)) at project45
    have eq47 : cls (σ8 ⟨"idHN", .fresh⟩) = cls (σ37 ⟨"idHN", .fresh⟩) := Option.some.inj project45
    have field48 := congrArg (fun xs : List Q => xs[5]?) args8
    change some (cls (σ8 ⟨"idHN", .fresh⟩)) = some (cls (σ5 ⟨"idHN", .msg⟩)) at field48
    have eq50 : cls (σ8 ⟨"idHN", .fresh⟩) = cls (σ5 ⟨"idHN", .msg⟩) := Option.some.inj field48
    have field51 := congrArg (fun xs : List Q => xs[5]?) args5
    change some (cls (σ5 ⟨"idHN", .msg⟩)) = some (cls (σ3 ⟨"idHN", .fresh⟩)) at field51
    have eq53 : cls (σ5 ⟨"idHN", .msg⟩) = cls (σ3 ⟨"idHN", .fresh⟩) := Option.some.inj field51
    have field54 := congrArg (fun xs : List Q => xs[5]?) args3
    change some (cls (σ3 ⟨"idHN", .fresh⟩)) = some (cls (σ2 ⟨"idHN", .msg⟩)) at field54
    have eq56 : cls (σ3 ⟨"idHN", .fresh⟩) = cls (σ2 ⟨"idHN", .msg⟩) := Option.some.inj field54
    have field57 := congrArg (fun xs : List Q => xs[5]?) args2
    change some (cls (σ2 ⟨"idHN", .msg⟩)) = some (cls (σ1 ⟨"idHN", .msg⟩)) at field57
    have eq59 : cls (σ2 ⟨"idHN", .msg⟩) = cls (σ1 ⟨"idHN", .msg⟩) := Option.some.inj field57
    have field60 := congrArg (fun xs : List Q => xs[1]?) args1
    change some (cls (σ1 ⟨"idHN", .msg⟩)) = some (cls msg_b) at field60
    have eq62 : cls (σ1 ⟨"idHN", .msg⟩) = cls msg_b := Option.some.inj field60
    have eq63 : cls (σ7 ⟨"idHN", .fresh⟩) = cls msg_b := ((((((((((eq2.trans eq5.symm).trans eq8.symm).trans eq11.symm).trans eq18).trans eq47.symm).trans eq50).trans eq53).trans eq56).trans eq59).trans eq62)
    have field64 := congrArg (fun xs : List Q => xs[2]?) args12
    change some (cls (σ12 ⟨"supi_relay", .fresh⟩)) = some (cls (σ7 ⟨"supi_relay", .fresh⟩)) at field64
    have eq66 : cls (σ12 ⟨"supi_relay", .fresh⟩) = cls (σ7 ⟨"supi_relay", .fresh⟩) := Option.some.inj field64
    have field67 := congrArg (fun xs : List Q => xs[3]?) args22
    change some (cls (pair (lit "ProseAuthenticateRequest") (pair (pair (.app "aenc" [(pair (σ22 ⟨"supi", .fresh⟩) (σ22 ⟨"R", .fresh⟩)), (σ22 ⟨"pk_HN", .msg⟩)]) (σ22 ⟨"idHN", .fresh⟩)) (pair (σ22 ⟨"RSC", .msg⟩) (pair (σ22 ⟨"Nonce1", .msg⟩) (pair (σ22 ⟨"SNID", .msg⟩) (σ22 ⟨"supi_relay", .msg⟩))))))) = some (cls (pair (lit "ProseAuthenticateRequest") (pair (pair (.app "aenc" [(pair (σ12 ⟨"supi", .fresh⟩) (σ12 ⟨"R", .fresh⟩)), (.app "pk" [(σ12 ⟨"sk_HN", .fresh⟩)])]) (σ12 ⟨"idHN", .fresh⟩)) (pair (σ12 ⟨"RSC", .fresh⟩) (pair (σ12 ⟨"Nonce1", .msg⟩) (pair (pair (lit "5G") (σ12 ⟨"idSN", .msg⟩)) (σ12 ⟨"supi_relay", .fresh⟩))))))) at field67
    have eq69 : cls (pair (lit "ProseAuthenticateRequest") (pair (pair (.app "aenc" [(pair (σ22 ⟨"supi", .fresh⟩) (σ22 ⟨"R", .fresh⟩)), (σ22 ⟨"pk_HN", .msg⟩)]) (σ22 ⟨"idHN", .fresh⟩)) (pair (σ22 ⟨"RSC", .msg⟩) (pair (σ22 ⟨"Nonce1", .msg⟩) (pair (σ22 ⟨"SNID", .msg⟩) (σ22 ⟨"supi_relay", .msg⟩)))))) = cls (pair (lit "ProseAuthenticateRequest") (pair (pair (.app "aenc" [(pair (σ12 ⟨"supi", .fresh⟩) (σ12 ⟨"R", .fresh⟩)), (.app "pk" [(σ12 ⟨"sk_HN", .fresh⟩)])]) (σ12 ⟨"idHN", .fresh⟩)) (pair (σ12 ⟨"RSC", .fresh⟩) (pair (σ12 ⟨"Nonce1", .msg⟩) (pair (pair (lit "5G") (σ12 ⟨"idSN", .msg⟩)) (σ12 ⟨"supi_relay", .fresh⟩)))))) := Option.some.inj field67
    have eq70 : cls (pair (pair (.app "aenc" [(pair (σ12 ⟨"supi", .fresh⟩) (σ12 ⟨"R", .fresh⟩)), (.app "pk" [(σ12 ⟨"sk_HN", .fresh⟩)])]) (σ12 ⟨"idHN", .fresh⟩)) (pair (σ12 ⟨"RSC", .fresh⟩) (pair (σ12 ⟨"Nonce1", .msg⟩) (pair (pair (lit "5G") (σ12 ⟨"idSN", .msg⟩)) (σ12 ⟨"supi_relay", .fresh⟩))))) = cls (pair (pair (.app "aenc" [(pair (σ22 ⟨"supi", .fresh⟩) (σ22 ⟨"R", .fresh⟩)), (σ22 ⟨"pk_HN", .msg⟩)]) (σ22 ⟨"idHN", .fresh⟩)) (pair (σ22 ⟨"RSC", .msg⟩) (pair (σ22 ⟨"Nonce1", .msg⟩) (pair (σ22 ⟨"SNID", .msg⟩) (σ22 ⟨"supi_relay", .msg⟩))))) := (parts eq69.symm).2
    have eq71 : cls (pair (σ12 ⟨"RSC", .fresh⟩) (pair (σ12 ⟨"Nonce1", .msg⟩) (pair (pair (lit "5G") (σ12 ⟨"idSN", .msg⟩)) (σ12 ⟨"supi_relay", .fresh⟩)))) = cls (pair (σ22 ⟨"RSC", .msg⟩) (pair (σ22 ⟨"Nonce1", .msg⟩) (pair (σ22 ⟨"SNID", .msg⟩) (σ22 ⟨"supi_relay", .msg⟩)))) := (parts eq70).2
    have eq72 : cls (pair (σ12 ⟨"Nonce1", .msg⟩) (pair (pair (lit "5G") (σ12 ⟨"idSN", .msg⟩)) (σ12 ⟨"supi_relay", .fresh⟩))) = cls (pair (σ22 ⟨"Nonce1", .msg⟩) (pair (σ22 ⟨"SNID", .msg⟩) (σ22 ⟨"supi_relay", .msg⟩))) := (parts eq71).2
    have eq73 : cls (pair (pair (lit "5G") (σ12 ⟨"idSN", .msg⟩)) (σ12 ⟨"supi_relay", .fresh⟩)) = cls (pair (σ22 ⟨"SNID", .msg⟩) (σ22 ⟨"supi_relay", .msg⟩)) := (parts eq72).2
    have eq74 : cls (σ12 ⟨"supi_relay", .fresh⟩) = cls (σ22 ⟨"supi_relay", .msg⟩) := (parts eq73).2
    have field75 := congrArg (fun xs : List Q => xs[7]?) args18
    change some (cls (σ18 ⟨"cid", .fresh⟩)) = some (cls (σ10 ⟨"cid", .fresh⟩)) at field75
    have eq77 : cls (σ18 ⟨"cid", .fresh⟩) = cls (σ10 ⟨"cid", .fresh⟩) := Option.some.inj field75
    have field78 := congrArg (fun xs : List Q => xs[7]?) args10
    change some (cls (σ10 ⟨"cid", .fresh⟩)) = some (cls (σ6 ⟨"cid", .fresh⟩)) at field78
    have eq80 : cls (σ10 ⟨"cid", .fresh⟩) = cls (σ6 ⟨"cid", .fresh⟩) := Option.some.inj field78
    have field81 := congrArg (fun xs : List Q => xs[7]?) args6
    change some (cls (σ6 ⟨"cid", .fresh⟩)) = some (cls (σ4 ⟨"cid", .fresh⟩)) at field81
    have eq83 : cls (σ6 ⟨"cid", .fresh⟩) = cls (σ4 ⟨"cid", .fresh⟩) := Option.some.inj field81
    have field84 := congrArg (fun xs : List Q => xs[0]?) args7
    change some (cls (σ7 ⟨"cid", .fresh⟩)) = some (cls (σ4 ⟨"cid", .fresh⟩)) at field84
    have eq86 : cls (σ7 ⟨"cid", .fresh⟩) = cls (σ4 ⟨"cid", .fresh⟩) := Option.some.inj field84
    have field87 := congrArg (fun xs : List Q => xs[10]?) args12
    change some (cls (σ12 ⟨"cid", .fresh⟩)) = some (cls (σ7 ⟨"cid", .fresh⟩)) at field87
    have eq89 : cls (σ12 ⟨"cid", .fresh⟩) = cls (σ7 ⟨"cid", .fresh⟩) := Option.some.inj field87
    have field90 := congrArg (fun xs : List Q => xs[0]?) args22
    change some (cls (σ22 ⟨"cid", .fresh⟩)) = some (cls (σ12 ⟨"cid", .fresh⟩)) at field90
    have eq92 : cls (σ22 ⟨"cid", .fresh⟩) = cls (σ12 ⟨"cid", .fresh⟩) := Option.some.inj field90
    have eq93 : cls (σ18 ⟨"cid", .fresh⟩) = cls (σ22 ⟨"cid", .fresh⟩) := (((((eq77.trans eq80).trans eq83).trans eq86.symm).trans eq89.symm).trans eq92.symm)
    have same18_22 := fire18.sameAllocation fire22 valid (by decide +kernel) eq93 (List.getElem_mem (n := 1) (by change 1 < 4; decide)) (List.getElem_mem (n := 1) (by change 1 < 4; decide))
    have project95 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[2]?.bind (fun (f : GFact FV PV E) => f.args[1]?)) same18_22
    change some (cls (σ18 ⟨"supi_relay", .msg⟩)) = some (cls (σ22 ⟨"supi_relay", .msg⟩)) at project95
    have eq97 : cls (σ18 ⟨"supi_relay", .msg⟩) = cls (σ22 ⟨"supi_relay", .msg⟩) := Option.some.inj project95
    have field98 := congrArg (fun xs : List Q => xs[3]?) args18
    change some (cls (σ18 ⟨"supi_relay", .msg⟩)) = some (cls (σ10 ⟨"supi_relay", .msg⟩)) at field98
    have eq100 : cls (σ18 ⟨"supi_relay", .msg⟩) = cls (σ10 ⟨"supi_relay", .msg⟩) := Option.some.inj field98
    have field101 := congrArg (fun xs : List Q => xs[3]?) args10
    change some (cls (σ10 ⟨"supi_relay", .msg⟩)) = some (cls (σ6 ⟨"supi_relay", .msg⟩)) at field101
    have eq103 : cls (σ10 ⟨"supi_relay", .msg⟩) = cls (σ6 ⟨"supi_relay", .msg⟩) := Option.some.inj field101
    have field104 := congrArg (fun xs : List Q => xs[3]?) args6
    change some (cls (σ6 ⟨"supi_relay", .msg⟩)) = some (cls (σ4 ⟨"supi_relay", .msg⟩)) at field104
    have eq106 : cls (σ6 ⟨"supi_relay", .msg⟩) = cls (σ4 ⟨"supi_relay", .msg⟩) := Option.some.inj field104
    have field107 := congrArg (fun xs : List Q => xs[2]?) args4
    change some (cls (σ4 ⟨"supi_relay", .msg⟩)) = some (cls (σ2 ⟨"supi_relay", .fresh⟩)) at field107
    have eq109 : cls (σ4 ⟨"supi_relay", .msg⟩) = cls (σ2 ⟨"supi_relay", .fresh⟩) := Option.some.inj field107
    have field110 := congrArg (fun xs : List Q => xs[6]?) args2
    change some (cls (σ2 ⟨"supi_relay", .fresh⟩)) = some (cls (σ1 ⟨"supi_relay", .fresh⟩)) at field110
    have eq112 : cls (σ2 ⟨"supi_relay", .fresh⟩) = cls (σ1 ⟨"supi_relay", .fresh⟩) := Option.some.inj field110
    have field113 := congrArg (fun xs : List Q => xs[0]?) args1
    change some (cls (σ1 ⟨"supi_relay", .fresh⟩)) = some (cls msg_a) at field113
    have eq115 : cls (σ1 ⟨"supi_relay", .fresh⟩) = cls msg_a := Option.some.inj field113
    have eq116 : cls (σ7 ⟨"supi_relay", .fresh⟩) = cls msg_a := ((((((((eq66.symm.trans eq74).trans eq97.symm).trans eq100).trans eq103).trans eq106).trans eq109).trans eq112).trans eq115)
    have witness := (fire7.firingAt valid).action sourceTheory.rules[30].actions[7] (List.getElem_mem ..)
    change ex.trace.actionOccursAt ⟨"Running",false,[cls (σ7 ⟨"idHN", .fresh⟩), cls (σ7 ⟨"supi_relay", .fresh⟩), cls (pair (lit "relay") (pair (lit "HN") (pair (lit "RSC") (σ7 ⟨"RSC", .msg⟩))))]⟩ ((i7+1 : Nat) : Rat) at witness
    have argsEq : [cls (σ7 ⟨"idHN", .fresh⟩), cls (σ7 ⟨"supi_relay", .fresh⟩), cls (pair (lit "relay") (pair (lit "HN") (pair (lit "RSC") (σ7 ⟨"RSC", .msg⟩))))] = [cls msg_b, cls msg_a, cls (pair (lit "relay") (pair (lit "HN") (pair (lit "RSC") (σ7 ⟨"RSC", .msg⟩))))] := (congr (congrArg List.cons eq63) (congr (congrArg List.cons eq116) (congr (congrArg List.cons rfl) rfl)))
    rw [argsEq] at witness
    exact ⟨(pair (lit "relay") (pair (lit "HN") (pair (lit "RSC") (σ7 ⟨"RSC", .msg⟩)))), (sourceTheory.built_term (by intro h; contradiction) fire7.sorted (.app "pair" [(.pub "relay"), (.app "pair" [(.pub "HN"), (.app "pair" [(.pub "RSC"), (.var ⟨"RSC", .msg⟩)])])]) (by decide +kernel)), ((i7+1 : Nat) : Rat), witness⟩
  · obtain ⟨ep,member,σ2,i2,lt2,fire2,fact2⟩ := fire1.origin valid sourceTheory.rules[35].premises[0] (List.getElem_mem ..)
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
    obtain ⟨ep,member,σ7,i7,lt7,fire7,args7⟩ := sessionTransmission valid broken fire4 sourceTheory.rules[31].premises[1] (List.getElem_mem ..) rfl
      "ProseAuthenticateResponse2" (pair (σ4 ⟨"CP_PRUKID", .msg⟩) (pair (σ4 ⟨"K_NRprose", .msg⟩) (σ4 ⟨"Nonce2", .fresh⟩))) rfl
    change ep ∈ [(sourceTheory.rules[30], sourceTheory.rules[30].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨ep,member,σ8,i8,lt8,fire8,fact8⟩ := fire5.origin valid sourceTheory.rules[23].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[19], sourceTheory.rules[19].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args8 := congrArg (fun f : GFact FV PV E => f.args) fact8
    obtain ⟨ep,member,σ10,i10,lt10,fire10,fact10⟩ := fire6.origin valid sourceTheory.rules[28].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[22], sourceTheory.rules[22].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args10 := congrArg (fun f : GFact FV PV E => f.args) fact10
    obtain ⟨ep,member,σ12,i12,lt12,fire12,fact12⟩ := fire7.origin valid sourceTheory.rules[30].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[21], sourceTheory.rules[21].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args12 := congrArg (fun f : GFact FV PV E => f.args) fact12
    obtain ⟨ep,member,σ18,i18,lt18,fire18,fact18⟩ := fire10.origin valid sourceTheory.rules[22].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[20], sourceTheory.rules[20].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args18 := congrArg (fun f : GFact FV PV E => f.args) fact18
    obtain ⟨ep,member,σ22,i22,lt22,fire22,args22⟩ := sessionTransmission valid broken fire12 sourceTheory.rules[21].premises[1] (List.getElem_mem ..) rfl
      "ProseAuthenticateRequest" (pair (pair (.app "aenc" [(pair (σ12 ⟨"supi", .fresh⟩) (σ12 ⟨"R", .fresh⟩)), (.app "pk" [(σ12 ⟨"sk_HN", .fresh⟩)])]) (σ12 ⟨"idHN", .fresh⟩)) (pair (σ12 ⟨"RSC", .fresh⟩) (pair (σ12 ⟨"Nonce1", .msg⟩) (pair (pair (lit "5G") (σ12 ⟨"idSN", .msg⟩)) (σ12 ⟨"supi_relay", .fresh⟩))))) rfl
    change ep ∈ [(sourceTheory.rules[20], sourceTheory.rules[20].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨ep,member,σ37,i37,lt37,fire37,args37⟩ := sessionTransmission valid broken fire18 sourceTheory.rules[20].premises[3] (List.getElem_mem ..) rfl
      "relaykeyrequest" (pair (σ18 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ18 ⟨"supi", .fresh⟩) (σ18 ⟨"R", .fresh⟩)), (σ18 ⟨"pk_HN", .msg⟩)]) (σ18 ⟨"idHN", .fresh⟩)) (pair (σ18 ⟨"RSC", .msg⟩) (σ18 ⟨"Nonce1", .msg⟩)))) rfl
    change ep ∈ [(sourceTheory.rules[19], sourceTheory.rules[19].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    have field0 := congrArg (fun xs : List Q => xs[1]?) args7
    change some (cls (σ7 ⟨"idHN", .fresh⟩)) = some (cls (σ4 ⟨"idHN", .msg⟩)) at field0
    have eq2 : cls (σ7 ⟨"idHN", .fresh⟩) = cls (σ4 ⟨"idHN", .msg⟩) := Option.some.inj field0
    have field3 := congrArg (fun xs : List Q => xs[4]?) args6
    change some (cls (σ6 ⟨"idHN", .msg⟩)) = some (cls (σ4 ⟨"idHN", .msg⟩)) at field3
    have eq5 : cls (σ6 ⟨"idHN", .msg⟩) = cls (σ4 ⟨"idHN", .msg⟩) := Option.some.inj field3
    have field6 := congrArg (fun xs : List Q => xs[4]?) args10
    change some (cls (σ10 ⟨"idHN", .msg⟩)) = some (cls (σ6 ⟨"idHN", .msg⟩)) at field6
    have eq8 : cls (σ10 ⟨"idHN", .msg⟩) = cls (σ6 ⟨"idHN", .msg⟩) := Option.some.inj field6
    have field9 := congrArg (fun xs : List Q => xs[4]?) args18
    change some (cls (σ18 ⟨"idHN", .fresh⟩)) = some (cls (σ10 ⟨"idHN", .msg⟩)) at field9
    have eq11 : cls (σ18 ⟨"idHN", .fresh⟩) = cls (σ10 ⟨"idHN", .msg⟩) := Option.some.inj field9
    have field12 := congrArg (fun xs : List Q => xs[3]?) args37
    change some (cls (pair (lit "relaykeyrequest") (pair (σ37 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ37 ⟨"supi", .fresh⟩) (σ37 ⟨"R", .fresh⟩)), (σ37 ⟨"pk_HN", .msg⟩)]) (σ37 ⟨"idHN", .fresh⟩)) (pair (σ37 ⟨"RSC", .fresh⟩) (σ37 ⟨"Nonce1", .msg⟩)))))) = some (cls (pair (lit "relaykeyrequest") (pair (σ18 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ18 ⟨"supi", .fresh⟩) (σ18 ⟨"R", .fresh⟩)), (σ18 ⟨"pk_HN", .msg⟩)]) (σ18 ⟨"idHN", .fresh⟩)) (pair (σ18 ⟨"RSC", .msg⟩) (σ18 ⟨"Nonce1", .msg⟩)))))) at field12
    have eq14 : cls (pair (lit "relaykeyrequest") (pair (σ37 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ37 ⟨"supi", .fresh⟩) (σ37 ⟨"R", .fresh⟩)), (σ37 ⟨"pk_HN", .msg⟩)]) (σ37 ⟨"idHN", .fresh⟩)) (pair (σ37 ⟨"RSC", .fresh⟩) (σ37 ⟨"Nonce1", .msg⟩))))) = cls (pair (lit "relaykeyrequest") (pair (σ18 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ18 ⟨"supi", .fresh⟩) (σ18 ⟨"R", .fresh⟩)), (σ18 ⟨"pk_HN", .msg⟩)]) (σ18 ⟨"idHN", .fresh⟩)) (pair (σ18 ⟨"RSC", .msg⟩) (σ18 ⟨"Nonce1", .msg⟩))))) := Option.some.inj field12
    have eq15 : cls (pair (σ18 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ18 ⟨"supi", .fresh⟩) (σ18 ⟨"R", .fresh⟩)), (σ18 ⟨"pk_HN", .msg⟩)]) (σ18 ⟨"idHN", .fresh⟩)) (pair (σ18 ⟨"RSC", .msg⟩) (σ18 ⟨"Nonce1", .msg⟩)))) = cls (pair (σ37 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ37 ⟨"supi", .fresh⟩) (σ37 ⟨"R", .fresh⟩)), (σ37 ⟨"pk_HN", .msg⟩)]) (σ37 ⟨"idHN", .fresh⟩)) (pair (σ37 ⟨"RSC", .fresh⟩) (σ37 ⟨"Nonce1", .msg⟩)))) := (parts eq14.symm).2
    have eq16 : cls (pair (pair (.app "aenc" [(pair (σ18 ⟨"supi", .fresh⟩) (σ18 ⟨"R", .fresh⟩)), (σ18 ⟨"pk_HN", .msg⟩)]) (σ18 ⟨"idHN", .fresh⟩)) (pair (σ18 ⟨"RSC", .msg⟩) (σ18 ⟨"Nonce1", .msg⟩))) = cls (pair (pair (.app "aenc" [(pair (σ37 ⟨"supi", .fresh⟩) (σ37 ⟨"R", .fresh⟩)), (σ37 ⟨"pk_HN", .msg⟩)]) (σ37 ⟨"idHN", .fresh⟩)) (pair (σ37 ⟨"RSC", .fresh⟩) (σ37 ⟨"Nonce1", .msg⟩))) := (parts eq15).2
    have eq17 : cls (pair (.app "aenc" [(pair (σ18 ⟨"supi", .fresh⟩) (σ18 ⟨"R", .fresh⟩)), (σ18 ⟨"pk_HN", .msg⟩)]) (σ18 ⟨"idHN", .fresh⟩)) = cls (pair (.app "aenc" [(pair (σ37 ⟨"supi", .fresh⟩) (σ37 ⟨"R", .fresh⟩)), (σ37 ⟨"pk_HN", .msg⟩)]) (σ37 ⟨"idHN", .fresh⟩)) := (parts eq16).1
    have eq18 : cls (σ18 ⟨"idHN", .fresh⟩) = cls (σ37 ⟨"idHN", .fresh⟩) := (parts eq17).2
    have field19 := congrArg (fun xs : List Q => xs[0]?) args8
    change some (cls (σ8 ⟨"transactionid", .fresh⟩)) = some (cls (σ5 ⟨"transactionid", .fresh⟩)) at field19
    have eq21 : cls (σ8 ⟨"transactionid", .fresh⟩) = cls (σ5 ⟨"transactionid", .fresh⟩) := Option.some.inj field19
    have field22 := congrArg (fun xs : List Q => xs[0]?) args5
    change some (cls (σ5 ⟨"transactionid", .fresh⟩)) = some (cls (σ3 ⟨"transactionid", .fresh⟩)) at field22
    have eq24 : cls (σ5 ⟨"transactionid", .fresh⟩) = cls (σ3 ⟨"transactionid", .fresh⟩) := Option.some.inj field22
    have field25 := congrArg (fun xs : List Q => xs[0]?) args3
    change some (cls (σ3 ⟨"transactionid", .fresh⟩)) = some (cls (σ2 ⟨"transactionid", .fresh⟩)) at field25
    have eq27 : cls (σ3 ⟨"transactionid", .fresh⟩) = cls (σ2 ⟨"transactionid", .fresh⟩) := Option.some.inj field25
    have field28 := congrArg (fun xs : List Q => xs[0]?) args4
    change some (cls (σ4 ⟨"transactionid", .msg⟩)) = some (cls (σ2 ⟨"transactionid", .fresh⟩)) at field28
    have eq30 : cls (σ4 ⟨"transactionid", .msg⟩) = cls (σ2 ⟨"transactionid", .fresh⟩) := Option.some.inj field28
    have field31 := congrArg (fun xs : List Q => xs[0]?) args6
    change some (cls (σ6 ⟨"transactionid", .msg⟩)) = some (cls (σ4 ⟨"transactionid", .msg⟩)) at field31
    have eq33 : cls (σ6 ⟨"transactionid", .msg⟩) = cls (σ4 ⟨"transactionid", .msg⟩) := Option.some.inj field31
    have field34 := congrArg (fun xs : List Q => xs[0]?) args10
    change some (cls (σ10 ⟨"transactionid", .msg⟩)) = some (cls (σ6 ⟨"transactionid", .msg⟩)) at field34
    have eq36 : cls (σ10 ⟨"transactionid", .msg⟩) = cls (σ6 ⟨"transactionid", .msg⟩) := Option.some.inj field34
    have field37 := congrArg (fun xs : List Q => xs[0]?) args18
    change some (cls (σ18 ⟨"transactionid", .msg⟩)) = some (cls (σ10 ⟨"transactionid", .msg⟩)) at field37
    have eq39 : cls (σ18 ⟨"transactionid", .msg⟩) = cls (σ10 ⟨"transactionid", .msg⟩) := Option.some.inj field37
    have field40 := congrArg (fun xs : List Q => xs[0]?) args37
    change some (cls (σ37 ⟨"transactionid", .fresh⟩)) = some (cls (σ18 ⟨"transactionid", .msg⟩)) at field40
    have eq42 : cls (σ37 ⟨"transactionid", .fresh⟩) = cls (σ18 ⟨"transactionid", .msg⟩) := Option.some.inj field40
    have eq43 : cls (σ8 ⟨"transactionid", .fresh⟩) = cls (σ37 ⟨"transactionid", .fresh⟩) := (((((((eq21.trans eq24).trans eq27).trans eq30.symm).trans eq33.symm).trans eq36.symm).trans eq39.symm).trans eq42.symm)
    have same8_37 := fire8.sameAllocation fire37 valid (by decide +kernel) eq43 (List.getElem_mem (n := 0) (by change 0 < 4; decide)) (List.getElem_mem (n := 0) (by change 0 < 4; decide))
    have project45 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind (fun (f : GFact FV PV E) => f.args[5]?)) same8_37
    change some (cls (σ8 ⟨"idHN", .fresh⟩)) = some (cls (σ37 ⟨"idHN", .fresh⟩)) at project45
    have eq47 : cls (σ8 ⟨"idHN", .fresh⟩) = cls (σ37 ⟨"idHN", .fresh⟩) := Option.some.inj project45
    have field48 := congrArg (fun xs : List Q => xs[5]?) args8
    change some (cls (σ8 ⟨"idHN", .fresh⟩)) = some (cls (σ5 ⟨"idHN", .msg⟩)) at field48
    have eq50 : cls (σ8 ⟨"idHN", .fresh⟩) = cls (σ5 ⟨"idHN", .msg⟩) := Option.some.inj field48
    have field51 := congrArg (fun xs : List Q => xs[5]?) args5
    change some (cls (σ5 ⟨"idHN", .msg⟩)) = some (cls (σ3 ⟨"idHN", .fresh⟩)) at field51
    have eq53 : cls (σ5 ⟨"idHN", .msg⟩) = cls (σ3 ⟨"idHN", .fresh⟩) := Option.some.inj field51
    have field54 := congrArg (fun xs : List Q => xs[5]?) args3
    change some (cls (σ3 ⟨"idHN", .fresh⟩)) = some (cls (σ2 ⟨"idHN", .msg⟩)) at field54
    have eq56 : cls (σ3 ⟨"idHN", .fresh⟩) = cls (σ2 ⟨"idHN", .msg⟩) := Option.some.inj field54
    have field57 := congrArg (fun xs : List Q => xs[5]?) args2
    change some (cls (σ2 ⟨"idHN", .msg⟩)) = some (cls (σ1 ⟨"idHN", .msg⟩)) at field57
    have eq59 : cls (σ2 ⟨"idHN", .msg⟩) = cls (σ1 ⟨"idHN", .msg⟩) := Option.some.inj field57
    have field60 := congrArg (fun xs : List Q => xs[1]?) args1
    change some (cls (σ1 ⟨"idHN", .msg⟩)) = some (cls msg_b) at field60
    have eq62 : cls (σ1 ⟨"idHN", .msg⟩) = cls msg_b := Option.some.inj field60
    have eq63 : cls (σ7 ⟨"idHN", .fresh⟩) = cls msg_b := ((((((((((eq2.trans eq5.symm).trans eq8.symm).trans eq11.symm).trans eq18).trans eq47.symm).trans eq50).trans eq53).trans eq56).trans eq59).trans eq62)
    have field64 := congrArg (fun xs : List Q => xs[2]?) args12
    change some (cls (σ12 ⟨"supi_relay", .fresh⟩)) = some (cls (σ7 ⟨"supi_relay", .fresh⟩)) at field64
    have eq66 : cls (σ12 ⟨"supi_relay", .fresh⟩) = cls (σ7 ⟨"supi_relay", .fresh⟩) := Option.some.inj field64
    have field67 := congrArg (fun xs : List Q => xs[3]?) args22
    change some (cls (pair (lit "ProseAuthenticateRequest") (pair (pair (.app "aenc" [(pair (σ22 ⟨"supi", .fresh⟩) (σ22 ⟨"R", .fresh⟩)), (σ22 ⟨"pk_HN", .msg⟩)]) (σ22 ⟨"idHN", .fresh⟩)) (pair (σ22 ⟨"RSC", .msg⟩) (pair (σ22 ⟨"Nonce1", .msg⟩) (pair (σ22 ⟨"SNID", .msg⟩) (σ22 ⟨"supi_relay", .msg⟩))))))) = some (cls (pair (lit "ProseAuthenticateRequest") (pair (pair (.app "aenc" [(pair (σ12 ⟨"supi", .fresh⟩) (σ12 ⟨"R", .fresh⟩)), (.app "pk" [(σ12 ⟨"sk_HN", .fresh⟩)])]) (σ12 ⟨"idHN", .fresh⟩)) (pair (σ12 ⟨"RSC", .fresh⟩) (pair (σ12 ⟨"Nonce1", .msg⟩) (pair (pair (lit "5G") (σ12 ⟨"idSN", .msg⟩)) (σ12 ⟨"supi_relay", .fresh⟩))))))) at field67
    have eq69 : cls (pair (lit "ProseAuthenticateRequest") (pair (pair (.app "aenc" [(pair (σ22 ⟨"supi", .fresh⟩) (σ22 ⟨"R", .fresh⟩)), (σ22 ⟨"pk_HN", .msg⟩)]) (σ22 ⟨"idHN", .fresh⟩)) (pair (σ22 ⟨"RSC", .msg⟩) (pair (σ22 ⟨"Nonce1", .msg⟩) (pair (σ22 ⟨"SNID", .msg⟩) (σ22 ⟨"supi_relay", .msg⟩)))))) = cls (pair (lit "ProseAuthenticateRequest") (pair (pair (.app "aenc" [(pair (σ12 ⟨"supi", .fresh⟩) (σ12 ⟨"R", .fresh⟩)), (.app "pk" [(σ12 ⟨"sk_HN", .fresh⟩)])]) (σ12 ⟨"idHN", .fresh⟩)) (pair (σ12 ⟨"RSC", .fresh⟩) (pair (σ12 ⟨"Nonce1", .msg⟩) (pair (pair (lit "5G") (σ12 ⟨"idSN", .msg⟩)) (σ12 ⟨"supi_relay", .fresh⟩)))))) := Option.some.inj field67
    have eq70 : cls (pair (pair (.app "aenc" [(pair (σ12 ⟨"supi", .fresh⟩) (σ12 ⟨"R", .fresh⟩)), (.app "pk" [(σ12 ⟨"sk_HN", .fresh⟩)])]) (σ12 ⟨"idHN", .fresh⟩)) (pair (σ12 ⟨"RSC", .fresh⟩) (pair (σ12 ⟨"Nonce1", .msg⟩) (pair (pair (lit "5G") (σ12 ⟨"idSN", .msg⟩)) (σ12 ⟨"supi_relay", .fresh⟩))))) = cls (pair (pair (.app "aenc" [(pair (σ22 ⟨"supi", .fresh⟩) (σ22 ⟨"R", .fresh⟩)), (σ22 ⟨"pk_HN", .msg⟩)]) (σ22 ⟨"idHN", .fresh⟩)) (pair (σ22 ⟨"RSC", .msg⟩) (pair (σ22 ⟨"Nonce1", .msg⟩) (pair (σ22 ⟨"SNID", .msg⟩) (σ22 ⟨"supi_relay", .msg⟩))))) := (parts eq69.symm).2
    have eq71 : cls (pair (σ12 ⟨"RSC", .fresh⟩) (pair (σ12 ⟨"Nonce1", .msg⟩) (pair (pair (lit "5G") (σ12 ⟨"idSN", .msg⟩)) (σ12 ⟨"supi_relay", .fresh⟩)))) = cls (pair (σ22 ⟨"RSC", .msg⟩) (pair (σ22 ⟨"Nonce1", .msg⟩) (pair (σ22 ⟨"SNID", .msg⟩) (σ22 ⟨"supi_relay", .msg⟩)))) := (parts eq70).2
    have eq72 : cls (pair (σ12 ⟨"Nonce1", .msg⟩) (pair (pair (lit "5G") (σ12 ⟨"idSN", .msg⟩)) (σ12 ⟨"supi_relay", .fresh⟩))) = cls (pair (σ22 ⟨"Nonce1", .msg⟩) (pair (σ22 ⟨"SNID", .msg⟩) (σ22 ⟨"supi_relay", .msg⟩))) := (parts eq71).2
    have eq73 : cls (pair (pair (lit "5G") (σ12 ⟨"idSN", .msg⟩)) (σ12 ⟨"supi_relay", .fresh⟩)) = cls (pair (σ22 ⟨"SNID", .msg⟩) (σ22 ⟨"supi_relay", .msg⟩)) := (parts eq72).2
    have eq74 : cls (σ12 ⟨"supi_relay", .fresh⟩) = cls (σ22 ⟨"supi_relay", .msg⟩) := (parts eq73).2
    have field75 := congrArg (fun xs : List Q => xs[7]?) args18
    change some (cls (σ18 ⟨"cid", .fresh⟩)) = some (cls (σ10 ⟨"cid", .fresh⟩)) at field75
    have eq77 : cls (σ18 ⟨"cid", .fresh⟩) = cls (σ10 ⟨"cid", .fresh⟩) := Option.some.inj field75
    have field78 := congrArg (fun xs : List Q => xs[7]?) args10
    change some (cls (σ10 ⟨"cid", .fresh⟩)) = some (cls (σ6 ⟨"cid", .fresh⟩)) at field78
    have eq80 : cls (σ10 ⟨"cid", .fresh⟩) = cls (σ6 ⟨"cid", .fresh⟩) := Option.some.inj field78
    have field81 := congrArg (fun xs : List Q => xs[7]?) args6
    change some (cls (σ6 ⟨"cid", .fresh⟩)) = some (cls (σ4 ⟨"cid", .fresh⟩)) at field81
    have eq83 : cls (σ6 ⟨"cid", .fresh⟩) = cls (σ4 ⟨"cid", .fresh⟩) := Option.some.inj field81
    have field84 := congrArg (fun xs : List Q => xs[0]?) args7
    change some (cls (σ7 ⟨"cid", .fresh⟩)) = some (cls (σ4 ⟨"cid", .fresh⟩)) at field84
    have eq86 : cls (σ7 ⟨"cid", .fresh⟩) = cls (σ4 ⟨"cid", .fresh⟩) := Option.some.inj field84
    have field87 := congrArg (fun xs : List Q => xs[10]?) args12
    change some (cls (σ12 ⟨"cid", .fresh⟩)) = some (cls (σ7 ⟨"cid", .fresh⟩)) at field87
    have eq89 : cls (σ12 ⟨"cid", .fresh⟩) = cls (σ7 ⟨"cid", .fresh⟩) := Option.some.inj field87
    have field90 := congrArg (fun xs : List Q => xs[0]?) args22
    change some (cls (σ22 ⟨"cid", .fresh⟩)) = some (cls (σ12 ⟨"cid", .fresh⟩)) at field90
    have eq92 : cls (σ22 ⟨"cid", .fresh⟩) = cls (σ12 ⟨"cid", .fresh⟩) := Option.some.inj field90
    have eq93 : cls (σ18 ⟨"cid", .fresh⟩) = cls (σ22 ⟨"cid", .fresh⟩) := (((((eq77.trans eq80).trans eq83).trans eq86.symm).trans eq89.symm).trans eq92.symm)
    have same18_22 := fire18.sameAllocation fire22 valid (by decide +kernel) eq93 (List.getElem_mem (n := 1) (by change 1 < 4; decide)) (List.getElem_mem (n := 1) (by change 1 < 4; decide))
    have project95 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[2]?.bind (fun (f : GFact FV PV E) => f.args[1]?)) same18_22
    change some (cls (σ18 ⟨"supi_relay", .msg⟩)) = some (cls (σ22 ⟨"supi_relay", .msg⟩)) at project95
    have eq97 : cls (σ18 ⟨"supi_relay", .msg⟩) = cls (σ22 ⟨"supi_relay", .msg⟩) := Option.some.inj project95
    have field98 := congrArg (fun xs : List Q => xs[3]?) args18
    change some (cls (σ18 ⟨"supi_relay", .msg⟩)) = some (cls (σ10 ⟨"supi_relay", .msg⟩)) at field98
    have eq100 : cls (σ18 ⟨"supi_relay", .msg⟩) = cls (σ10 ⟨"supi_relay", .msg⟩) := Option.some.inj field98
    have field101 := congrArg (fun xs : List Q => xs[3]?) args10
    change some (cls (σ10 ⟨"supi_relay", .msg⟩)) = some (cls (σ6 ⟨"supi_relay", .msg⟩)) at field101
    have eq103 : cls (σ10 ⟨"supi_relay", .msg⟩) = cls (σ6 ⟨"supi_relay", .msg⟩) := Option.some.inj field101
    have field104 := congrArg (fun xs : List Q => xs[3]?) args6
    change some (cls (σ6 ⟨"supi_relay", .msg⟩)) = some (cls (σ4 ⟨"supi_relay", .msg⟩)) at field104
    have eq106 : cls (σ6 ⟨"supi_relay", .msg⟩) = cls (σ4 ⟨"supi_relay", .msg⟩) := Option.some.inj field104
    have field107 := congrArg (fun xs : List Q => xs[2]?) args4
    change some (cls (σ4 ⟨"supi_relay", .msg⟩)) = some (cls (σ2 ⟨"supi_relay", .fresh⟩)) at field107
    have eq109 : cls (σ4 ⟨"supi_relay", .msg⟩) = cls (σ2 ⟨"supi_relay", .fresh⟩) := Option.some.inj field107
    have field110 := congrArg (fun xs : List Q => xs[6]?) args2
    change some (cls (σ2 ⟨"supi_relay", .fresh⟩)) = some (cls (σ1 ⟨"supi_relay", .fresh⟩)) at field110
    have eq112 : cls (σ2 ⟨"supi_relay", .fresh⟩) = cls (σ1 ⟨"supi_relay", .fresh⟩) := Option.some.inj field110
    have field113 := congrArg (fun xs : List Q => xs[0]?) args1
    change some (cls (σ1 ⟨"supi_relay", .fresh⟩)) = some (cls msg_a) at field113
    have eq115 : cls (σ1 ⟨"supi_relay", .fresh⟩) = cls msg_a := Option.some.inj field113
    have eq116 : cls (σ7 ⟨"supi_relay", .fresh⟩) = cls msg_a := ((((((((eq66.symm.trans eq74).trans eq97.symm).trans eq100).trans eq103).trans eq106).trans eq109).trans eq112).trans eq115)
    have witness := (fire7.firingAt valid).action sourceTheory.rules[30].actions[7] (List.getElem_mem ..)
    change ex.trace.actionOccursAt ⟨"Running",false,[cls (σ7 ⟨"idHN", .fresh⟩), cls (σ7 ⟨"supi_relay", .fresh⟩), cls (pair (lit "relay") (pair (lit "HN") (pair (lit "RSC") (σ7 ⟨"RSC", .msg⟩))))]⟩ ((i7+1 : Nat) : Rat) at witness
    have argsEq : [cls (σ7 ⟨"idHN", .fresh⟩), cls (σ7 ⟨"supi_relay", .fresh⟩), cls (pair (lit "relay") (pair (lit "HN") (pair (lit "RSC") (σ7 ⟨"RSC", .msg⟩))))] = [cls msg_b, cls msg_a, cls (pair (lit "relay") (pair (lit "HN") (pair (lit "RSC") (σ7 ⟨"RSC", .msg⟩))))] := (congr (congrArg List.cons eq63) (congr (congrArg List.cons eq116) (congr (congrArg List.cons rfl) rfl)))
    rw [argsEq] at witness
    exact ⟨(pair (lit "relay") (pair (lit "HN") (pair (lit "RSC") (σ7 ⟨"RSC", .msg⟩)))), (sourceTheory.built_term (by intro h; contradiction) fire7.sorted (.app "pair" [(.pub "relay"), (.app "pair" [(.pub "HN"), (.app "pair" [(.pub "RSC"), (.var ⟨"RSC", .msg⟩)])])]) (by decide +kernel)), ((i7+1 : Nat) : Rat), witness⟩
  · obtain ⟨ep,member,σ2,i2,lt2,fire2,fact2⟩ := fire1.origin valid sourceTheory.rules[35].premises[0] (List.getElem_mem ..)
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
    obtain ⟨ep,member,σ7,i7,lt7,fire7,args7⟩ := sessionTransmission valid broken fire4 sourceTheory.rules[31].premises[1] (List.getElem_mem ..) rfl
      "ProseAuthenticateResponse2" (pair (σ4 ⟨"CP_PRUKID", .msg⟩) (pair (σ4 ⟨"K_NRprose", .msg⟩) (σ4 ⟨"Nonce2", .fresh⟩))) rfl
    change ep ∈ [(sourceTheory.rules[30], sourceTheory.rules[30].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨ep,member,σ8,i8,lt8,fire8,fact8⟩ := fire5.origin valid sourceTheory.rules[23].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[19], sourceTheory.rules[19].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args8 := congrArg (fun f : GFact FV PV E => f.args) fact8
    obtain ⟨ep,member,σ10,i10,lt10,fire10,fact10⟩ := fire6.origin valid sourceTheory.rules[28].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[22], sourceTheory.rules[22].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args10 := congrArg (fun f : GFact FV PV E => f.args) fact10
    obtain ⟨ep,member,σ12,i12,lt12,fire12,fact12⟩ := fire7.origin valid sourceTheory.rules[30].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[21], sourceTheory.rules[21].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args12 := congrArg (fun f : GFact FV PV E => f.args) fact12
    obtain ⟨ep,member,σ18,i18,lt18,fire18,fact18⟩ := fire10.origin valid sourceTheory.rules[22].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[20], sourceTheory.rules[20].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args18 := congrArg (fun f : GFact FV PV E => f.args) fact18
    obtain ⟨ep,member,σ22,i22,lt22,fire22,args22⟩ := sessionTransmission valid broken fire12 sourceTheory.rules[21].premises[1] (List.getElem_mem ..) rfl
      "ProseAuthenticateRequest" (pair (pair (.app "aenc" [(pair (σ12 ⟨"supi", .fresh⟩) (σ12 ⟨"R", .fresh⟩)), (.app "pk" [(σ12 ⟨"sk_HN", .fresh⟩)])]) (σ12 ⟨"idHN", .fresh⟩)) (pair (σ12 ⟨"RSC", .fresh⟩) (pair (σ12 ⟨"Nonce1", .msg⟩) (pair (pair (lit "5G") (σ12 ⟨"idSN", .msg⟩)) (σ12 ⟨"supi_relay", .fresh⟩))))) rfl
    change ep ∈ [(sourceTheory.rules[20], sourceTheory.rules[20].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨ep,member,σ37,i37,lt37,fire37,args37⟩ := sessionTransmission valid broken fire18 sourceTheory.rules[20].premises[3] (List.getElem_mem ..) rfl
      "relaykeyrequest" (pair (σ18 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ18 ⟨"supi", .fresh⟩) (σ18 ⟨"R", .fresh⟩)), (σ18 ⟨"pk_HN", .msg⟩)]) (σ18 ⟨"idHN", .fresh⟩)) (pair (σ18 ⟨"RSC", .msg⟩) (σ18 ⟨"Nonce1", .msg⟩)))) rfl
    change ep ∈ [(sourceTheory.rules[19], sourceTheory.rules[19].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    have field0 := congrArg (fun xs : List Q => xs[1]?) args7
    change some (cls (σ7 ⟨"idHN", .fresh⟩)) = some (cls (σ4 ⟨"idHN", .msg⟩)) at field0
    have eq2 : cls (σ7 ⟨"idHN", .fresh⟩) = cls (σ4 ⟨"idHN", .msg⟩) := Option.some.inj field0
    have field3 := congrArg (fun xs : List Q => xs[4]?) args6
    change some (cls (σ6 ⟨"idHN", .msg⟩)) = some (cls (σ4 ⟨"idHN", .msg⟩)) at field3
    have eq5 : cls (σ6 ⟨"idHN", .msg⟩) = cls (σ4 ⟨"idHN", .msg⟩) := Option.some.inj field3
    have field6 := congrArg (fun xs : List Q => xs[4]?) args10
    change some (cls (σ10 ⟨"idHN", .msg⟩)) = some (cls (σ6 ⟨"idHN", .msg⟩)) at field6
    have eq8 : cls (σ10 ⟨"idHN", .msg⟩) = cls (σ6 ⟨"idHN", .msg⟩) := Option.some.inj field6
    have field9 := congrArg (fun xs : List Q => xs[4]?) args18
    change some (cls (σ18 ⟨"idHN", .fresh⟩)) = some (cls (σ10 ⟨"idHN", .msg⟩)) at field9
    have eq11 : cls (σ18 ⟨"idHN", .fresh⟩) = cls (σ10 ⟨"idHN", .msg⟩) := Option.some.inj field9
    have field12 := congrArg (fun xs : List Q => xs[3]?) args37
    change some (cls (pair (lit "relaykeyrequest") (pair (σ37 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ37 ⟨"supi", .fresh⟩) (σ37 ⟨"R", .fresh⟩)), (σ37 ⟨"pk_HN", .msg⟩)]) (σ37 ⟨"idHN", .fresh⟩)) (pair (σ37 ⟨"RSC", .fresh⟩) (σ37 ⟨"Nonce1", .msg⟩)))))) = some (cls (pair (lit "relaykeyrequest") (pair (σ18 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ18 ⟨"supi", .fresh⟩) (σ18 ⟨"R", .fresh⟩)), (σ18 ⟨"pk_HN", .msg⟩)]) (σ18 ⟨"idHN", .fresh⟩)) (pair (σ18 ⟨"RSC", .msg⟩) (σ18 ⟨"Nonce1", .msg⟩)))))) at field12
    have eq14 : cls (pair (lit "relaykeyrequest") (pair (σ37 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ37 ⟨"supi", .fresh⟩) (σ37 ⟨"R", .fresh⟩)), (σ37 ⟨"pk_HN", .msg⟩)]) (σ37 ⟨"idHN", .fresh⟩)) (pair (σ37 ⟨"RSC", .fresh⟩) (σ37 ⟨"Nonce1", .msg⟩))))) = cls (pair (lit "relaykeyrequest") (pair (σ18 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ18 ⟨"supi", .fresh⟩) (σ18 ⟨"R", .fresh⟩)), (σ18 ⟨"pk_HN", .msg⟩)]) (σ18 ⟨"idHN", .fresh⟩)) (pair (σ18 ⟨"RSC", .msg⟩) (σ18 ⟨"Nonce1", .msg⟩))))) := Option.some.inj field12
    have eq15 : cls (pair (σ18 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ18 ⟨"supi", .fresh⟩) (σ18 ⟨"R", .fresh⟩)), (σ18 ⟨"pk_HN", .msg⟩)]) (σ18 ⟨"idHN", .fresh⟩)) (pair (σ18 ⟨"RSC", .msg⟩) (σ18 ⟨"Nonce1", .msg⟩)))) = cls (pair (σ37 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ37 ⟨"supi", .fresh⟩) (σ37 ⟨"R", .fresh⟩)), (σ37 ⟨"pk_HN", .msg⟩)]) (σ37 ⟨"idHN", .fresh⟩)) (pair (σ37 ⟨"RSC", .fresh⟩) (σ37 ⟨"Nonce1", .msg⟩)))) := (parts eq14.symm).2
    have eq16 : cls (pair (pair (.app "aenc" [(pair (σ18 ⟨"supi", .fresh⟩) (σ18 ⟨"R", .fresh⟩)), (σ18 ⟨"pk_HN", .msg⟩)]) (σ18 ⟨"idHN", .fresh⟩)) (pair (σ18 ⟨"RSC", .msg⟩) (σ18 ⟨"Nonce1", .msg⟩))) = cls (pair (pair (.app "aenc" [(pair (σ37 ⟨"supi", .fresh⟩) (σ37 ⟨"R", .fresh⟩)), (σ37 ⟨"pk_HN", .msg⟩)]) (σ37 ⟨"idHN", .fresh⟩)) (pair (σ37 ⟨"RSC", .fresh⟩) (σ37 ⟨"Nonce1", .msg⟩))) := (parts eq15).2
    have eq17 : cls (pair (.app "aenc" [(pair (σ18 ⟨"supi", .fresh⟩) (σ18 ⟨"R", .fresh⟩)), (σ18 ⟨"pk_HN", .msg⟩)]) (σ18 ⟨"idHN", .fresh⟩)) = cls (pair (.app "aenc" [(pair (σ37 ⟨"supi", .fresh⟩) (σ37 ⟨"R", .fresh⟩)), (σ37 ⟨"pk_HN", .msg⟩)]) (σ37 ⟨"idHN", .fresh⟩)) := (parts eq16).1
    have eq18 : cls (σ18 ⟨"idHN", .fresh⟩) = cls (σ37 ⟨"idHN", .fresh⟩) := (parts eq17).2
    have field19 := congrArg (fun xs : List Q => xs[0]?) args8
    change some (cls (σ8 ⟨"transactionid", .fresh⟩)) = some (cls (σ5 ⟨"transactionid", .fresh⟩)) at field19
    have eq21 : cls (σ8 ⟨"transactionid", .fresh⟩) = cls (σ5 ⟨"transactionid", .fresh⟩) := Option.some.inj field19
    have field22 := congrArg (fun xs : List Q => xs[0]?) args5
    change some (cls (σ5 ⟨"transactionid", .fresh⟩)) = some (cls (σ3 ⟨"transactionid", .fresh⟩)) at field22
    have eq24 : cls (σ5 ⟨"transactionid", .fresh⟩) = cls (σ3 ⟨"transactionid", .fresh⟩) := Option.some.inj field22
    have field25 := congrArg (fun xs : List Q => xs[0]?) args3
    change some (cls (σ3 ⟨"transactionid", .fresh⟩)) = some (cls (σ2 ⟨"transactionid", .fresh⟩)) at field25
    have eq27 : cls (σ3 ⟨"transactionid", .fresh⟩) = cls (σ2 ⟨"transactionid", .fresh⟩) := Option.some.inj field25
    have field28 := congrArg (fun xs : List Q => xs[0]?) args4
    change some (cls (σ4 ⟨"transactionid", .msg⟩)) = some (cls (σ2 ⟨"transactionid", .fresh⟩)) at field28
    have eq30 : cls (σ4 ⟨"transactionid", .msg⟩) = cls (σ2 ⟨"transactionid", .fresh⟩) := Option.some.inj field28
    have field31 := congrArg (fun xs : List Q => xs[0]?) args6
    change some (cls (σ6 ⟨"transactionid", .msg⟩)) = some (cls (σ4 ⟨"transactionid", .msg⟩)) at field31
    have eq33 : cls (σ6 ⟨"transactionid", .msg⟩) = cls (σ4 ⟨"transactionid", .msg⟩) := Option.some.inj field31
    have field34 := congrArg (fun xs : List Q => xs[0]?) args10
    change some (cls (σ10 ⟨"transactionid", .msg⟩)) = some (cls (σ6 ⟨"transactionid", .msg⟩)) at field34
    have eq36 : cls (σ10 ⟨"transactionid", .msg⟩) = cls (σ6 ⟨"transactionid", .msg⟩) := Option.some.inj field34
    have field37 := congrArg (fun xs : List Q => xs[0]?) args18
    change some (cls (σ18 ⟨"transactionid", .msg⟩)) = some (cls (σ10 ⟨"transactionid", .msg⟩)) at field37
    have eq39 : cls (σ18 ⟨"transactionid", .msg⟩) = cls (σ10 ⟨"transactionid", .msg⟩) := Option.some.inj field37
    have field40 := congrArg (fun xs : List Q => xs[0]?) args37
    change some (cls (σ37 ⟨"transactionid", .fresh⟩)) = some (cls (σ18 ⟨"transactionid", .msg⟩)) at field40
    have eq42 : cls (σ37 ⟨"transactionid", .fresh⟩) = cls (σ18 ⟨"transactionid", .msg⟩) := Option.some.inj field40
    have eq43 : cls (σ8 ⟨"transactionid", .fresh⟩) = cls (σ37 ⟨"transactionid", .fresh⟩) := (((((((eq21.trans eq24).trans eq27).trans eq30.symm).trans eq33.symm).trans eq36.symm).trans eq39.symm).trans eq42.symm)
    have same8_37 := fire8.sameAllocation fire37 valid (by decide +kernel) eq43 (List.getElem_mem (n := 0) (by change 0 < 4; decide)) (List.getElem_mem (n := 0) (by change 0 < 4; decide))
    have project45 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind (fun (f : GFact FV PV E) => f.args[5]?)) same8_37
    change some (cls (σ8 ⟨"idHN", .fresh⟩)) = some (cls (σ37 ⟨"idHN", .fresh⟩)) at project45
    have eq47 : cls (σ8 ⟨"idHN", .fresh⟩) = cls (σ37 ⟨"idHN", .fresh⟩) := Option.some.inj project45
    have field48 := congrArg (fun xs : List Q => xs[5]?) args8
    change some (cls (σ8 ⟨"idHN", .fresh⟩)) = some (cls (σ5 ⟨"idHN", .msg⟩)) at field48
    have eq50 : cls (σ8 ⟨"idHN", .fresh⟩) = cls (σ5 ⟨"idHN", .msg⟩) := Option.some.inj field48
    have field51 := congrArg (fun xs : List Q => xs[5]?) args5
    change some (cls (σ5 ⟨"idHN", .msg⟩)) = some (cls (σ3 ⟨"idHN", .fresh⟩)) at field51
    have eq53 : cls (σ5 ⟨"idHN", .msg⟩) = cls (σ3 ⟨"idHN", .fresh⟩) := Option.some.inj field51
    have field54 := congrArg (fun xs : List Q => xs[5]?) args3
    change some (cls (σ3 ⟨"idHN", .fresh⟩)) = some (cls (σ2 ⟨"idHN", .msg⟩)) at field54
    have eq56 : cls (σ3 ⟨"idHN", .fresh⟩) = cls (σ2 ⟨"idHN", .msg⟩) := Option.some.inj field54
    have field57 := congrArg (fun xs : List Q => xs[5]?) args2
    change some (cls (σ2 ⟨"idHN", .msg⟩)) = some (cls (σ1 ⟨"idHN", .msg⟩)) at field57
    have eq59 : cls (σ2 ⟨"idHN", .msg⟩) = cls (σ1 ⟨"idHN", .msg⟩) := Option.some.inj field57
    have field60 := congrArg (fun xs : List Q => xs[1]?) args1
    change some (cls (σ1 ⟨"idHN", .msg⟩)) = some (cls msg_b) at field60
    have eq62 : cls (σ1 ⟨"idHN", .msg⟩) = cls msg_b := Option.some.inj field60
    have eq63 : cls (σ7 ⟨"idHN", .fresh⟩) = cls msg_b := ((((((((((eq2.trans eq5.symm).trans eq8.symm).trans eq11.symm).trans eq18).trans eq47.symm).trans eq50).trans eq53).trans eq56).trans eq59).trans eq62)
    have field64 := congrArg (fun xs : List Q => xs[2]?) args12
    change some (cls (σ12 ⟨"supi_relay", .fresh⟩)) = some (cls (σ7 ⟨"supi_relay", .fresh⟩)) at field64
    have eq66 : cls (σ12 ⟨"supi_relay", .fresh⟩) = cls (σ7 ⟨"supi_relay", .fresh⟩) := Option.some.inj field64
    have field67 := congrArg (fun xs : List Q => xs[3]?) args22
    change some (cls (pair (lit "ProseAuthenticateRequest") (pair (pair (.app "aenc" [(pair (σ22 ⟨"supi", .fresh⟩) (σ22 ⟨"R", .fresh⟩)), (σ22 ⟨"pk_HN", .msg⟩)]) (σ22 ⟨"idHN", .fresh⟩)) (pair (σ22 ⟨"RSC", .msg⟩) (pair (σ22 ⟨"Nonce1", .msg⟩) (pair (σ22 ⟨"SNID", .msg⟩) (σ22 ⟨"supi_relay", .msg⟩))))))) = some (cls (pair (lit "ProseAuthenticateRequest") (pair (pair (.app "aenc" [(pair (σ12 ⟨"supi", .fresh⟩) (σ12 ⟨"R", .fresh⟩)), (.app "pk" [(σ12 ⟨"sk_HN", .fresh⟩)])]) (σ12 ⟨"idHN", .fresh⟩)) (pair (σ12 ⟨"RSC", .fresh⟩) (pair (σ12 ⟨"Nonce1", .msg⟩) (pair (pair (lit "5G") (σ12 ⟨"idSN", .msg⟩)) (σ12 ⟨"supi_relay", .fresh⟩))))))) at field67
    have eq69 : cls (pair (lit "ProseAuthenticateRequest") (pair (pair (.app "aenc" [(pair (σ22 ⟨"supi", .fresh⟩) (σ22 ⟨"R", .fresh⟩)), (σ22 ⟨"pk_HN", .msg⟩)]) (σ22 ⟨"idHN", .fresh⟩)) (pair (σ22 ⟨"RSC", .msg⟩) (pair (σ22 ⟨"Nonce1", .msg⟩) (pair (σ22 ⟨"SNID", .msg⟩) (σ22 ⟨"supi_relay", .msg⟩)))))) = cls (pair (lit "ProseAuthenticateRequest") (pair (pair (.app "aenc" [(pair (σ12 ⟨"supi", .fresh⟩) (σ12 ⟨"R", .fresh⟩)), (.app "pk" [(σ12 ⟨"sk_HN", .fresh⟩)])]) (σ12 ⟨"idHN", .fresh⟩)) (pair (σ12 ⟨"RSC", .fresh⟩) (pair (σ12 ⟨"Nonce1", .msg⟩) (pair (pair (lit "5G") (σ12 ⟨"idSN", .msg⟩)) (σ12 ⟨"supi_relay", .fresh⟩)))))) := Option.some.inj field67
    have eq70 : cls (pair (pair (.app "aenc" [(pair (σ12 ⟨"supi", .fresh⟩) (σ12 ⟨"R", .fresh⟩)), (.app "pk" [(σ12 ⟨"sk_HN", .fresh⟩)])]) (σ12 ⟨"idHN", .fresh⟩)) (pair (σ12 ⟨"RSC", .fresh⟩) (pair (σ12 ⟨"Nonce1", .msg⟩) (pair (pair (lit "5G") (σ12 ⟨"idSN", .msg⟩)) (σ12 ⟨"supi_relay", .fresh⟩))))) = cls (pair (pair (.app "aenc" [(pair (σ22 ⟨"supi", .fresh⟩) (σ22 ⟨"R", .fresh⟩)), (σ22 ⟨"pk_HN", .msg⟩)]) (σ22 ⟨"idHN", .fresh⟩)) (pair (σ22 ⟨"RSC", .msg⟩) (pair (σ22 ⟨"Nonce1", .msg⟩) (pair (σ22 ⟨"SNID", .msg⟩) (σ22 ⟨"supi_relay", .msg⟩))))) := (parts eq69.symm).2
    have eq71 : cls (pair (σ12 ⟨"RSC", .fresh⟩) (pair (σ12 ⟨"Nonce1", .msg⟩) (pair (pair (lit "5G") (σ12 ⟨"idSN", .msg⟩)) (σ12 ⟨"supi_relay", .fresh⟩)))) = cls (pair (σ22 ⟨"RSC", .msg⟩) (pair (σ22 ⟨"Nonce1", .msg⟩) (pair (σ22 ⟨"SNID", .msg⟩) (σ22 ⟨"supi_relay", .msg⟩)))) := (parts eq70).2
    have eq72 : cls (pair (σ12 ⟨"Nonce1", .msg⟩) (pair (pair (lit "5G") (σ12 ⟨"idSN", .msg⟩)) (σ12 ⟨"supi_relay", .fresh⟩))) = cls (pair (σ22 ⟨"Nonce1", .msg⟩) (pair (σ22 ⟨"SNID", .msg⟩) (σ22 ⟨"supi_relay", .msg⟩))) := (parts eq71).2
    have eq73 : cls (pair (pair (lit "5G") (σ12 ⟨"idSN", .msg⟩)) (σ12 ⟨"supi_relay", .fresh⟩)) = cls (pair (σ22 ⟨"SNID", .msg⟩) (σ22 ⟨"supi_relay", .msg⟩)) := (parts eq72).2
    have eq74 : cls (σ12 ⟨"supi_relay", .fresh⟩) = cls (σ22 ⟨"supi_relay", .msg⟩) := (parts eq73).2
    have field75 := congrArg (fun xs : List Q => xs[7]?) args18
    change some (cls (σ18 ⟨"cid", .fresh⟩)) = some (cls (σ10 ⟨"cid", .fresh⟩)) at field75
    have eq77 : cls (σ18 ⟨"cid", .fresh⟩) = cls (σ10 ⟨"cid", .fresh⟩) := Option.some.inj field75
    have field78 := congrArg (fun xs : List Q => xs[7]?) args10
    change some (cls (σ10 ⟨"cid", .fresh⟩)) = some (cls (σ6 ⟨"cid", .fresh⟩)) at field78
    have eq80 : cls (σ10 ⟨"cid", .fresh⟩) = cls (σ6 ⟨"cid", .fresh⟩) := Option.some.inj field78
    have field81 := congrArg (fun xs : List Q => xs[7]?) args6
    change some (cls (σ6 ⟨"cid", .fresh⟩)) = some (cls (σ4 ⟨"cid", .fresh⟩)) at field81
    have eq83 : cls (σ6 ⟨"cid", .fresh⟩) = cls (σ4 ⟨"cid", .fresh⟩) := Option.some.inj field81
    have field84 := congrArg (fun xs : List Q => xs[0]?) args7
    change some (cls (σ7 ⟨"cid", .fresh⟩)) = some (cls (σ4 ⟨"cid", .fresh⟩)) at field84
    have eq86 : cls (σ7 ⟨"cid", .fresh⟩) = cls (σ4 ⟨"cid", .fresh⟩) := Option.some.inj field84
    have field87 := congrArg (fun xs : List Q => xs[10]?) args12
    change some (cls (σ12 ⟨"cid", .fresh⟩)) = some (cls (σ7 ⟨"cid", .fresh⟩)) at field87
    have eq89 : cls (σ12 ⟨"cid", .fresh⟩) = cls (σ7 ⟨"cid", .fresh⟩) := Option.some.inj field87
    have field90 := congrArg (fun xs : List Q => xs[0]?) args22
    change some (cls (σ22 ⟨"cid", .fresh⟩)) = some (cls (σ12 ⟨"cid", .fresh⟩)) at field90
    have eq92 : cls (σ22 ⟨"cid", .fresh⟩) = cls (σ12 ⟨"cid", .fresh⟩) := Option.some.inj field90
    have eq93 : cls (σ18 ⟨"cid", .fresh⟩) = cls (σ22 ⟨"cid", .fresh⟩) := (((((eq77.trans eq80).trans eq83).trans eq86.symm).trans eq89.symm).trans eq92.symm)
    have same18_22 := fire18.sameAllocation fire22 valid (by decide +kernel) eq93 (List.getElem_mem (n := 1) (by change 1 < 4; decide)) (List.getElem_mem (n := 1) (by change 1 < 4; decide))
    have project95 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[2]?.bind (fun (f : GFact FV PV E) => f.args[1]?)) same18_22
    change some (cls (σ18 ⟨"supi_relay", .msg⟩)) = some (cls (σ22 ⟨"supi_relay", .msg⟩)) at project95
    have eq97 : cls (σ18 ⟨"supi_relay", .msg⟩) = cls (σ22 ⟨"supi_relay", .msg⟩) := Option.some.inj project95
    have field98 := congrArg (fun xs : List Q => xs[3]?) args18
    change some (cls (σ18 ⟨"supi_relay", .msg⟩)) = some (cls (σ10 ⟨"supi_relay", .msg⟩)) at field98
    have eq100 : cls (σ18 ⟨"supi_relay", .msg⟩) = cls (σ10 ⟨"supi_relay", .msg⟩) := Option.some.inj field98
    have field101 := congrArg (fun xs : List Q => xs[3]?) args10
    change some (cls (σ10 ⟨"supi_relay", .msg⟩)) = some (cls (σ6 ⟨"supi_relay", .msg⟩)) at field101
    have eq103 : cls (σ10 ⟨"supi_relay", .msg⟩) = cls (σ6 ⟨"supi_relay", .msg⟩) := Option.some.inj field101
    have field104 := congrArg (fun xs : List Q => xs[3]?) args6
    change some (cls (σ6 ⟨"supi_relay", .msg⟩)) = some (cls (σ4 ⟨"supi_relay", .msg⟩)) at field104
    have eq106 : cls (σ6 ⟨"supi_relay", .msg⟩) = cls (σ4 ⟨"supi_relay", .msg⟩) := Option.some.inj field104
    have field107 := congrArg (fun xs : List Q => xs[2]?) args4
    change some (cls (σ4 ⟨"supi_relay", .msg⟩)) = some (cls (σ2 ⟨"supi_relay", .fresh⟩)) at field107
    have eq109 : cls (σ4 ⟨"supi_relay", .msg⟩) = cls (σ2 ⟨"supi_relay", .fresh⟩) := Option.some.inj field107
    have field110 := congrArg (fun xs : List Q => xs[6]?) args2
    change some (cls (σ2 ⟨"supi_relay", .fresh⟩)) = some (cls (σ1 ⟨"supi_relay", .fresh⟩)) at field110
    have eq112 : cls (σ2 ⟨"supi_relay", .fresh⟩) = cls (σ1 ⟨"supi_relay", .fresh⟩) := Option.some.inj field110
    have field113 := congrArg (fun xs : List Q => xs[0]?) args1
    change some (cls (σ1 ⟨"supi_relay", .fresh⟩)) = some (cls msg_a) at field113
    have eq115 : cls (σ1 ⟨"supi_relay", .fresh⟩) = cls msg_a := Option.some.inj field113
    have eq116 : cls (σ7 ⟨"supi_relay", .fresh⟩) = cls msg_a := ((((((((eq66.symm.trans eq74).trans eq97.symm).trans eq100).trans eq103).trans eq106).trans eq109).trans eq112).trans eq115)
    have witness := (fire7.firingAt valid).action sourceTheory.rules[30].actions[7] (List.getElem_mem ..)
    change ex.trace.actionOccursAt ⟨"Running",false,[cls (σ7 ⟨"idHN", .fresh⟩), cls (σ7 ⟨"supi_relay", .fresh⟩), cls (pair (lit "relay") (pair (lit "HN") (pair (lit "RSC") (σ7 ⟨"RSC", .msg⟩))))]⟩ ((i7+1 : Nat) : Rat) at witness
    have argsEq : [cls (σ7 ⟨"idHN", .fresh⟩), cls (σ7 ⟨"supi_relay", .fresh⟩), cls (pair (lit "relay") (pair (lit "HN") (pair (lit "RSC") (σ7 ⟨"RSC", .msg⟩))))] = [cls msg_b, cls msg_a, cls (pair (lit "relay") (pair (lit "HN") (pair (lit "RSC") (σ7 ⟨"RSC", .msg⟩))))] := (congr (congrArg List.cons eq63) (congr (congrArg List.cons eq116) (congr (congrArg List.cons rfl) rfl)))
    rw [argsEq] at witness
    exact ⟨(pair (lit "relay") (pair (lit "HN") (pair (lit "RSC") (σ7 ⟨"RSC", .msg⟩)))), (sourceTheory.built_term (by intro h; contradiction) fire7.sorted (.app "pair" [(.pub "relay"), (.app "pair" [(.pub "HN"), (.app "pair" [(.pub "RSC"), (.var ⟨"RSC", .msg⟩)])])]) (by decide +kernel)), ((i7+1 : Nat) : Rat), witness⟩

#tamarin_check_axioms proof
end CP_5G_Prose_authentication_protocol.weakagreement_relay_HN_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
