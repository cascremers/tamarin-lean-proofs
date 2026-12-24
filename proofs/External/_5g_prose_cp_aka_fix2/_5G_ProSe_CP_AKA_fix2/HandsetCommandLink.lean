import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.RelayCompletion
import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.CommandAuthentication

namespace CP_5G_Prose_authentication_protocol.HandsetCommandLink
open Tamarin.Semantics CorpusLarge.Prose CorpusLarge.Prose.Derivation
abbrev m := Variant.cp
abbrev T := m.theory
abbrev R := T.rules
abbrev E := m.equations
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384

/-- Fields shared by the two source rule instances. -/
structure Fields (τ σ : GSubst FV PV) : Prop where
  actor : m.cls (fr τ "supi_relay") = m.cls (fr σ "supi_relay")
  peer : m.cls (fr τ "supi") = m.cls (fr σ "supi")
  K_sessID : m.cls (pair (fr τ "LSB_KsessID") (fr τ "MSB_KsessID")) = m.cls (v σ "KsessID")
  K_relay_sess : m.cls (call "KDF" (v τ "K_NRprose") (pair (v τ "Nonce1") (fr τ "Nonce2"))) = m.cls (v σ "K_relay_sess")
  K_relay_enc : m.cls (R[32].conclusions[0].args[17].inst τ) = m.cls (v σ "K_relay_enc")
  K_relay_int : m.cls (R[32].conclusions[0].args[18].inst τ) = m.cls (v σ "K_relay_int")
  CP_PRUKID : m.cls (v τ "CP_PRUKID") = m.cls (v σ "CP_PRUKID")
  RSC : m.cls (fr τ "RSC") = m.cls (fr σ "RSC")
  SeCap : m.cls (fr τ "SeCap") = m.cls (fr σ "SeCap")
  CPsecurity_policy : m.cls (fr τ "CP_Se_Po") = m.cls (fr σ "CP_Se_Po")
  K_NRprose : m.cls (v τ "K_NRprose") = m.cls (v σ "K_NRprose")

/-- Recover the peer firing and its matching event data. -/
theorem origin {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i1 σ1} (f1 : Execution.Fired T ex i1 R[36] σ1) (clean : NoChannelLeak m ex)
    (hidden : QuietHome m ex (m.cls (fr σ1 "idHN"))) :
    ∃ j τ, j < i1 ∧ Execution.Fired T ex j R[32] τ ∧ Fields τ σ1 := by
  obtain ⟨i4,σ4,lt4,f4,args4⟩ := RelayCompletion.relay valid f1 clean hidden
  obtain ⟨ep,he,σ6,i6,lt6,f6,fact6⟩ := f4.origin valid R[35].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[32],R[32].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args6 := congrArg (fun f : GFact FV PV E => f.args) fact6
  obtain ⟨ep,he,σ8,i8,lt8,f8,fact8⟩ := f6.origin valid R[32].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[26],R[26].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args8 := congrArg (fun f : GFact FV PV E => f.args) fact8
  have eq1 : m.cls (fr σ8 "supi_relay") = m.cls (fr σ6 "supi_relay") := Option.some.inj (col args8 6)
  obtain ⟨ep,he,σ12,i12,lt12,f12,fact12⟩ := f8.origin valid R[26].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[23],R[23].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args12 := congrArg (fun f : GFact FV PV E => f.args) fact12
  have eq2 : m.cls (fr σ12 "supi_relay") = m.cls (fr σ8 "supi_relay") := Option.some.inj (col args12 6)
  obtain ⟨ep,he,σ15,i15,lt15,f15,fact15⟩ := f12.origin valid R[23].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[19],R[19].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args15 := congrArg (fun f : GFact FV PV E => f.args) fact15
  have eq3 : m.cls (fr σ15 "supi_relay") = m.cls (fr σ12 "supi_relay") := Option.some.inj (col args15 6)
  obtain ⟨ep,he,σ21,i21,lt21,f21,fact21⟩ := f15.origin valid R[19].premises[3] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args21 := congrArg (fun f : GFact FV PV E => f.args) fact21
  have eq4 : m.cls (fr σ21 "supi_relay") = m.cls (fr σ15 "supi_relay") := Option.some.inj (col args21 1)
  obtain ⟨ep,he,σ3,i3,lt3,f3,fact3⟩ := f1.origin valid R[36].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args3 := congrArg (fun f : GFact FV PV E => f.args) fact3
  have eq5 : m.cls (fr σ3 "User_info_relay") = m.cls (fr σ1 "User_info_relay") := Option.some.inj (col args3 0)
  have eq6 : m.cls (pair (fr σ4 "User_info_relay") (v σ4 "KsessID")) = m.cls (pair (fr σ1 "User_info_relay") (v σ1 "KsessID")) := Option.some.inj (col args4 1)
  have eq7 : m.cls (fr σ1 "User_info_relay") = m.cls (fr σ4 "User_info_relay") := (AgreementEvents.parts m eq6.symm).1
  have eq8 : m.cls (fr σ6 "User_info_relay") = m.cls (fr σ4 "User_info_relay") := Option.some.inj (col args6 3)
  have eq9 : m.cls (fr σ8 "User_info_relay") = m.cls (fr σ6 "User_info_relay") := Option.some.inj (col args8 3)
  have eq10 : m.cls (fr σ12 "User_info_relay") = m.cls (fr σ8 "User_info_relay") := Option.some.inj (col args12 3)
  have eq11 : m.cls (fr σ15 "User_info_relay") = m.cls (fr σ12 "User_info_relay") := Option.some.inj (col args15 3)
  have eq12 : m.cls (fr σ21 "User_info_relay") = m.cls (fr σ15 "User_info_relay") := Option.some.inj (col args21 0)
  have eq13 : m.cls (fr σ3 "User_info_relay") = m.cls (fr σ21 "User_info_relay") := (eq5.trans (eq7.trans (eq8.symm.trans (eq9.symm.trans (eq10.symm.trans (eq11.symm.trans eq12.symm))))))
  have joined3_21 := f3.sameAllocation f21 valid (by decide +kernel) eq13 (List.getElem_mem (n := 0) (by change 0 < 3; decide)) (List.getElem_mem (n := 0) (by change 0 < 3; decide))
  have projection14 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[2]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined3_21
  change some (m.cls (fr σ3 "supi_relay")) = some (m.cls (fr σ21 "supi_relay")) at projection14
  have eq14 : m.cls (fr σ3 "supi_relay") = m.cls (fr σ21 "supi_relay") := Option.some.inj projection14
  have eq15 : m.cls (fr σ3 "supi_relay") = m.cls (fr σ1 "supi_relay") := Option.some.inj (col args3 1)
  have eq16 : m.cls (fr σ6 "supi_relay") = m.cls (fr σ1 "supi_relay") := (eq1.symm.trans (eq2.symm.trans (eq3.symm.trans (eq4.symm.trans (eq14.symm.trans eq15)))))
  have eq17 : m.cls (fr σ8 "supi") = m.cls (fr σ6 "supi") := Option.some.inj (col args8 2)
  have eq18 : m.cls (fr σ12 "supi") = m.cls (fr σ8 "supi") := Option.some.inj (col args12 2)
  have eq19 : m.cls (fr σ15 "supi") = m.cls (fr σ12 "supi") := Option.some.inj (col args15 2)
  obtain ⟨ep,he,σ9,i9,lt9,f9,args9⟩ := Path.sessionTransmission valid clean f6 R[32].premises[2] (List.getElem_mem ..) rfl
    "relaykeyresponse" (RelaySession.content R[32].premises[2] σ6) rfl
  change ep ∈ [(R[31],R[31].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,σ13,i13,lt13,f13,fact13⟩ := f9.origin valid R[31].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[28],R[28].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args13 := congrArg (fun f : GFact FV PV E => f.args) fact13
  obtain ⟨ep,he,σ17,i17,lt17,f17,fact17⟩ := f13.origin valid R[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[22],R[22].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args17 := congrArg (fun f : GFact FV PV E => f.args) fact17
  obtain ⟨ep,he,σ24,i24,lt24,f24,fact24⟩ := f17.origin valid R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args24 := congrArg (fun f : GFact FV PV E => f.args) fact24
  obtain ⟨ep,he,σ38,i38,lt38,f38,args38⟩ := Path.sessionTransmission valid clean f24 R[20].premises[3] (List.getElem_mem ..) rfl
    "relaykeyrequest" (RelaySession.content R[20].premises[3] σ24) rfl
  change ep ∈ [(R[19],R[19].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq20 : m.cls (fr σ15 "transactionid") = m.cls (fr σ12 "transactionid") := Option.some.inj (col args15 0)
  have eq21 : m.cls (fr σ12 "transactionid") = m.cls (fr σ8 "transactionid") := Option.some.inj (col args12 0)
  have eq22 : m.cls (fr σ8 "transactionid") = m.cls (fr σ6 "transactionid") := Option.some.inj (col args8 0)
  have eq23 : m.cls (v σ9 "transactionid") = m.cls (fr σ6 "transactionid") := Option.some.inj (col args9 0)
  have eq24 : m.cls (v σ13 "transactionid") = m.cls (v σ9 "transactionid") := Option.some.inj (col args13 0)
  have eq25 : m.cls (v σ17 "transactionid") = m.cls (v σ13 "transactionid") := Option.some.inj (col args17 0)
  have eq26 : m.cls (v σ24 "transactionid") = m.cls (v σ17 "transactionid") := Option.some.inj (col args24 0)
  have eq27 : m.cls (fr σ38 "transactionid") = m.cls (v σ24 "transactionid") := Option.some.inj (col args38 0)
  have eq28 : m.cls (fr σ15 "transactionid") = m.cls (fr σ38 "transactionid") := (eq20.trans (eq21.trans (eq22.trans (eq23.symm.trans (eq24.symm.trans (eq25.symm.trans (eq26.symm.trans eq27.symm)))))))
  have joined15_38 := f15.sameAllocation f38 valid (by decide +kernel) eq28 (List.getElem_mem (n := 0) (by change 0 < 4; decide)) (List.getElem_mem (n := 0) (by change 0 < 4; decide))
  have projection29 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[2]?) joined15_38
  change some (m.cls (fr σ15 "supi")) = some (m.cls (fr σ38 "supi")) at projection29
  have eq29 : m.cls (fr σ15 "supi") = m.cls (fr σ38 "supi") := Option.some.inj projection29
  have eq30 : m.cls (R[19].conclusions[1].args[3].inst σ38) = m.cls (R[20].premises[3].args[3].inst σ24) := Option.some.inj (col args38 3)
  have eq31 : m.cls (pair (v σ24 "transactionid") (pair (pair (call "aenc" (pair (fr σ24 "supi") (fr σ24 "R")) (v σ24 "pk_HN")) (fr σ24 "idHN")) (pair (v σ24 "RSC") (v σ24 "Nonce1")))) = m.cls (pair (fr σ38 "transactionid") (pair (pair (call "aenc" (pair (fr σ38 "supi") (fr σ38 "R")) (v σ38 "pk_HN")) (fr σ38 "idHN")) (pair (fr σ38 "RSC") (v σ38 "Nonce1")))) := (AgreementEvents.parts m eq30.symm).2
  have eq32 : m.cls (pair (pair (call "aenc" (pair (fr σ24 "supi") (fr σ24 "R")) (v σ24 "pk_HN")) (fr σ24 "idHN")) (pair (v σ24 "RSC") (v σ24 "Nonce1"))) = m.cls (pair (pair (call "aenc" (pair (fr σ38 "supi") (fr σ38 "R")) (v σ38 "pk_HN")) (fr σ38 "idHN")) (pair (fr σ38 "RSC") (v σ38 "Nonce1"))) := (AgreementEvents.parts m eq31).2
  have eq33 : m.cls (pair (call "aenc" (pair (fr σ24 "supi") (fr σ24 "R")) (v σ24 "pk_HN")) (fr σ24 "idHN")) = m.cls (pair (call "aenc" (pair (fr σ38 "supi") (fr σ38 "R")) (v σ38 "pk_HN")) (fr σ38 "idHN")) := (AgreementEvents.parts m eq32).1
  have eq34 : m.cls (call "aenc" (pair (fr σ24 "supi") (fr σ24 "R")) (v σ24 "pk_HN")) = m.cls (call "aenc" (pair (fr σ38 "supi") (fr σ38 "R")) (v σ38 "pk_HN")) := (AgreementEvents.parts m eq33).1
  have eq35 : m.cls (pair (fr σ24 "supi") (fr σ24 "R")) = m.cls (pair (fr σ38 "supi") (fr σ38 "R")) := TamarinDyLean.free_application_argument Path.sessionSig (f := "aenc") (xs := [(pair (fr σ24 "supi") (fr σ24 "R")),(v σ24 "pk_HN")]) (ys := [(pair (fr σ38 "supi") (fr σ38 "R")),(v σ38 "pk_HN")]) (by decide +kernel) (by decide : T.sig.hasSym "aenc" 2 = true) (by decide : T.sig.hasSym "aenc" 2 = true) eq34 0 rfl rfl (T.built_term (by intro h; contradiction) f24.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel)) (T.built_term (by intro h; contradiction) f38.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel))
  have eq36 : m.cls (fr σ24 "supi") = m.cls (fr σ38 "supi") := (AgreementEvents.parts m eq35).1
  obtain ⟨ep,he,σ14,i14,lt14,f14,args14⟩ := Path.sessionTransmission valid clean f9 R[31].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateResponse2" (RelaySession.content R[31].premises[1] σ9) rfl
  change ep ∈ [(R[30],R[30].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,σ19,i19,lt19,f19,fact19⟩ := f14.origin valid R[30].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[21],R[21].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args19 := congrArg (fun f : GFact FV PV E => f.args) fact19
  obtain ⟨ep,he,σ27,i27,lt27,f27,args27⟩ := Path.sessionTransmission valid clean f19 R[21].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateRequest" (RelaySession.content R[21].premises[1] σ19) rfl
  change ep ∈ [(R[20],R[20].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq37 : m.cls (fr σ24 "cid") = m.cls (fr σ17 "cid") := Option.some.inj (col args24 7)
  have eq38 : m.cls (fr σ17 "cid") = m.cls (fr σ13 "cid") := Option.some.inj (col args17 7)
  have eq39 : m.cls (fr σ13 "cid") = m.cls (fr σ9 "cid") := Option.some.inj (col args13 7)
  have eq40 : m.cls (fr σ14 "cid") = m.cls (fr σ9 "cid") := Option.some.inj (col args14 0)
  have eq41 : m.cls (fr σ19 "cid") = m.cls (fr σ14 "cid") := Option.some.inj (col args19 10)
  have eq42 : m.cls (fr σ27 "cid") = m.cls (fr σ19 "cid") := Option.some.inj (col args27 0)
  have eq43 : m.cls (fr σ24 "cid") = m.cls (fr σ27 "cid") := (eq37.trans (eq38.trans (eq39.trans (eq40.symm.trans (eq41.symm.trans eq42.symm)))))
  have joined24_27 := f24.sameAllocation f27 valid (by decide +kernel) eq43 (List.getElem_mem (n := 1) (by change 1 < 4; decide)) (List.getElem_mem (n := 1) (by change 1 < 4; decide))
  have projection44 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[2]?) joined24_27
  change some (m.cls (fr σ24 "supi")) = some (m.cls (fr σ27 "supi")) at projection44
  have eq44 : m.cls (fr σ24 "supi") = m.cls (fr σ27 "supi") := Option.some.inj projection44
  have eq45 : m.cls (R[20].conclusions[1].args[3].inst σ27) = m.cls (R[21].premises[1].args[3].inst σ19) := Option.some.inj (col args27 3)
  have eq46 : m.cls (pair (pair (call "aenc" (pair (fr σ19 "supi") (fr σ19 "R")) (.app "pk" [(fr σ19 "sk_HN")])) (fr σ19 "idHN")) (pair (fr σ19 "RSC") (pair (v σ19 "Nonce1") (pair (pair (lit "5G") (v σ19 "idSN")) (fr σ19 "supi_relay"))))) = m.cls (pair (pair (call "aenc" (pair (fr σ27 "supi") (fr σ27 "R")) (v σ27 "pk_HN")) (fr σ27 "idHN")) (pair (v σ27 "RSC") (pair (v σ27 "Nonce1") (pair (v σ27 "SNID") (v σ27 "supi_relay"))))) := (AgreementEvents.parts m eq45.symm).2
  have eq47 : m.cls (pair (call "aenc" (pair (fr σ19 "supi") (fr σ19 "R")) (.app "pk" [(fr σ19 "sk_HN")])) (fr σ19 "idHN")) = m.cls (pair (call "aenc" (pair (fr σ27 "supi") (fr σ27 "R")) (v σ27 "pk_HN")) (fr σ27 "idHN")) := (AgreementEvents.parts m eq46).1
  have eq48 : m.cls (call "aenc" (pair (fr σ19 "supi") (fr σ19 "R")) (.app "pk" [(fr σ19 "sk_HN")])) = m.cls (call "aenc" (pair (fr σ27 "supi") (fr σ27 "R")) (v σ27 "pk_HN")) := (AgreementEvents.parts m eq47).1
  have eq49 : m.cls (pair (fr σ19 "supi") (fr σ19 "R")) = m.cls (pair (fr σ27 "supi") (fr σ27 "R")) := TamarinDyLean.free_application_argument Path.sessionSig (f := "aenc") (xs := [(pair (fr σ19 "supi") (fr σ19 "R")),(.app "pk" [(fr σ19 "sk_HN")])]) (ys := [(pair (fr σ27 "supi") (fr σ27 "R")),(v σ27 "pk_HN")]) (by decide +kernel) (by decide : T.sig.hasSym "aenc" 2 = true) (by decide : T.sig.hasSym "aenc" 2 = true) eq48 0 rfl rfl (T.built_term (by intro h; contradiction) f19.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel)) (T.built_term (by intro h; contradiction) f27.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel))
  have eq50 : m.cls (fr σ19 "supi") = m.cls (fr σ27 "supi") := (AgreementEvents.parts m eq49).1
  have eq51 : m.cls (fr σ19 "supi") = m.cls (fr σ14 "supi") := Option.some.inj (col args19 1)
  obtain ⟨ep,he,σ2,i2,lt2,f2,fact2⟩ := f1.origin valid R[36].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[34],R[34].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  obtain ⟨ep,he,σ5,i5,lt5,f5,fact5⟩ := f2.origin valid R[34].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[24],R[24].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args5 := congrArg (fun f : GFact FV PV E => f.args) fact5
  have eq52 : m.cls (R[24].conclusions[0].args[16].inst σ5) = m.cls (v σ2 "CP_PRUK") := Option.some.inj (col args5 16)
  have eq53 : m.cls (R[30].conclusions[1].args[3].inst σ14) = m.cls (R[31].premises[1].args[3].inst σ9) := Option.some.inj (col args14 3)
  have eq54 : m.cls (R[30].actions[0].args[0].inst σ14) = m.cls (pair (v σ9 "CP_PRUKID") (pair (v σ9 "K_NRprose") (fr σ9 "Nonce2"))) := (AgreementEvents.parts m eq53).2
  have eq55 : m.cls (pair (lit "relaykeyresponse") (pair (v σ9 "CP_PRUKID") (pair (v σ9 "K_NRprose") (fr σ9 "Nonce2")))) = m.cls (pair (lit "relaykeyresponse") (pair (v σ6 "CP_PRUKID") (pair (v σ6 "K_NRprose") (fr σ6 "Nonce2")))) := Option.some.inj (col args9 3)
  have eq56 : m.cls (pair (v σ6 "CP_PRUKID") (pair (v σ6 "K_NRprose") (fr σ6 "Nonce2"))) = m.cls (pair (v σ9 "CP_PRUKID") (pair (v σ9 "K_NRprose") (fr σ9 "Nonce2"))) := (AgreementEvents.parts m eq55.symm).2
  have eq57 : m.cls (R[30].actions[0].args[0].inst σ14) = m.cls (pair (v σ6 "CP_PRUKID") (pair (v σ6 "K_NRprose") (fr σ6 "Nonce2"))) := (eq54.trans eq56.symm)
  have eq58 : m.cls (pair (R[30].conclusions[0].args[15].inst σ14) (fr σ14 "Nonce2")) = m.cls (pair (v σ6 "K_NRprose") (fr σ6 "Nonce2")) := (AgreementEvents.parts m eq57).2
  have eq59 : m.cls (R[30].conclusions[0].args[15].inst σ14) = m.cls (v σ6 "K_NRprose") := (AgreementEvents.parts m eq58).1
  have eq60 : m.cls (R[34].conclusions[0].args[21].inst σ2) = m.cls (v σ1 "K_relay_int") := Option.some.inj (col args2 21)
  have eq61 : m.cls (v σ4 "K_relay_int") = m.cls (v σ1 "K_relay_int") := Option.some.inj (col args4 0)
  have eq62 : m.cls (R[32].conclusions[0].args[18].inst σ6) = m.cls (v σ4 "K_relay_int") := Option.some.inj (col args6 18)
  have eq63 : m.cls (R[34].conclusions[0].args[21].inst σ2) = m.cls (R[32].conclusions[0].args[18].inst σ6) := (eq60.trans (eq61.symm.trans eq62.symm))
  have eq64 : m.cls (R[34].conclusions[0].args[19].inst σ2) = m.cls (call "KDF" (v σ6 "K_NRprose") (pair (v σ6 "Nonce1") (fr σ6 "Nonce2"))) := (binaryFields m (name := "KDF") (by decide) eq63).1
  have eq65 : m.cls (call "KDF" (v σ2 "CP_PRUK") (pair (fr σ2 "Nonce1") (fr σ2 "Nonce2"))) = m.cls (v σ6 "K_NRprose") := (binaryFields m (name := "KDF") (by decide) eq64).1
  have eq66 : m.cls (R[30].conclusions[0].args[15].inst σ14) = m.cls (call "KDF" (v σ2 "CP_PRUK") (pair (fr σ2 "Nonce1") (fr σ2 "Nonce2"))) := (eq59.trans eq65.symm)
  have eq67 : m.cls (R[30].conclusions[0].args[14].inst σ14) = m.cls (v σ2 "CP_PRUK") := (binaryFields m (name := "KDF") (by decide) eq66).1
  have eq68 : m.cls (R[24].conclusions[0].args[16].inst σ5) = m.cls (R[30].conclusions[0].args[14].inst σ14) := (eq52.trans eq67.symm)
  have eq69 : m.cls (pair (fr σ5 "supi") (fr σ5 "RSC")) = m.cls (pair (fr σ14 "supi") (v σ14 "RSC")) := (binaryFields m (name := "KDF") (by decide) eq68).2
  have eq70 : m.cls (fr σ5 "supi") = m.cls (fr σ14 "supi") := (AgreementEvents.parts m eq69).1
  have eq71 : m.cls (fr σ5 "supi") = m.cls (fr σ2 "supi") := Option.some.inj (col args5 0)
  have eq72 : m.cls (fr σ2 "supi") = m.cls (fr σ1 "supi") := Option.some.inj (col args2 0)
  have eq73 : m.cls (fr σ6 "supi") = m.cls (fr σ1 "supi") := (eq17.symm.trans (eq18.symm.trans (eq19.symm.trans (eq29.trans (eq36.symm.trans (eq44.trans (eq50.symm.trans (eq51.trans (eq70.symm.trans (eq71.trans eq72))))))))))
  have eq74 : m.cls (pair (fr σ6 "LSB_KsessID") (fr σ6 "MSB_KsessID")) = m.cls (v σ4 "KsessID") := Option.some.inj (col args6 19)
  have eq75 : m.cls (v σ1 "KsessID") = m.cls (v σ4 "KsessID") := (AgreementEvents.parts m eq6.symm).2
  have eq76 : m.cls (pair (fr σ6 "LSB_KsessID") (fr σ6 "MSB_KsessID")) = m.cls (v σ1 "KsessID") := (eq74.trans eq75.symm)
  have eq77 : m.cls (R[34].conclusions[0].args[19].inst σ2) = m.cls (v σ1 "K_relay_sess") := Option.some.inj (col args2 19)
  have eq78 : m.cls (call "KDF" (v σ6 "K_NRprose") (pair (v σ6 "Nonce1") (fr σ6 "Nonce2"))) = m.cls (v σ1 "K_relay_sess") := (eq64.symm.trans eq77)
  have eq79 : m.cls (R[34].conclusions[0].args[20].inst σ2) = m.cls (R[32].conclusions[0].args[17].inst σ6) := binaryCong m "KDF" eq64 rfl
  have eq80 : m.cls (R[34].conclusions[0].args[20].inst σ2) = m.cls (v σ1 "K_relay_enc") := Option.some.inj (col args2 20)
  have eq81 : m.cls (R[32].conclusions[0].args[17].inst σ6) = m.cls (v σ1 "K_relay_enc") := (eq79.symm.trans eq80)
  have eq82 : m.cls (R[32].conclusions[0].args[18].inst σ6) = m.cls (v σ1 "K_relay_int") := (eq62.trans eq61)
  have eq83 : m.cls (R[30].conclusions[0].args[13].inst σ14) = m.cls (v σ6 "CP_PRUKID") := (AgreementEvents.parts m eq57).1
  have eq84 : m.cls (call "KDF" (call "KDF" (pair (call "f3" (fr σ5 "k") (v σ5 "RAND")) (call "f4" (fr σ5 "k") (v σ5 "RAND"))) (pair (pair (lit "5G") (v σ5 "idSN")) (call "xor" (call "union" (v σ5 "SqnUE") (v σ5 "dif")) (call "f5" (fr σ5 "k") (v σ5 "RAND"))))) (pair (lit "EAPAKA") (pair (fr σ5 "supi") (lit "K_ausf")))) = m.cls (call "KDF" (call "KDF" (pair (call "f3" (fr σ14 "k") (fr σ14 "RAND")) (call "f4" (fr σ14 "k") (fr σ14 "RAND"))) (pair (pair (lit "5G") (v σ14 "idSN")) (call "xor" (v σ14 "SqnNext") (call "f5" (fr σ14 "k") (fr σ14 "RAND"))))) (pair (lit "EAPAKA") (pair (fr σ14 "supi") (lit "K_ausf")))) := (binaryFields m (name := "KDF") (by decide) eq68).1
  have eq85 : m.cls (fr σ5 "RSC") = m.cls (v σ14 "RSC") := (AgreementEvents.parts m eq69).2
  have eq86 : m.cls (pair (fr σ5 "RSC") (fr σ5 "supi")) = m.cls (pair (v σ14 "RSC") (fr σ14 "supi")) := binaryCong m "pair" eq85 eq70
  have eq87 : m.cls (pair (lit "CP_PRUKID") (pair (fr σ5 "RSC") (fr σ5 "supi"))) = m.cls (pair (lit "CP_PRUKID") (pair (v σ14 "RSC") (fr σ14 "supi"))) := binaryCong m "pair" rfl eq86
  have eq88 : m.cls (R[24].conclusions[0].args[17].inst σ5) = m.cls (R[30].conclusions[0].args[13].inst σ14) := binaryCong m "KDF" eq84 eq87
  have eq89 : m.cls (R[24].conclusions[0].args[17].inst σ5) = m.cls (v σ2 "CP_PRUKID") := Option.some.inj (col args5 17)
  have eq90 : m.cls (v σ2 "CP_PRUKID") = m.cls (v σ1 "CP_PRUKID") := Option.some.inj (col args2 17)
  have eq91 : m.cls (v σ6 "CP_PRUKID") = m.cls (v σ1 "CP_PRUKID") := (eq83.symm.trans (eq88.symm.trans (eq89.trans eq90)))
  have eq92 : m.cls (fr σ8 "RSC") = m.cls (fr σ6 "RSC") := Option.some.inj (col args8 7)
  have eq93 : m.cls (fr σ12 "RSC") = m.cls (fr σ8 "RSC") := Option.some.inj (col args12 7)
  have eq94 : m.cls (fr σ15 "RSC") = m.cls (fr σ12 "RSC") := Option.some.inj (col args15 7)
  have projection95 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[2]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined15_38
  change some (m.cls (fr σ15 "RSC")) = some (m.cls (fr σ38 "RSC")) at projection95
  have eq95 : m.cls (fr σ15 "RSC") = m.cls (fr σ38 "RSC") := Option.some.inj projection95
  have eq96 : m.cls (pair (v σ24 "RSC") (v σ24 "Nonce1")) = m.cls (pair (fr σ38 "RSC") (v σ38 "Nonce1")) := (AgreementEvents.parts m eq32).2
  have eq97 : m.cls (v σ24 "RSC") = m.cls (fr σ38 "RSC") := (AgreementEvents.parts m eq96).1
  have projection98 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[5]?) joined24_27
  change some (m.cls (v σ24 "RSC")) = some (m.cls (v σ27 "RSC")) at projection98
  have eq98 : m.cls (v σ24 "RSC") = m.cls (v σ27 "RSC") := Option.some.inj projection98
  have eq99 : m.cls (pair (fr σ19 "RSC") (pair (v σ19 "Nonce1") (pair (pair (lit "5G") (v σ19 "idSN")) (fr σ19 "supi_relay")))) = m.cls (pair (v σ27 "RSC") (pair (v σ27 "Nonce1") (pair (v σ27 "SNID") (v σ27 "supi_relay")))) := (AgreementEvents.parts m eq46).2
  have eq100 : m.cls (fr σ19 "RSC") = m.cls (v σ27 "RSC") := (AgreementEvents.parts m eq99).1
  have eq101 : m.cls (fr σ19 "RSC") = m.cls (v σ14 "RSC") := Option.some.inj (col args19 11)
  have eq102 : m.cls (fr σ5 "RSC") = m.cls (fr σ2 "RSC") := Option.some.inj (col args5 7)
  have eq103 : m.cls (fr σ2 "RSC") = m.cls (fr σ1 "RSC") := Option.some.inj (col args2 7)
  have eq104 : m.cls (fr σ6 "RSC") = m.cls (fr σ1 "RSC") := (eq92.symm.trans (eq93.symm.trans (eq94.symm.trans (eq95.trans (eq97.symm.trans (eq98.trans (eq100.symm.trans (eq101.trans (eq85.symm.trans (eq102.trans eq103))))))))))
  have eq105 : m.cls (fr σ2 "idHN") = m.cls (fr σ1 "idHN") := Option.some.inj (col args2 4)
  have hidden93 : QuietHome m ex (m.cls (fr σ2 "idHN")) := by rw [eq105]; exact hidden
  obtain ⟨i93,σ93,lt93,f93,args93⟩ := CommandAuthentication.sender valid f2 clean hidden93
  have eq106 : m.cls (pair (fr σ2 "LSB_KsessID") (fr σ2 "MSB_KsessID")) = m.cls (v σ1 "KsessID") := Option.some.inj (col args2 22)
  have eq107 : m.cls (pair (fr σ2 "LSB_KsessID") (fr σ2 "MSB_KsessID")) = m.cls (pair (fr σ6 "LSB_KsessID") (fr σ6 "MSB_KsessID")) := (eq106.trans (eq75.trans eq74.symm))
  have eq108 : m.cls (fr σ2 "LSB_KsessID") = m.cls (fr σ6 "LSB_KsessID") := (AgreementEvents.parts m eq107).1
  have eq109 : m.cls (pair (fr σ93 "CP_Se_Po") (pair (fr σ93 "Nonce2") (pair (fr σ93 "SeCap") (pair (fr σ93 "User_info_relay") (fr σ93 "LSB_KsessID"))))) = m.cls (pair (fr σ2 "CP_Se_Po") (pair (fr σ2 "Nonce2") (pair (fr σ2 "SeCap") (pair (fr σ2 "User_info_relay") (fr σ2 "LSB_KsessID"))))) := Option.some.inj (col args93 1)
  have eq110 : m.cls (pair (fr σ2 "Nonce2") (pair (fr σ2 "SeCap") (pair (fr σ2 "User_info_relay") (fr σ2 "LSB_KsessID")))) = m.cls (pair (fr σ93 "Nonce2") (pair (fr σ93 "SeCap") (pair (fr σ93 "User_info_relay") (fr σ93 "LSB_KsessID")))) := (AgreementEvents.parts m eq109.symm).2
  have eq111 : m.cls (pair (fr σ2 "SeCap") (pair (fr σ2 "User_info_relay") (fr σ2 "LSB_KsessID"))) = m.cls (pair (fr σ93 "SeCap") (pair (fr σ93 "User_info_relay") (fr σ93 "LSB_KsessID"))) := (AgreementEvents.parts m eq110).2
  have eq112 : m.cls (pair (fr σ2 "User_info_relay") (fr σ2 "LSB_KsessID")) = m.cls (pair (fr σ93 "User_info_relay") (fr σ93 "LSB_KsessID")) := (AgreementEvents.parts m eq111).2
  have eq113 : m.cls (fr σ2 "LSB_KsessID") = m.cls (fr σ93 "LSB_KsessID") := (AgreementEvents.parts m eq112).2
  have eq114 : m.cls (fr σ6 "LSB_KsessID") = m.cls (fr σ93 "LSB_KsessID") := (eq108.symm.trans eq113)
  have joined6_93 := f6.sameAllocation f93 valid (by decide +kernel) eq114 (List.getElem_mem (n := 0) (by change 0 < 3; decide)) (List.getElem_mem (n := 0) (by change 0 < 3; decide))
  have projection115 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[1]?.bind fun (f : GFact FV PV E) => f.args[9]?) joined6_93
  change some (m.cls (fr σ6 "SeCap")) = some (m.cls (fr σ93 "SeCap")) at projection115
  have eq115 : m.cls (fr σ6 "SeCap") = m.cls (fr σ93 "SeCap") := Option.some.inj projection115
  have eq116 : m.cls (fr σ2 "SeCap") = m.cls (fr σ93 "SeCap") := (AgreementEvents.parts m eq111).1
  have eq117 : m.cls (fr σ2 "SeCap") = m.cls (fr σ1 "SeCap") := Option.some.inj (col args2 11)
  have eq118 : m.cls (fr σ6 "SeCap") = m.cls (fr σ1 "SeCap") := (eq115.trans (eq116.symm.trans eq117))
  have projection119 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[1]?.bind fun (f : GFact FV PV E) => f.args[10]?) joined6_93
  change some (m.cls (fr σ6 "CP_Se_Po")) = some (m.cls (fr σ93 "CP_Se_Po")) at projection119
  have eq119 : m.cls (fr σ6 "CP_Se_Po") = m.cls (fr σ93 "CP_Se_Po") := Option.some.inj projection119
  have eq120 : m.cls (fr σ2 "CP_Se_Po") = m.cls (fr σ93 "CP_Se_Po") := (AgreementEvents.parts m eq109.symm).1
  have eq121 : m.cls (fr σ2 "CP_Se_Po") = m.cls (fr σ1 "CP_Se_Po") := Option.some.inj (col args2 12)
  have eq122 : m.cls (fr σ6 "CP_Se_Po") = m.cls (fr σ1 "CP_Se_Po") := (eq119.trans (eq120.symm.trans eq121))
  have eq123 : m.cls (call "KDF" (v σ2 "CP_PRUK") (pair (fr σ2 "Nonce1") (fr σ2 "Nonce2"))) = m.cls (v σ1 "K_NRprose") := Option.some.inj (col args2 18)
  have eq124 : m.cls (v σ6 "K_NRprose") = m.cls (v σ1 "K_NRprose") := (eq65.symm.trans eq123)
  exact ⟨i6,σ6,by omega,f6,eq16,eq73,eq76,eq78,eq81,eq82,eq91,eq104,eq118,eq122,eq124⟩

end CP_5G_Prose_authentication_protocol.HandsetCommandLink
