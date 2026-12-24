import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.RelayCompletion
import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.CommandAuthentication

namespace CP_5G_Prose_authentication_protocol.HandsetCompletionLink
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
  UPsecurity_policy : m.cls (fr τ "UP_Se_Po") = m.cls (fr σ "UP_Se_Po")

/-- Recover the peer firing and its matching event data. -/
theorem origin {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i1 σ1} (f1 : Execution.Fired T ex i1 R[36] σ1) (clean : NoChannelLeak m ex)
    (hidden : QuietHome m ex (m.cls (fr σ1 "idHN"))) :
    ∃ j τ, j < i1 ∧ Execution.Fired T ex j R[35] τ ∧ Fields τ σ1 := by
  obtain ⟨i4,σ4,lt4,f4,args4⟩ := RelayCompletion.relay valid f1 clean hidden
  obtain ⟨ep,he,σ6,i6,lt6,f6,fact6⟩ := f4.origin valid R[35].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[32],R[32].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args6 := congrArg (fun f : GFact FV PV E => f.args) fact6
  have eq1 : m.cls (fr σ6 "supi_relay") = m.cls (fr σ4 "supi_relay") := Option.some.inj (col args6 6)
  obtain ⟨ep,he,σ8,i8,lt8,f8,fact8⟩ := f6.origin valid R[32].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[26],R[26].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args8 := congrArg (fun f : GFact FV PV E => f.args) fact8
  have eq2 : m.cls (fr σ8 "supi_relay") = m.cls (fr σ6 "supi_relay") := Option.some.inj (col args8 6)
  obtain ⟨ep,he,σ12,i12,lt12,f12,fact12⟩ := f8.origin valid R[26].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[23],R[23].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args12 := congrArg (fun f : GFact FV PV E => f.args) fact12
  have eq3 : m.cls (fr σ12 "supi_relay") = m.cls (fr σ8 "supi_relay") := Option.some.inj (col args12 6)
  obtain ⟨ep,he,σ15,i15,lt15,f15,fact15⟩ := f12.origin valid R[23].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[19],R[19].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args15 := congrArg (fun f : GFact FV PV E => f.args) fact15
  have eq4 : m.cls (fr σ15 "supi_relay") = m.cls (fr σ12 "supi_relay") := Option.some.inj (col args15 6)
  obtain ⟨ep,he,σ21,i21,lt21,f21,fact21⟩ := f15.origin valid R[19].premises[3] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args21 := congrArg (fun f : GFact FV PV E => f.args) fact21
  have eq5 : m.cls (fr σ21 "supi_relay") = m.cls (fr σ15 "supi_relay") := Option.some.inj (col args21 1)
  obtain ⟨ep,he,σ3,i3,lt3,f3,fact3⟩ := f1.origin valid R[36].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args3 := congrArg (fun f : GFact FV PV E => f.args) fact3
  have eq6 : m.cls (fr σ3 "User_info_relay") = m.cls (fr σ1 "User_info_relay") := Option.some.inj (col args3 0)
  have eq7 : m.cls (pair (fr σ4 "User_info_relay") (v σ4 "KsessID")) = m.cls (pair (fr σ1 "User_info_relay") (v σ1 "KsessID")) := Option.some.inj (col args4 1)
  have eq8 : m.cls (fr σ1 "User_info_relay") = m.cls (fr σ4 "User_info_relay") := (AgreementEvents.parts m eq7.symm).1
  have eq9 : m.cls (fr σ6 "User_info_relay") = m.cls (fr σ4 "User_info_relay") := Option.some.inj (col args6 3)
  have eq10 : m.cls (fr σ8 "User_info_relay") = m.cls (fr σ6 "User_info_relay") := Option.some.inj (col args8 3)
  have eq11 : m.cls (fr σ12 "User_info_relay") = m.cls (fr σ8 "User_info_relay") := Option.some.inj (col args12 3)
  have eq12 : m.cls (fr σ15 "User_info_relay") = m.cls (fr σ12 "User_info_relay") := Option.some.inj (col args15 3)
  have eq13 : m.cls (fr σ21 "User_info_relay") = m.cls (fr σ15 "User_info_relay") := Option.some.inj (col args21 0)
  have eq14 : m.cls (fr σ3 "User_info_relay") = m.cls (fr σ21 "User_info_relay") := (eq6.trans (eq8.trans (eq9.symm.trans (eq10.symm.trans (eq11.symm.trans (eq12.symm.trans eq13.symm))))))
  have joined3_21 := f3.sameAllocation f21 valid (by decide +kernel) eq14 (List.getElem_mem (n := 0) (by change 0 < 3; decide)) (List.getElem_mem (n := 0) (by change 0 < 3; decide))
  have projection15 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[2]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined3_21
  change some (m.cls (fr σ3 "supi_relay")) = some (m.cls (fr σ21 "supi_relay")) at projection15
  have eq15 : m.cls (fr σ3 "supi_relay") = m.cls (fr σ21 "supi_relay") := Option.some.inj projection15
  have eq16 : m.cls (fr σ3 "supi_relay") = m.cls (fr σ1 "supi_relay") := Option.some.inj (col args3 1)
  have eq17 : m.cls (fr σ4 "supi_relay") = m.cls (fr σ1 "supi_relay") := (eq1.symm.trans (eq2.symm.trans (eq3.symm.trans (eq4.symm.trans (eq5.symm.trans (eq15.symm.trans eq16))))))
  have eq18 : m.cls (fr σ6 "supi") = m.cls (fr σ4 "supi") := Option.some.inj (col args6 2)
  have eq19 : m.cls (fr σ8 "supi") = m.cls (fr σ6 "supi") := Option.some.inj (col args8 2)
  have eq20 : m.cls (fr σ12 "supi") = m.cls (fr σ8 "supi") := Option.some.inj (col args12 2)
  have eq21 : m.cls (fr σ15 "supi") = m.cls (fr σ12 "supi") := Option.some.inj (col args15 2)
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
  have eq22 : m.cls (fr σ15 "transactionid") = m.cls (fr σ12 "transactionid") := Option.some.inj (col args15 0)
  have eq23 : m.cls (fr σ12 "transactionid") = m.cls (fr σ8 "transactionid") := Option.some.inj (col args12 0)
  have eq24 : m.cls (fr σ8 "transactionid") = m.cls (fr σ6 "transactionid") := Option.some.inj (col args8 0)
  have eq25 : m.cls (v σ9 "transactionid") = m.cls (fr σ6 "transactionid") := Option.some.inj (col args9 0)
  have eq26 : m.cls (v σ13 "transactionid") = m.cls (v σ9 "transactionid") := Option.some.inj (col args13 0)
  have eq27 : m.cls (v σ17 "transactionid") = m.cls (v σ13 "transactionid") := Option.some.inj (col args17 0)
  have eq28 : m.cls (v σ24 "transactionid") = m.cls (v σ17 "transactionid") := Option.some.inj (col args24 0)
  have eq29 : m.cls (fr σ38 "transactionid") = m.cls (v σ24 "transactionid") := Option.some.inj (col args38 0)
  have eq30 : m.cls (fr σ15 "transactionid") = m.cls (fr σ38 "transactionid") := (eq22.trans (eq23.trans (eq24.trans (eq25.symm.trans (eq26.symm.trans (eq27.symm.trans (eq28.symm.trans eq29.symm)))))))
  have joined15_38 := f15.sameAllocation f38 valid (by decide +kernel) eq30 (List.getElem_mem (n := 0) (by change 0 < 4; decide)) (List.getElem_mem (n := 0) (by change 0 < 4; decide))
  have projection31 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[2]?) joined15_38
  change some (m.cls (fr σ15 "supi")) = some (m.cls (fr σ38 "supi")) at projection31
  have eq31 : m.cls (fr σ15 "supi") = m.cls (fr σ38 "supi") := Option.some.inj projection31
  have eq32 : m.cls (R[19].conclusions[1].args[3].inst σ38) = m.cls (R[20].premises[3].args[3].inst σ24) := Option.some.inj (col args38 3)
  have eq33 : m.cls (pair (v σ24 "transactionid") (pair (pair (call "aenc" (pair (fr σ24 "supi") (fr σ24 "R")) (v σ24 "pk_HN")) (fr σ24 "idHN")) (pair (v σ24 "RSC") (v σ24 "Nonce1")))) = m.cls (pair (fr σ38 "transactionid") (pair (pair (call "aenc" (pair (fr σ38 "supi") (fr σ38 "R")) (v σ38 "pk_HN")) (fr σ38 "idHN")) (pair (fr σ38 "RSC") (v σ38 "Nonce1")))) := (AgreementEvents.parts m eq32.symm).2
  have eq34 : m.cls (pair (pair (call "aenc" (pair (fr σ24 "supi") (fr σ24 "R")) (v σ24 "pk_HN")) (fr σ24 "idHN")) (pair (v σ24 "RSC") (v σ24 "Nonce1"))) = m.cls (pair (pair (call "aenc" (pair (fr σ38 "supi") (fr σ38 "R")) (v σ38 "pk_HN")) (fr σ38 "idHN")) (pair (fr σ38 "RSC") (v σ38 "Nonce1"))) := (AgreementEvents.parts m eq33).2
  have eq35 : m.cls (pair (call "aenc" (pair (fr σ24 "supi") (fr σ24 "R")) (v σ24 "pk_HN")) (fr σ24 "idHN")) = m.cls (pair (call "aenc" (pair (fr σ38 "supi") (fr σ38 "R")) (v σ38 "pk_HN")) (fr σ38 "idHN")) := (AgreementEvents.parts m eq34).1
  have eq36 : m.cls (call "aenc" (pair (fr σ24 "supi") (fr σ24 "R")) (v σ24 "pk_HN")) = m.cls (call "aenc" (pair (fr σ38 "supi") (fr σ38 "R")) (v σ38 "pk_HN")) := (AgreementEvents.parts m eq35).1
  have eq37 : m.cls (pair (fr σ24 "supi") (fr σ24 "R")) = m.cls (pair (fr σ38 "supi") (fr σ38 "R")) := TamarinDyLean.free_application_argument Path.sessionSig (f := "aenc") (xs := [(pair (fr σ24 "supi") (fr σ24 "R")),(v σ24 "pk_HN")]) (ys := [(pair (fr σ38 "supi") (fr σ38 "R")),(v σ38 "pk_HN")]) (by decide +kernel) (by decide : T.sig.hasSym "aenc" 2 = true) (by decide : T.sig.hasSym "aenc" 2 = true) eq36 0 rfl rfl (T.built_term (by intro h; contradiction) f24.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel)) (T.built_term (by intro h; contradiction) f38.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel))
  have eq38 : m.cls (fr σ24 "supi") = m.cls (fr σ38 "supi") := (AgreementEvents.parts m eq37).1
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
  have eq39 : m.cls (fr σ24 "cid") = m.cls (fr σ17 "cid") := Option.some.inj (col args24 7)
  have eq40 : m.cls (fr σ17 "cid") = m.cls (fr σ13 "cid") := Option.some.inj (col args17 7)
  have eq41 : m.cls (fr σ13 "cid") = m.cls (fr σ9 "cid") := Option.some.inj (col args13 7)
  have eq42 : m.cls (fr σ14 "cid") = m.cls (fr σ9 "cid") := Option.some.inj (col args14 0)
  have eq43 : m.cls (fr σ19 "cid") = m.cls (fr σ14 "cid") := Option.some.inj (col args19 10)
  have eq44 : m.cls (fr σ27 "cid") = m.cls (fr σ19 "cid") := Option.some.inj (col args27 0)
  have eq45 : m.cls (fr σ24 "cid") = m.cls (fr σ27 "cid") := (eq39.trans (eq40.trans (eq41.trans (eq42.symm.trans (eq43.symm.trans eq44.symm)))))
  have joined24_27 := f24.sameAllocation f27 valid (by decide +kernel) eq45 (List.getElem_mem (n := 1) (by change 1 < 4; decide)) (List.getElem_mem (n := 1) (by change 1 < 4; decide))
  have projection46 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[2]?) joined24_27
  change some (m.cls (fr σ24 "supi")) = some (m.cls (fr σ27 "supi")) at projection46
  have eq46 : m.cls (fr σ24 "supi") = m.cls (fr σ27 "supi") := Option.some.inj projection46
  have eq47 : m.cls (R[20].conclusions[1].args[3].inst σ27) = m.cls (R[21].premises[1].args[3].inst σ19) := Option.some.inj (col args27 3)
  have eq48 : m.cls (pair (pair (call "aenc" (pair (fr σ19 "supi") (fr σ19 "R")) (.app "pk" [(fr σ19 "sk_HN")])) (fr σ19 "idHN")) (pair (fr σ19 "RSC") (pair (v σ19 "Nonce1") (pair (pair (lit "5G") (v σ19 "idSN")) (fr σ19 "supi_relay"))))) = m.cls (pair (pair (call "aenc" (pair (fr σ27 "supi") (fr σ27 "R")) (v σ27 "pk_HN")) (fr σ27 "idHN")) (pair (v σ27 "RSC") (pair (v σ27 "Nonce1") (pair (v σ27 "SNID") (v σ27 "supi_relay"))))) := (AgreementEvents.parts m eq47.symm).2
  have eq49 : m.cls (pair (call "aenc" (pair (fr σ19 "supi") (fr σ19 "R")) (.app "pk" [(fr σ19 "sk_HN")])) (fr σ19 "idHN")) = m.cls (pair (call "aenc" (pair (fr σ27 "supi") (fr σ27 "R")) (v σ27 "pk_HN")) (fr σ27 "idHN")) := (AgreementEvents.parts m eq48).1
  have eq50 : m.cls (call "aenc" (pair (fr σ19 "supi") (fr σ19 "R")) (.app "pk" [(fr σ19 "sk_HN")])) = m.cls (call "aenc" (pair (fr σ27 "supi") (fr σ27 "R")) (v σ27 "pk_HN")) := (AgreementEvents.parts m eq49).1
  have eq51 : m.cls (pair (fr σ19 "supi") (fr σ19 "R")) = m.cls (pair (fr σ27 "supi") (fr σ27 "R")) := TamarinDyLean.free_application_argument Path.sessionSig (f := "aenc") (xs := [(pair (fr σ19 "supi") (fr σ19 "R")),(.app "pk" [(fr σ19 "sk_HN")])]) (ys := [(pair (fr σ27 "supi") (fr σ27 "R")),(v σ27 "pk_HN")]) (by decide +kernel) (by decide : T.sig.hasSym "aenc" 2 = true) (by decide : T.sig.hasSym "aenc" 2 = true) eq50 0 rfl rfl (T.built_term (by intro h; contradiction) f19.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel)) (T.built_term (by intro h; contradiction) f27.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel))
  have eq52 : m.cls (fr σ19 "supi") = m.cls (fr σ27 "supi") := (AgreementEvents.parts m eq51).1
  have eq53 : m.cls (fr σ19 "supi") = m.cls (fr σ14 "supi") := Option.some.inj (col args19 1)
  obtain ⟨ep,he,σ2,i2,lt2,f2,fact2⟩ := f1.origin valid R[36].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[34],R[34].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  obtain ⟨ep,he,σ5,i5,lt5,f5,fact5⟩ := f2.origin valid R[34].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[24],R[24].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args5 := congrArg (fun f : GFact FV PV E => f.args) fact5
  have eq54 : m.cls (R[24].conclusions[0].args[16].inst σ5) = m.cls (v σ2 "CP_PRUK") := Option.some.inj (col args5 16)
  have eq55 : m.cls (R[30].conclusions[1].args[3].inst σ14) = m.cls (R[31].premises[1].args[3].inst σ9) := Option.some.inj (col args14 3)
  have eq56 : m.cls (R[30].actions[0].args[0].inst σ14) = m.cls (pair (v σ9 "CP_PRUKID") (pair (v σ9 "K_NRprose") (fr σ9 "Nonce2"))) := (AgreementEvents.parts m eq55).2
  have eq57 : m.cls (pair (lit "relaykeyresponse") (pair (v σ9 "CP_PRUKID") (pair (v σ9 "K_NRprose") (fr σ9 "Nonce2")))) = m.cls (pair (lit "relaykeyresponse") (pair (v σ6 "CP_PRUKID") (pair (v σ6 "K_NRprose") (fr σ6 "Nonce2")))) := Option.some.inj (col args9 3)
  have eq58 : m.cls (pair (v σ6 "CP_PRUKID") (pair (v σ6 "K_NRprose") (fr σ6 "Nonce2"))) = m.cls (pair (v σ9 "CP_PRUKID") (pair (v σ9 "K_NRprose") (fr σ9 "Nonce2"))) := (AgreementEvents.parts m eq57.symm).2
  have eq59 : m.cls (R[30].actions[0].args[0].inst σ14) = m.cls (pair (v σ6 "CP_PRUKID") (pair (v σ6 "K_NRprose") (fr σ6 "Nonce2"))) := (eq56.trans eq58.symm)
  have eq60 : m.cls (pair (R[30].conclusions[0].args[15].inst σ14) (fr σ14 "Nonce2")) = m.cls (pair (v σ6 "K_NRprose") (fr σ6 "Nonce2")) := (AgreementEvents.parts m eq59).2
  have eq61 : m.cls (R[30].conclusions[0].args[15].inst σ14) = m.cls (v σ6 "K_NRprose") := (AgreementEvents.parts m eq60).1
  have eq62 : m.cls (R[34].conclusions[0].args[21].inst σ2) = m.cls (v σ1 "K_relay_int") := Option.some.inj (col args2 21)
  have eq63 : m.cls (v σ4 "K_relay_int") = m.cls (v σ1 "K_relay_int") := Option.some.inj (col args4 0)
  have eq64 : m.cls (R[32].conclusions[0].args[18].inst σ6) = m.cls (v σ4 "K_relay_int") := Option.some.inj (col args6 18)
  have eq65 : m.cls (R[34].conclusions[0].args[21].inst σ2) = m.cls (R[32].conclusions[0].args[18].inst σ6) := (eq62.trans (eq63.symm.trans eq64.symm))
  have eq66 : m.cls (R[34].conclusions[0].args[19].inst σ2) = m.cls (call "KDF" (v σ6 "K_NRprose") (pair (v σ6 "Nonce1") (fr σ6 "Nonce2"))) := (binaryFields m (name := "KDF") (by decide) eq65).1
  have eq67 : m.cls (call "KDF" (v σ2 "CP_PRUK") (pair (fr σ2 "Nonce1") (fr σ2 "Nonce2"))) = m.cls (v σ6 "K_NRprose") := (binaryFields m (name := "KDF") (by decide) eq66).1
  have eq68 : m.cls (R[30].conclusions[0].args[15].inst σ14) = m.cls (call "KDF" (v σ2 "CP_PRUK") (pair (fr σ2 "Nonce1") (fr σ2 "Nonce2"))) := (eq61.trans eq67.symm)
  have eq69 : m.cls (R[30].conclusions[0].args[14].inst σ14) = m.cls (v σ2 "CP_PRUK") := (binaryFields m (name := "KDF") (by decide) eq68).1
  have eq70 : m.cls (R[24].conclusions[0].args[16].inst σ5) = m.cls (R[30].conclusions[0].args[14].inst σ14) := (eq54.trans eq69.symm)
  have eq71 : m.cls (pair (fr σ5 "supi") (fr σ5 "RSC")) = m.cls (pair (fr σ14 "supi") (v σ14 "RSC")) := (binaryFields m (name := "KDF") (by decide) eq70).2
  have eq72 : m.cls (fr σ5 "supi") = m.cls (fr σ14 "supi") := (AgreementEvents.parts m eq71).1
  have eq73 : m.cls (fr σ5 "supi") = m.cls (fr σ2 "supi") := Option.some.inj (col args5 0)
  have eq74 : m.cls (fr σ2 "supi") = m.cls (fr σ1 "supi") := Option.some.inj (col args2 0)
  have eq75 : m.cls (fr σ4 "supi") = m.cls (fr σ1 "supi") := (eq18.symm.trans (eq19.symm.trans (eq20.symm.trans (eq21.symm.trans (eq31.trans (eq38.symm.trans (eq46.trans (eq52.symm.trans (eq53.trans (eq72.symm.trans (eq73.trans eq74)))))))))))
  have eq76 : m.cls (v σ6 "idHN") = m.cls (v σ4 "idHN") := Option.some.inj (col args6 5)
  have eq77 : m.cls (fr σ8 "idHN") = m.cls (v σ6 "idHN") := Option.some.inj (col args8 5)
  have eq78 : m.cls (v σ12 "idHN") = m.cls (fr σ8 "idHN") := Option.some.inj (col args12 5)
  have eq79 : m.cls (fr σ15 "idHN") = m.cls (v σ12 "idHN") := Option.some.inj (col args15 5)
  have projection80 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[5]?) joined15_38
  change some (m.cls (fr σ15 "idHN")) = some (m.cls (fr σ38 "idHN")) at projection80
  have eq80 : m.cls (fr σ15 "idHN") = m.cls (fr σ38 "idHN") := Option.some.inj projection80
  have eq81 : m.cls (fr σ24 "idHN") = m.cls (fr σ38 "idHN") := (AgreementEvents.parts m eq35).2
  have eq82 : m.cls (fr σ24 "idHN") = m.cls (v σ17 "idHN") := Option.some.inj (col args24 4)
  have eq83 : m.cls (v σ17 "idHN") = m.cls (v σ13 "idHN") := Option.some.inj (col args17 4)
  have eq84 : m.cls (v σ13 "idHN") = m.cls (v σ9 "idHN") := Option.some.inj (col args13 4)
  have eq85 : m.cls (fr σ14 "idHN") = m.cls (v σ9 "idHN") := Option.some.inj (col args14 1)
  have eq86 : m.cls (fr σ19 "idHN") = m.cls (fr σ14 "idHN") := Option.some.inj (col args19 0)
  obtain ⟨ep,he,σ28,i28,lt28,f28,fact28⟩ := f19.origin valid R[21].premises[2] (List.getElem_mem ..)
  change ep ∈ [(R[7],R[7].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args28 := congrArg (fun f : GFact FV PV E => f.args) fact28
  have eq87 : m.cls (fr σ28 "idHN") = m.cls (fr σ19 "idHN") := Option.some.inj (col args28 1)
  obtain ⟨ep,he,σ7,i7,lt7,f7,fact7⟩ := f5.origin valid R[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[18],R[18].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args7 := congrArg (fun f : GFact FV PV E => f.args) fact7
  obtain ⟨ep,he,σ10,i10,lt10,f10,fact10⟩ := f7.origin valid R[18].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[7],R[7].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args10 := congrArg (fun f : GFact FV PV E => f.args) fact10
  have eq88 : m.cls (fr σ10 "supi") = m.cls (fr σ7 "supi") := Option.some.inj (col args10 0)
  have eq89 : m.cls (fr σ7 "supi") = m.cls (fr σ5 "supi") := Option.some.inj (col args7 0)
  have eq90 : m.cls (fr σ28 "supi") = m.cls (fr σ19 "supi") := Option.some.inj (col args28 0)
  have eq91 : m.cls (fr σ10 "supi") = m.cls (fr σ28 "supi") := (eq88.trans (eq89.trans (eq72.trans (eq53.symm.trans eq90.symm))))
  have joined10_28 := f10.sameAllocation f28 valid (by decide +kernel) eq91 (List.getElem_mem (n := 0) (by change 0 < 5; decide)) (List.getElem_mem (n := 0) (by change 0 < 5; decide))
  have projection92 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[4]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined10_28
  change some (m.cls (fr σ10 "idHN")) = some (m.cls (fr σ28 "idHN")) at projection92
  have eq92 : m.cls (fr σ10 "idHN") = m.cls (fr σ28 "idHN") := Option.some.inj projection92
  have eq93 : m.cls (fr σ10 "idHN") = m.cls (fr σ7 "idHN") := Option.some.inj (col args10 1)
  have eq94 : m.cls (fr σ7 "idHN") = m.cls (fr σ5 "idHN") := Option.some.inj (col args7 4)
  have eq95 : m.cls (fr σ5 "idHN") = m.cls (fr σ2 "idHN") := Option.some.inj (col args5 4)
  have eq96 : m.cls (fr σ2 "idHN") = m.cls (fr σ1 "idHN") := Option.some.inj (col args2 4)
  have eq97 : m.cls (v σ4 "idHN") = m.cls (fr σ1 "idHN") := (eq76.symm.trans (eq77.symm.trans (eq78.symm.trans (eq79.symm.trans (eq80.trans (eq81.symm.trans (eq82.trans (eq83.trans (eq84.trans (eq85.symm.trans (eq86.symm.trans (eq87.symm.trans (eq92.symm.trans (eq93.trans (eq94.trans (eq95.trans eq96))))))))))))))))
  have hidden94 : QuietHome m ex (m.cls (v σ4 "idHN")) := by rw [eq97]; exact hidden
  obtain ⟨i94,σ94,lt94,f94,args94⟩ := RelayCompletion.handset valid f4 clean hidden94
  have eq98 : m.cls (pair (fr σ94 "UP_Se_Po") (pair (fr σ94 "LSB_KsessID") (fr σ94 "MSB_KsessID"))) = m.cls (pair (fr σ4 "UP_Se_Po") (v σ4 "KsessID")) := Option.some.inj (col args94 1)
  have eq99 : m.cls (fr σ4 "UP_Se_Po") = m.cls (fr σ94 "UP_Se_Po") := (AgreementEvents.parts m eq98.symm).1
  obtain ⟨ep,he,σ97,i97,lt97,f97,fact97⟩ := f94.origin valid R[34].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[24],R[24].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args97 := congrArg (fun f : GFact FV PV E => f.args) fact97
  have eq100 : m.cls (fr σ97 "UP_Se_Po") = m.cls (fr σ94 "UP_Se_Po") := Option.some.inj (col args97 13)
  obtain ⟨ep,he,σ101,i101,lt101,f101,fact101⟩ := f97.origin valid R[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[18],R[18].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args101 := congrArg (fun f : GFact FV PV E => f.args) fact101
  have eq101 : m.cls (fr σ101 "UP_Se_Po") = m.cls (fr σ97 "UP_Se_Po") := Option.some.inj (col args101 13)
  have eq102 : m.cls (fr σ7 "MSB_KsessID") = m.cls (fr σ5 "MSB_KsessID") := Option.some.inj (col args7 14)
  have eq103 : m.cls (fr σ5 "MSB_KsessID") = m.cls (fr σ2 "MSB_KsessID") := Option.some.inj (col args5 14)
  have eq104 : m.cls (pair (fr σ2 "LSB_KsessID") (fr σ2 "MSB_KsessID")) = m.cls (v σ1 "KsessID") := Option.some.inj (col args2 22)
  have eq105 : m.cls (v σ1 "KsessID") = m.cls (v σ4 "KsessID") := (AgreementEvents.parts m eq7.symm).2
  have eq106 : m.cls (pair (fr σ6 "LSB_KsessID") (fr σ6 "MSB_KsessID")) = m.cls (v σ4 "KsessID") := Option.some.inj (col args6 19)
  have eq107 : m.cls (pair (fr σ2 "LSB_KsessID") (fr σ2 "MSB_KsessID")) = m.cls (pair (fr σ6 "LSB_KsessID") (fr σ6 "MSB_KsessID")) := (eq104.trans (eq105.trans eq106.symm))
  have eq108 : m.cls (fr σ2 "MSB_KsessID") = m.cls (fr σ6 "MSB_KsessID") := (AgreementEvents.parts m eq107).2
  have eq109 : m.cls (v σ4 "KsessID") = m.cls (pair (fr σ94 "LSB_KsessID") (fr σ94 "MSB_KsessID")) := (AgreementEvents.parts m eq98.symm).2
  have eq110 : m.cls (pair (fr σ6 "LSB_KsessID") (fr σ6 "MSB_KsessID")) = m.cls (pair (fr σ94 "LSB_KsessID") (fr σ94 "MSB_KsessID")) := (eq106.trans eq109)
  have eq111 : m.cls (fr σ6 "MSB_KsessID") = m.cls (fr σ94 "MSB_KsessID") := (AgreementEvents.parts m eq110).2
  have eq112 : m.cls (fr σ97 "MSB_KsessID") = m.cls (fr σ94 "MSB_KsessID") := Option.some.inj (col args97 14)
  have eq113 : m.cls (fr σ101 "MSB_KsessID") = m.cls (fr σ97 "MSB_KsessID") := Option.some.inj (col args101 14)
  have eq114 : m.cls (fr σ7 "MSB_KsessID") = m.cls (fr σ101 "MSB_KsessID") := (eq102.trans (eq103.trans (eq108.trans (eq111.trans (eq112.symm.trans eq113.symm)))))
  have joined7_101 := f7.sameAllocation f101 valid (by decide +kernel) eq114 (List.getElem_mem (n := 7) (by change 7 < 10; decide)) (List.getElem_mem (n := 7) (by change 7 < 10; decide))
  have projection115 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[5]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined7_101
  change some (m.cls (fr σ7 "UP_Se_Po")) = some (m.cls (fr σ101 "UP_Se_Po")) at projection115
  have eq115 : m.cls (fr σ7 "UP_Se_Po") = m.cls (fr σ101 "UP_Se_Po") := Option.some.inj projection115
  have eq116 : m.cls (fr σ7 "UP_Se_Po") = m.cls (fr σ5 "UP_Se_Po") := Option.some.inj (col args7 13)
  have eq117 : m.cls (fr σ5 "UP_Se_Po") = m.cls (fr σ2 "UP_Se_Po") := Option.some.inj (col args5 13)
  have eq118 : m.cls (fr σ2 "UP_Se_Po") = m.cls (fr σ1 "UP_Se_Po") := Option.some.inj (col args2 13)
  have eq119 : m.cls (fr σ4 "UP_Se_Po") = m.cls (fr σ1 "UP_Se_Po") := (eq99.trans (eq100.symm.trans (eq101.symm.trans (eq115.symm.trans (eq116.trans (eq117.trans eq118))))))
  exact ⟨i4,σ4,by omega,f4,eq17,eq75,eq119⟩

end CP_5G_Prose_authentication_protocol.HandsetCompletionLink
