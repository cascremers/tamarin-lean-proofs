import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.RelayCompletion
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.CommandAuthentication
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.IdentifierAuthentication

namespace UP_5G_Prose_authentication_protocol.HandsetCompletionLink
open Tamarin.Semantics CorpusLarge.Prose CorpusLarge.Prose.Derivation
abbrev m := Variant.up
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
  K_sessID : m.cls (v τ "KsessID") = m.cls (v σ "KsessID")
  K_relay_sess : m.cls (v τ "K_relay_sess") = m.cls (v σ "K_relay_sess")
  K_relay_enc : m.cls (v τ "K_relay_enc") = m.cls (v σ "K_relay_enc")
  K_relay_int : m.cls (v τ "K_relay_int") = m.cls (v σ "K_relay_int")
  UP_PRUKID : m.cls (v τ "UP_PRUKID") = m.cls (v σ "UP_PRUKID")
  K_NRp : m.cls (v τ "K_NRp") = m.cls (v σ "K_NRp")
  RSC : m.cls (fr τ "RSC") = m.cls (fr σ "RSC")
  SeCap : m.cls (fr τ "SeCap") = m.cls (fr σ "SeCap")
  CPsecurity_policy : m.cls (fr τ "CP_Se_Po") = m.cls (fr σ "CP_Se_Po")

/-- Recover the peer firing and its matching event data. -/
theorem origin {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i1 σ1} (f1 : Execution.Fired T ex i1 R[26] σ1) (clean : NoChannelLeak m ex)
    (hidden : QuietHome m ex (m.cls (fr σ1 "idHN"))) :
    ∃ j τ, j < i1 ∧ Execution.Fired T ex j R[25] τ ∧ Fields τ σ1 := by
  obtain ⟨i3,σ3,lt3,f3,args3⟩ := RelayCompletion.relay valid f1 clean hidden
  obtain ⟨ep,he,σ5,i5,lt5,f5,fact5⟩ := f3.origin valid R[25].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[23],R[23].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args5 := congrArg (fun f : GFact FV PV E => f.args) fact5
  have eq1 : m.cls (fr σ5 "supi_relay") = m.cls (fr σ3 "supi_relay") := Option.some.inj (col args5 6)
  obtain ⟨ep,he,σ8,i8,lt8,f8,fact8⟩ := f5.origin valid R[23].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[19],R[19].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args8 := congrArg (fun f : GFact FV PV E => f.args) fact8
  have eq2 : m.cls (fr σ8 "supi_relay") = m.cls (fr σ5 "supi_relay") := Option.some.inj (col args8 6)
  obtain ⟨ep,he,σ10,i10,lt10,f10,fact10⟩ := f8.origin valid R[19].premises[4] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args10 := congrArg (fun f : GFact FV PV E => f.args) fact10
  have eq3 : m.cls (fr σ10 "supi_relay") = m.cls (fr σ8 "supi_relay") := Option.some.inj (col args10 1)
  obtain ⟨ep,he,σ2,i2,lt2,f2,fact2⟩ := f1.origin valid R[26].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[24],R[24].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  obtain ⟨ep,he,σ4,i4,lt4,f4,fact4⟩ := f2.origin valid R[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[18],R[18].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args4 := congrArg (fun f : GFact FV PV E => f.args) fact4
  obtain ⟨ep,he,σ7,i7,lt7,f7,fact7⟩ := f4.origin valid R[18].premises[3] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args7 := congrArg (fun f : GFact FV PV E => f.args) fact7
  have eq4 : m.cls (fr σ7 "User_info_relay") = m.cls (fr σ4 "User_info_relay") := Option.some.inj (col args7 0)
  have eq5 : m.cls (fr σ4 "User_info_relay") = m.cls (fr σ2 "User_info_relay") := Option.some.inj (col args4 3)
  have eq6 : m.cls (fr σ2 "User_info_relay") = m.cls (fr σ1 "User_info_relay") := Option.some.inj (col args2 3)
  have eq7 : m.cls (pair (fr σ3 "User_info_relay") (v σ3 "KsessID")) = m.cls (pair (fr σ1 "User_info_relay") (v σ1 "KsessID")) := Option.some.inj (col args3 1)
  have eq8 : m.cls (fr σ1 "User_info_relay") = m.cls (fr σ3 "User_info_relay") := (AgreementEvents.parts m eq7.symm).1
  have eq9 : m.cls (fr σ5 "User_info_relay") = m.cls (fr σ3 "User_info_relay") := Option.some.inj (col args5 3)
  have eq10 : m.cls (fr σ8 "User_info_relay") = m.cls (fr σ5 "User_info_relay") := Option.some.inj (col args8 3)
  have eq11 : m.cls (fr σ10 "User_info_relay") = m.cls (fr σ8 "User_info_relay") := Option.some.inj (col args10 0)
  have eq12 : m.cls (fr σ7 "User_info_relay") = m.cls (fr σ10 "User_info_relay") := (eq4.trans (eq5.trans (eq6.trans (eq8.trans (eq9.symm.trans (eq10.symm.trans eq11.symm))))))
  have joined7_10 := f7.sameAllocation f10 valid (by decide +kernel) eq12 (List.getElem_mem (n := 0) (by change 0 < 3; decide)) (List.getElem_mem (n := 0) (by change 0 < 3; decide))
  have projection13 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[2]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined7_10
  change some (m.cls (fr σ7 "supi_relay")) = some (m.cls (fr σ10 "supi_relay")) at projection13
  have eq13 : m.cls (fr σ7 "supi_relay") = m.cls (fr σ10 "supi_relay") := Option.some.inj projection13
  have eq14 : m.cls (fr σ7 "supi_relay") = m.cls (fr σ4 "supi_relay") := Option.some.inj (col args7 1)
  have eq15 : m.cls (fr σ4 "supi_relay") = m.cls (fr σ2 "supi_relay") := Option.some.inj (col args4 0)
  have eq16 : m.cls (fr σ2 "supi_relay") = m.cls (fr σ1 "supi_relay") := Option.some.inj (col args2 0)
  have eq17 : m.cls (fr σ3 "supi_relay") = m.cls (fr σ1 "supi_relay") := (eq1.symm.trans (eq2.symm.trans (eq3.symm.trans (eq13.symm.trans (eq14.trans (eq15.trans eq16))))))
  have eq18 : m.cls (fr σ5 "supi") = m.cls (fr σ3 "supi") := Option.some.inj (col args5 2)
  have eq19 : m.cls (fr σ8 "supi") = m.cls (fr σ5 "supi") := Option.some.inj (col args8 2)
  obtain ⟨ep,he,σ9,i9,lt9,f9,args9⟩ := Path.sessionTransmission valid clean f5 R[23].premises[2] (List.getElem_mem ..) rfl
    "relay_auth_request" (RelaySession.content R[23].premises[2] σ5) rfl
  change ep ∈ [(R[22],R[22].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,σ11,i11,lt11,f11,fact11⟩ := f9.origin valid R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args11 := congrArg (fun f : GFact FV PV E => f.args) fact11
  obtain ⟨ep,he,σ14,i14,lt14,f14,args14⟩ := Path.sessionTransmission valid clean f11 R[20].premises[3] (List.getElem_mem ..) rfl
    "relaykeyrequest" (RelaySession.content R[20].premises[3] σ11) rfl
  change ep ∈ [(R[19],R[19].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq20 : m.cls (fr σ8 "transactionid") = m.cls (fr σ5 "transactionid") := Option.some.inj (col args8 0)
  have eq21 : m.cls (v σ9 "transactionid") = m.cls (fr σ5 "transactionid") := Option.some.inj (col args9 0)
  have eq22 : m.cls (v σ11 "transactionid") = m.cls (v σ9 "transactionid") := Option.some.inj (col args11 0)
  have eq23 : m.cls (fr σ14 "transactionid") = m.cls (v σ11 "transactionid") := Option.some.inj (col args14 0)
  have eq24 : m.cls (fr σ8 "transactionid") = m.cls (fr σ14 "transactionid") := (eq20.trans (eq21.symm.trans (eq22.symm.trans eq23.symm)))
  have joined8_14 := f8.sameAllocation f14 valid (by decide +kernel) eq24 (List.getElem_mem (n := 0) (by change 0 < 5; decide)) (List.getElem_mem (n := 0) (by change 0 < 5; decide))
  have projection25 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[2]?) joined8_14
  change some (m.cls (fr σ8 "supi")) = some (m.cls (fr σ14 "supi")) at projection25
  have eq25 : m.cls (fr σ8 "supi") = m.cls (fr σ14 "supi") := Option.some.inj projection25
  have eq26 : m.cls (R[19].conclusions[1].args[3].inst σ14) = m.cls (R[20].premises[3].args[3].inst σ11) := Option.some.inj (col args14 3)
  have eq27 : m.cls (pair (v σ11 "transactionid") (pair (pair (call "aenc" (pair (fr σ11 "supi") (fr σ11 "R")) (v σ11 "pk_HN")) (v σ11 "idHN")) (pair (v σ11 "RSC") (pair (v σ11 "Nonce1") (fr σ11 "PLMNID"))))) = m.cls (pair (fr σ14 "transactionid") (pair (pair (call "aenc" (pair (fr σ14 "supi") (fr σ14 "R")) (v σ14 "pk_HN")) (fr σ14 "idHN")) (pair (fr σ14 "RSC") (pair (v σ14 "Nonce1") (fr σ14 "PLMNID"))))) := (AgreementEvents.parts m eq26.symm).2
  have eq28 : m.cls (pair (pair (call "aenc" (pair (fr σ11 "supi") (fr σ11 "R")) (v σ11 "pk_HN")) (v σ11 "idHN")) (pair (v σ11 "RSC") (pair (v σ11 "Nonce1") (fr σ11 "PLMNID")))) = m.cls (pair (pair (call "aenc" (pair (fr σ14 "supi") (fr σ14 "R")) (v σ14 "pk_HN")) (fr σ14 "idHN")) (pair (fr σ14 "RSC") (pair (v σ14 "Nonce1") (fr σ14 "PLMNID")))) := (AgreementEvents.parts m eq27).2
  have eq29 : m.cls (pair (call "aenc" (pair (fr σ11 "supi") (fr σ11 "R")) (v σ11 "pk_HN")) (v σ11 "idHN")) = m.cls (pair (call "aenc" (pair (fr σ14 "supi") (fr σ14 "R")) (v σ14 "pk_HN")) (fr σ14 "idHN")) := (AgreementEvents.parts m eq28).1
  have eq30 : m.cls (call "aenc" (pair (fr σ11 "supi") (fr σ11 "R")) (v σ11 "pk_HN")) = m.cls (call "aenc" (pair (fr σ14 "supi") (fr σ14 "R")) (v σ14 "pk_HN")) := (AgreementEvents.parts m eq29).1
  have eq31 : m.cls (pair (fr σ11 "supi") (fr σ11 "R")) = m.cls (pair (fr σ14 "supi") (fr σ14 "R")) := TamarinDyLean.free_application_argument Path.sessionSig (f := "aenc") (xs := [(pair (fr σ11 "supi") (fr σ11 "R")),(v σ11 "pk_HN")]) (ys := [(pair (fr σ14 "supi") (fr σ14 "R")),(v σ14 "pk_HN")]) (by decide +kernel) (by decide : T.sig.hasSym "aenc" 2 = true) (by decide : T.sig.hasSym "aenc" 2 = true) eq30 0 rfl rfl (T.built_term (by intro h; contradiction) f11.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel)) (T.built_term (by intro h; contradiction) f14.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel))
  have eq32 : m.cls (fr σ11 "supi") = m.cls (fr σ14 "supi") := (AgreementEvents.parts m eq31).1
  obtain ⟨ep,he,σ12,i12,lt12,f12,args12⟩ := Path.sessionTransmission valid clean f9 R[22].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateResponse" (RelaySession.content R[22].premises[1] σ9) rfl
  change ep ∈ [(R[21],R[21].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,σ15,i15,lt15,f15,args15⟩ := Path.sessionTransmission valid clean f12 R[21].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateRequest" (RelaySession.content R[21].premises[1] σ12) rfl
  change ep ∈ [(R[20],R[20].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq33 : m.cls (fr σ11 "cid") = m.cls (fr σ9 "cid") := Option.some.inj (col args11 9)
  have eq34 : m.cls (fr σ12 "cid") = m.cls (fr σ9 "cid") := Option.some.inj (col args12 0)
  have eq35 : m.cls (fr σ15 "cid") = m.cls (fr σ12 "cid") := Option.some.inj (col args15 0)
  have eq36 : m.cls (fr σ11 "cid") = m.cls (fr σ15 "cid") := (eq33.trans (eq34.symm.trans eq35.symm))
  have joined11_15 := f11.sameAllocation f15 valid (by decide +kernel) eq36 (List.getElem_mem (n := 1) (by change 1 < 4; decide)) (List.getElem_mem (n := 1) (by change 1 < 4; decide))
  have projection37 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[3]?) joined11_15
  change some (m.cls (fr σ11 "supi")) = some (m.cls (fr σ15 "supi")) at projection37
  have eq37 : m.cls (fr σ11 "supi") = m.cls (fr σ15 "supi") := Option.some.inj projection37
  have eq38 : m.cls (R[20].conclusions[1].args[3].inst σ15) = m.cls (R[21].premises[1].args[3].inst σ12) := Option.some.inj (col args15 3)
  have eq39 : m.cls (pair (pair (call "aenc" (pair (fr σ12 "supi") (fr σ12 "R")) (.app "pk" [(fr σ12 "sk_HN")])) (fr σ12 "idHN")) (pair (fr σ12 "RSC") (pair (v σ12 "Nonce1") (pair (fr σ12 "supi_relay") (fr σ12 "PLMNID"))))) = m.cls (pair (pair (call "aenc" (pair (fr σ15 "supi") (fr σ15 "R")) (v σ15 "pk_HN")) (v σ15 "idHN")) (pair (v σ15 "RSC") (pair (v σ15 "Nonce1") (pair (v σ15 "supi_relay") (fr σ15 "PLMNID"))))) := (AgreementEvents.parts m eq38.symm).2
  have eq40 : m.cls (pair (call "aenc" (pair (fr σ12 "supi") (fr σ12 "R")) (.app "pk" [(fr σ12 "sk_HN")])) (fr σ12 "idHN")) = m.cls (pair (call "aenc" (pair (fr σ15 "supi") (fr σ15 "R")) (v σ15 "pk_HN")) (v σ15 "idHN")) := (AgreementEvents.parts m eq39).1
  have eq41 : m.cls (call "aenc" (pair (fr σ12 "supi") (fr σ12 "R")) (.app "pk" [(fr σ12 "sk_HN")])) = m.cls (call "aenc" (pair (fr σ15 "supi") (fr σ15 "R")) (v σ15 "pk_HN")) := (AgreementEvents.parts m eq40).1
  have eq42 : m.cls (pair (fr σ12 "supi") (fr σ12 "R")) = m.cls (pair (fr σ15 "supi") (fr σ15 "R")) := TamarinDyLean.free_application_argument Path.sessionSig (f := "aenc") (xs := [(pair (fr σ12 "supi") (fr σ12 "R")),(.app "pk" [(fr σ12 "sk_HN")])]) (ys := [(pair (fr σ15 "supi") (fr σ15 "R")),(v σ15 "pk_HN")]) (by decide +kernel) (by decide : T.sig.hasSym "aenc" 2 = true) (by decide : T.sig.hasSym "aenc" 2 = true) eq41 0 rfl rfl (T.built_term (by intro h; contradiction) f12.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel)) (T.built_term (by intro h; contradiction) f15.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel))
  have eq43 : m.cls (fr σ12 "supi") = m.cls (fr σ15 "supi") := (AgreementEvents.parts m eq42).1
  have eq44 : m.cls (R[24].conclusions[0].args[22].inst σ2) = m.cls (v σ1 "K_relay_int") := Option.some.inj (col args2 22)
  have eq45 : m.cls (v σ3 "K_relay_int") = m.cls (v σ1 "K_relay_int") := Option.some.inj (col args3 0)
  have eq46 : m.cls (R[23].conclusions[0].args[19].inst σ5) = m.cls (v σ3 "K_relay_int") := Option.some.inj (col args5 19)
  have eq47 : m.cls (R[24].conclusions[0].args[22].inst σ2) = m.cls (R[23].conclusions[0].args[19].inst σ5) := (eq44.trans (eq45.symm.trans eq46.symm))
  have eq48 : m.cls (R[24].conclusions[0].args[20].inst σ2) = m.cls (call "KDF" (v σ5 "K_NRp") (pair (v σ5 "Nonce1") (fr σ5 "Nonce2"))) := (binaryFields m (name := "KDF") (by decide) eq47).1
  have eq49 : m.cls (R[24].conclusions[0].args[18].inst σ2) = m.cls (v σ5 "K_NRp") := (binaryFields m (name := "KDF") (by decide) eq48).1
  have eq50 : m.cls (R[21].conclusions[2].args[3].inst σ12) = m.cls (R[22].premises[1].args[3].inst σ9) := Option.some.inj (col args12 3)
  have eq51 : m.cls (R[21].actions[1].args[0].inst σ12) = m.cls (R[22].actions[0].args[0].inst σ9) := (AgreementEvents.parts m eq50).2
  have eq52 : m.cls (R[22].conclusions[1].args[3].inst σ9) = m.cls (R[23].premises[2].args[3].inst σ5) := Option.some.inj (col args9 3)
  have eq53 : m.cls (pair (v σ5 "K_NRp") (pair (fr σ5 "Nonce2") (pair (v σ5 "UP_PRUKID") (pair (v σ5 "RAND") (pair (v σ5 "AUTN") (pair (v σ5 "P_TID") (v σ5 "GPI_MAC"))))))) = m.cls (R[22].actions[0].args[0].inst σ9) := (AgreementEvents.parts m eq52.symm).2
  have eq54 : m.cls (R[21].actions[1].args[0].inst σ12) = m.cls (pair (v σ5 "K_NRp") (pair (fr σ5 "Nonce2") (pair (v σ5 "UP_PRUKID") (pair (v σ5 "RAND") (pair (v σ5 "AUTN") (pair (v σ5 "P_TID") (v σ5 "GPI_MAC"))))))) := (eq51.trans eq53.symm)
  have eq55 : m.cls (R[21].actions[7].args[2].inst σ12) = m.cls (v σ5 "K_NRp") := (AgreementEvents.parts m eq54).1
  have eq56 : m.cls (R[24].conclusions[0].args[18].inst σ2) = m.cls (R[21].actions[7].args[2].inst σ12) := (eq49.trans eq55.symm)
  have eq57 : m.cls (R[24].conclusions[0].args[16].inst σ2) = m.cls (R[21].actions[3].args[2].inst σ12) := (binaryFields m (name := "KDF") (by decide) eq56).1
  have eq58 : m.cls (pair (v σ2 "RAND") (pair (fr σ2 "supi") (fr σ2 "idHN"))) = m.cls (pair (fr σ12 "RAND") (pair (fr σ12 "supi") (fr σ12 "idHN"))) := (binaryFields m (name := "KDF") (by decide) eq57).2
  have eq59 : m.cls (pair (fr σ2 "supi") (fr σ2 "idHN")) = m.cls (pair (fr σ12 "supi") (fr σ12 "idHN")) := (AgreementEvents.parts m eq58).2
  have eq60 : m.cls (fr σ2 "supi") = m.cls (fr σ12 "supi") := (AgreementEvents.parts m eq59).1
  have eq61 : m.cls (fr σ2 "supi") = m.cls (fr σ1 "supi") := Option.some.inj (col args2 1)
  have eq62 : m.cls (fr σ3 "supi") = m.cls (fr σ1 "supi") := (eq18.symm.trans (eq19.symm.trans (eq25.trans (eq32.symm.trans (eq37.trans (eq43.symm.trans (eq60.symm.trans eq61)))))))
  have eq63 : m.cls (v σ5 "idHN") = m.cls (v σ3 "idHN") := Option.some.inj (col args5 5)
  have eq64 : m.cls (fr σ8 "idHN") = m.cls (v σ5 "idHN") := Option.some.inj (col args8 5)
  have projection65 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[5]?) joined8_14
  change some (m.cls (fr σ8 "idHN")) = some (m.cls (fr σ14 "idHN")) at projection65
  have eq65 : m.cls (fr σ8 "idHN") = m.cls (fr σ14 "idHN") := Option.some.inj projection65
  have eq66 : m.cls (v σ11 "idHN") = m.cls (fr σ14 "idHN") := (AgreementEvents.parts m eq29).2
  have eq67 : m.cls (v σ11 "idHN") = m.cls (v σ9 "idHN") := Option.some.inj (col args11 6)
  have eq68 : m.cls (fr σ12 "idHN") = m.cls (v σ9 "idHN") := Option.some.inj (col args12 1)
  have eq69 : m.cls (fr σ2 "idHN") = m.cls (fr σ12 "idHN") := (AgreementEvents.parts m eq59).2
  have eq70 : m.cls (fr σ2 "idHN") = m.cls (fr σ1 "idHN") := Option.some.inj (col args2 4)
  have eq71 : m.cls (v σ3 "idHN") = m.cls (fr σ1 "idHN") := (eq63.symm.trans (eq64.symm.trans (eq65.trans (eq66.symm.trans (eq67.trans (eq68.symm.trans (eq69.symm.trans eq70)))))))
  have hidden24 : QuietHome m ex (m.cls (v σ3 "idHN")) := by rw [eq71]; exact hidden
  obtain ⟨i24,σ24,lt24,f24,args24⟩ := RelayCompletion.handset valid f3 clean hidden24
  have eq72 : m.cls (pair (fr σ24 "UP_Se_Po") (pair (fr σ24 "LSB_KsessID") (fr σ24 "MSB_KsessID"))) = m.cls (pair (fr σ3 "UP_Se_Po") (v σ3 "KsessID")) := Option.some.inj (col args24 1)
  have eq73 : m.cls (fr σ3 "UP_Se_Po") = m.cls (fr σ24 "UP_Se_Po") := (AgreementEvents.parts m eq72.symm).1
  obtain ⟨ep,he,σ30,i30,lt30,f30,fact30⟩ := f24.origin valid R[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[18],R[18].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args30 := congrArg (fun f : GFact FV PV E => f.args) fact30
  have eq74 : m.cls (fr σ30 "UP_Se_Po") = m.cls (fr σ24 "UP_Se_Po") := Option.some.inj (col args30 13)
  have eq75 : m.cls (fr σ4 "MSB_KsessID") = m.cls (fr σ2 "MSB_KsessID") := Option.some.inj (col args4 14)
  have eq76 : m.cls (pair (fr σ2 "LSB_KsessID") (fr σ2 "MSB_KsessID")) = m.cls (v σ1 "KsessID") := Option.some.inj (col args2 23)
  have eq77 : m.cls (v σ1 "KsessID") = m.cls (v σ3 "KsessID") := (AgreementEvents.parts m eq7.symm).2
  have eq78 : m.cls (pair (fr σ5 "LSB_KsessID") (fr σ5 "MSB_KsessID")) = m.cls (v σ3 "KsessID") := Option.some.inj (col args5 20)
  have eq79 : m.cls (pair (fr σ2 "LSB_KsessID") (fr σ2 "MSB_KsessID")) = m.cls (pair (fr σ5 "LSB_KsessID") (fr σ5 "MSB_KsessID")) := (eq76.trans (eq77.trans eq78.symm))
  have eq80 : m.cls (fr σ2 "MSB_KsessID") = m.cls (fr σ5 "MSB_KsessID") := (AgreementEvents.parts m eq79).2
  have eq81 : m.cls (v σ3 "KsessID") = m.cls (pair (fr σ24 "LSB_KsessID") (fr σ24 "MSB_KsessID")) := (AgreementEvents.parts m eq72.symm).2
  have eq82 : m.cls (pair (fr σ5 "LSB_KsessID") (fr σ5 "MSB_KsessID")) = m.cls (pair (fr σ24 "LSB_KsessID") (fr σ24 "MSB_KsessID")) := (eq78.trans eq81)
  have eq83 : m.cls (fr σ5 "MSB_KsessID") = m.cls (fr σ24 "MSB_KsessID") := (AgreementEvents.parts m eq82).2
  have eq84 : m.cls (fr σ30 "MSB_KsessID") = m.cls (fr σ24 "MSB_KsessID") := Option.some.inj (col args30 14)
  have eq85 : m.cls (fr σ4 "MSB_KsessID") = m.cls (fr σ30 "MSB_KsessID") := (eq75.trans (eq80.trans (eq83.trans eq84.symm)))
  have joined4_30 := f4.sameAllocation f30 valid (by decide +kernel) eq85 (List.getElem_mem (n := 8) (by change 8 < 10; decide)) (List.getElem_mem (n := 8) (by change 8 < 10; decide))
  have projection86 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[6]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined4_30
  change some (m.cls (fr σ4 "UP_Se_Po")) = some (m.cls (fr σ30 "UP_Se_Po")) at projection86
  have eq86 : m.cls (fr σ4 "UP_Se_Po") = m.cls (fr σ30 "UP_Se_Po") := Option.some.inj projection86
  have eq87 : m.cls (fr σ4 "UP_Se_Po") = m.cls (fr σ2 "UP_Se_Po") := Option.some.inj (col args4 13)
  have eq88 : m.cls (fr σ2 "UP_Se_Po") = m.cls (fr σ1 "UP_Se_Po") := Option.some.inj (col args2 13)
  have eq89 : m.cls (fr σ3 "UP_Se_Po") = m.cls (fr σ1 "UP_Se_Po") := (eq73.trans (eq74.symm.trans (eq86.symm.trans (eq87.trans eq88))))
  have eq90 : m.cls (call "KDF" (v σ5 "K_NRp") (pair (v σ5 "Nonce1") (fr σ5 "Nonce2"))) = m.cls (v σ3 "K_relay_sess") := Option.some.inj (col args5 17)
  have eq91 : m.cls (R[24].conclusions[0].args[20].inst σ2) = m.cls (v σ1 "K_relay_sess") := Option.some.inj (col args2 20)
  have eq92 : m.cls (v σ3 "K_relay_sess") = m.cls (v σ1 "K_relay_sess") := (eq90.symm.trans (eq48.symm.trans eq91))
  have eq93 : m.cls (R[23].conclusions[0].args[18].inst σ5) = m.cls (v σ3 "K_relay_enc") := Option.some.inj (col args5 18)
  have eq94 : m.cls (R[24].conclusions[0].args[21].inst σ2) = m.cls (R[23].conclusions[0].args[18].inst σ5) := binaryCong m "KDF" eq48 rfl
  have eq95 : m.cls (R[24].conclusions[0].args[21].inst σ2) = m.cls (v σ1 "K_relay_enc") := Option.some.inj (col args2 21)
  have eq96 : m.cls (v σ3 "K_relay_enc") = m.cls (v σ1 "K_relay_enc") := (eq93.symm.trans (eq94.symm.trans eq95))
  have eq97 : m.cls (v σ5 "UP_PRUKID") = m.cls (v σ3 "UP_PRUKID") := Option.some.inj (col args5 15)
  have hidden22 : QuietHome m ex (m.cls (fr σ2 "idHN")) := by rw [eq70]; exact hidden
  obtain ⟨i22,σ22,lt22,f22,args22⟩ := CommandAuthentication.sender valid f2 clean hidden22
  have eq98 : m.cls (fr σ2 "LSB_KsessID") = m.cls (fr σ5 "LSB_KsessID") := (AgreementEvents.parts m eq79).1
  have eq99 : m.cls (pair (fr σ22 "CP_Se_Po") (pair (fr σ22 "User_info_relay") (pair (fr σ22 "PLMNID") (pair (fr σ22 "Nonce2") (pair (fr σ22 "SeCap") (pair (fr σ22 "LSB_KsessID") (pair (v σ22 "RAND") (pair (v σ22 "AUTN") (pair (v σ22 "P_TID") (v σ22 "GPI_MAC")))))))))) = m.cls (pair (fr σ2 "CP_Se_Po") (pair (fr σ2 "User_info_relay") (pair (fr σ2 "PLMNID") (pair (fr σ2 "Nonce2") (pair (fr σ2 "SeCap") (pair (fr σ2 "LSB_KsessID") (pair (v σ2 "RAND") (pair (pair (call "xor" (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (call "f5" (fr σ2 "k") (v σ2 "RAND"))) (call "f1" (fr σ2 "k") (pair (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (v σ2 "RAND")))) (pair (call "senc" (v σ2 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_integrity")))) (pair (v σ2 "RAND") (pair (pair (call "xor" (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (call "f5" (fr σ2 "k") (v σ2 "RAND"))) (call "f1" (fr σ2 "k") (pair (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (v σ2 "RAND")))) (call "senc" (v σ2 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_confidentiality"))))))))))))))))) := Option.some.inj (col args22 1)
  have eq100 : m.cls (pair (fr σ2 "User_info_relay") (pair (fr σ2 "PLMNID") (pair (fr σ2 "Nonce2") (pair (fr σ2 "SeCap") (pair (fr σ2 "LSB_KsessID") (pair (v σ2 "RAND") (pair (pair (call "xor" (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (call "f5" (fr σ2 "k") (v σ2 "RAND"))) (call "f1" (fr σ2 "k") (pair (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (v σ2 "RAND")))) (pair (call "senc" (v σ2 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_integrity")))) (pair (v σ2 "RAND") (pair (pair (call "xor" (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (call "f5" (fr σ2 "k") (v σ2 "RAND"))) (call "f1" (fr σ2 "k") (pair (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (v σ2 "RAND")))) (call "senc" (v σ2 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_confidentiality")))))))))))))))) = m.cls (pair (fr σ22 "User_info_relay") (pair (fr σ22 "PLMNID") (pair (fr σ22 "Nonce2") (pair (fr σ22 "SeCap") (pair (fr σ22 "LSB_KsessID") (pair (v σ22 "RAND") (pair (v σ22 "AUTN") (pair (v σ22 "P_TID") (v σ22 "GPI_MAC"))))))))) := (AgreementEvents.parts m eq99.symm).2
  have eq101 : m.cls (pair (fr σ2 "PLMNID") (pair (fr σ2 "Nonce2") (pair (fr σ2 "SeCap") (pair (fr σ2 "LSB_KsessID") (pair (v σ2 "RAND") (pair (pair (call "xor" (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (call "f5" (fr σ2 "k") (v σ2 "RAND"))) (call "f1" (fr σ2 "k") (pair (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (v σ2 "RAND")))) (pair (call "senc" (v σ2 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_integrity")))) (pair (v σ2 "RAND") (pair (pair (call "xor" (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (call "f5" (fr σ2 "k") (v σ2 "RAND"))) (call "f1" (fr σ2 "k") (pair (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (v σ2 "RAND")))) (call "senc" (v σ2 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_confidentiality"))))))))))))))) = m.cls (pair (fr σ22 "PLMNID") (pair (fr σ22 "Nonce2") (pair (fr σ22 "SeCap") (pair (fr σ22 "LSB_KsessID") (pair (v σ22 "RAND") (pair (v σ22 "AUTN") (pair (v σ22 "P_TID") (v σ22 "GPI_MAC")))))))) := (AgreementEvents.parts m eq100).2
  have eq102 : m.cls (pair (fr σ2 "Nonce2") (pair (fr σ2 "SeCap") (pair (fr σ2 "LSB_KsessID") (pair (v σ2 "RAND") (pair (pair (call "xor" (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (call "f5" (fr σ2 "k") (v σ2 "RAND"))) (call "f1" (fr σ2 "k") (pair (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (v σ2 "RAND")))) (pair (call "senc" (v σ2 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_integrity")))) (pair (v σ2 "RAND") (pair (pair (call "xor" (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (call "f5" (fr σ2 "k") (v σ2 "RAND"))) (call "f1" (fr σ2 "k") (pair (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (v σ2 "RAND")))) (call "senc" (v σ2 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_confidentiality")))))))))))))) = m.cls (pair (fr σ22 "Nonce2") (pair (fr σ22 "SeCap") (pair (fr σ22 "LSB_KsessID") (pair (v σ22 "RAND") (pair (v σ22 "AUTN") (pair (v σ22 "P_TID") (v σ22 "GPI_MAC"))))))) := (AgreementEvents.parts m eq101).2
  have eq103 : m.cls (pair (fr σ2 "SeCap") (pair (fr σ2 "LSB_KsessID") (pair (v σ2 "RAND") (pair (pair (call "xor" (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (call "f5" (fr σ2 "k") (v σ2 "RAND"))) (call "f1" (fr σ2 "k") (pair (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (v σ2 "RAND")))) (pair (call "senc" (v σ2 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_integrity")))) (pair (v σ2 "RAND") (pair (pair (call "xor" (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (call "f5" (fr σ2 "k") (v σ2 "RAND"))) (call "f1" (fr σ2 "k") (pair (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (v σ2 "RAND")))) (call "senc" (v σ2 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_confidentiality"))))))))))))) = m.cls (pair (fr σ22 "SeCap") (pair (fr σ22 "LSB_KsessID") (pair (v σ22 "RAND") (pair (v σ22 "AUTN") (pair (v σ22 "P_TID") (v σ22 "GPI_MAC")))))) := (AgreementEvents.parts m eq102).2
  have eq104 : m.cls (pair (fr σ2 "LSB_KsessID") (pair (v σ2 "RAND") (pair (pair (call "xor" (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (call "f5" (fr σ2 "k") (v σ2 "RAND"))) (call "f1" (fr σ2 "k") (pair (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (v σ2 "RAND")))) (pair (call "senc" (v σ2 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_integrity")))) (pair (v σ2 "RAND") (pair (pair (call "xor" (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (call "f5" (fr σ2 "k") (v σ2 "RAND"))) (call "f1" (fr σ2 "k") (pair (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (v σ2 "RAND")))) (call "senc" (v σ2 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_confidentiality")))))))))))) = m.cls (pair (fr σ22 "LSB_KsessID") (pair (v σ22 "RAND") (pair (v σ22 "AUTN") (pair (v σ22 "P_TID") (v σ22 "GPI_MAC"))))) := (AgreementEvents.parts m eq103).2
  have eq105 : m.cls (fr σ2 "LSB_KsessID") = m.cls (fr σ22 "LSB_KsessID") := (AgreementEvents.parts m eq104).1
  have eq106 : m.cls (fr σ5 "LSB_KsessID") = m.cls (fr σ22 "LSB_KsessID") := (eq98.symm.trans eq105)
  have joined5_22 := f5.sameAllocation f22 valid (by decide +kernel) eq106 (List.getElem_mem (n := 0) (by change 0 < 3; decide)) (List.getElem_mem (n := 0) (by change 0 < 3; decide))
  have projection107 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[15]?) joined5_22
  change some (m.cls (v σ5 "UP_PRUKID")) = some (m.cls (v σ22 "UP_PRUKID")) at projection107
  have eq107 : m.cls (v σ5 "UP_PRUKID") = m.cls (v σ22 "UP_PRUKID") := Option.some.inj projection107
  obtain ⟨ep,he,σ26,i26,lt26,f26,args26⟩ := Path.sessionTransmission valid clean f22 R[23].premises[2] (List.getElem_mem ..) rfl
    "relay_auth_request" (RelaySession.content R[23].premises[2] σ22) rfl
  change ep ∈ [(R[22],R[22].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq108 : m.cls (R[22].conclusions[1].args[3].inst σ26) = m.cls (R[23].premises[2].args[3].inst σ22) := Option.some.inj (col args26 3)
  have eq109 : m.cls (pair (v σ22 "K_NRp") (pair (fr σ22 "Nonce2") (pair (v σ22 "UP_PRUKID") (pair (v σ22 "RAND") (pair (v σ22 "AUTN") (pair (v σ22 "P_TID") (v σ22 "GPI_MAC"))))))) = m.cls (R[22].actions[0].args[0].inst σ26) := (AgreementEvents.parts m eq108.symm).2
  have eq110 : m.cls (pair (fr σ22 "Nonce2") (pair (v σ22 "UP_PRUKID") (pair (v σ22 "RAND") (pair (v σ22 "AUTN") (pair (v σ22 "P_TID") (v σ22 "GPI_MAC")))))) = m.cls (pair (fr σ26 "Nonce2") (pair (v σ26 "UP_PRUKID") (pair (v σ26 "RAND") (pair (v σ26 "AUTN") (pair (v σ26 "P_TID") (v σ26 "GPI_MAC")))))) := (AgreementEvents.parts m eq109).2
  have eq111 : m.cls (pair (v σ22 "UP_PRUKID") (pair (v σ22 "RAND") (pair (v σ22 "AUTN") (pair (v σ22 "P_TID") (v σ22 "GPI_MAC"))))) = m.cls (pair (v σ26 "UP_PRUKID") (pair (v σ26 "RAND") (pair (v σ26 "AUTN") (pair (v σ26 "P_TID") (v σ26 "GPI_MAC"))))) := (AgreementEvents.parts m eq110).2
  have eq112 : m.cls (v σ22 "UP_PRUKID") = m.cls (v σ26 "UP_PRUKID") := (AgreementEvents.parts m eq111).1
  obtain ⟨ep,he,σ33,i33,lt33,f33,args33⟩ := Path.sessionTransmission valid clean f26 R[22].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateResponse" (RelaySession.content R[22].premises[1] σ26) rfl
  change ep ∈ [(R[21],R[21].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq113 : m.cls (R[21].conclusions[2].args[3].inst σ33) = m.cls (R[22].premises[1].args[3].inst σ26) := Option.some.inj (col args33 3)
  have eq114 : m.cls (R[21].actions[1].args[0].inst σ33) = m.cls (R[22].actions[0].args[0].inst σ26) := (AgreementEvents.parts m eq113).2
  have eq115 : m.cls (R[21].actions[1].args[0].inst σ33) = m.cls (pair (v σ22 "K_NRp") (pair (fr σ22 "Nonce2") (pair (v σ22 "UP_PRUKID") (pair (v σ22 "RAND") (pair (v σ22 "AUTN") (pair (v σ22 "P_TID") (v σ22 "GPI_MAC"))))))) := (eq114.trans eq109.symm)
  have eq116 : m.cls (pair (fr σ33 "Nonce2") (pair (v σ33 "UP_PRUKID") (pair (fr σ33 "RAND") (pair (pair (call "xor" (call "union" (v σ33 "SqnHN") (lit "1")) (call "f5" (fr σ33 "k") (fr σ33 "RAND"))) (call "f1" (fr σ33 "k") (pair (call "union" (v σ33 "SqnHN") (lit "1")) (fr σ33 "RAND")))) (pair (call "senc" (v σ33 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ33 "k") (fr σ33 "RAND")) (call "f4" (fr σ33 "k") (fr σ33 "RAND"))) (pair (fr σ33 "RAND") (pair (fr σ33 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ33 "k") (fr σ33 "RAND")) (call "f4" (fr σ33 "k") (fr σ33 "RAND"))) (pair (fr σ33 "RAND") (pair (fr σ33 "supi") (lit "GPI_integrity")))) (pair (fr σ33 "RAND") (pair (pair (call "xor" (call "union" (v σ33 "SqnHN") (lit "1")) (call "f5" (fr σ33 "k") (fr σ33 "RAND"))) (call "f1" (fr σ33 "k") (pair (call "union" (v σ33 "SqnHN") (lit "1")) (fr σ33 "RAND")))) (call "senc" (v σ33 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ33 "k") (fr σ33 "RAND")) (call "f4" (fr σ33 "k") (fr σ33 "RAND"))) (pair (fr σ33 "RAND") (pair (fr σ33 "supi") (lit "GPI_confidentiality"))))))))))))) = m.cls (pair (fr σ22 "Nonce2") (pair (v σ22 "UP_PRUKID") (pair (v σ22 "RAND") (pair (v σ22 "AUTN") (pair (v σ22 "P_TID") (v σ22 "GPI_MAC")))))) := (AgreementEvents.parts m eq115).2
  have eq117 : m.cls (pair (fr σ26 "Nonce2") (pair (v σ26 "UP_PRUKID") (pair (v σ26 "RAND") (pair (v σ26 "AUTN") (pair (v σ26 "P_TID") (v σ26 "GPI_MAC")))))) = m.cls (pair (fr σ33 "Nonce2") (pair (v σ33 "UP_PRUKID") (pair (fr σ33 "RAND") (pair (pair (call "xor" (call "union" (v σ33 "SqnHN") (lit "1")) (call "f5" (fr σ33 "k") (fr σ33 "RAND"))) (call "f1" (fr σ33 "k") (pair (call "union" (v σ33 "SqnHN") (lit "1")) (fr σ33 "RAND")))) (pair (call "senc" (v σ33 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ33 "k") (fr σ33 "RAND")) (call "f4" (fr σ33 "k") (fr σ33 "RAND"))) (pair (fr σ33 "RAND") (pair (fr σ33 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ33 "k") (fr σ33 "RAND")) (call "f4" (fr σ33 "k") (fr σ33 "RAND"))) (pair (fr σ33 "RAND") (pair (fr σ33 "supi") (lit "GPI_integrity")))) (pair (fr σ33 "RAND") (pair (pair (call "xor" (call "union" (v σ33 "SqnHN") (lit "1")) (call "f5" (fr σ33 "k") (fr σ33 "RAND"))) (call "f1" (fr σ33 "k") (pair (call "union" (v σ33 "SqnHN") (lit "1")) (fr σ33 "RAND")))) (call "senc" (v σ33 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ33 "k") (fr σ33 "RAND")) (call "f4" (fr σ33 "k") (fr σ33 "RAND"))) (pair (fr σ33 "RAND") (pair (fr σ33 "supi") (lit "GPI_confidentiality"))))))))))))) := (eq110.symm.trans eq116.symm)
  have eq118 : m.cls (pair (v σ26 "UP_PRUKID") (pair (v σ26 "RAND") (pair (v σ26 "AUTN") (pair (v σ26 "P_TID") (v σ26 "GPI_MAC"))))) = m.cls (pair (v σ33 "UP_PRUKID") (pair (fr σ33 "RAND") (pair (pair (call "xor" (call "union" (v σ33 "SqnHN") (lit "1")) (call "f5" (fr σ33 "k") (fr σ33 "RAND"))) (call "f1" (fr σ33 "k") (pair (call "union" (v σ33 "SqnHN") (lit "1")) (fr σ33 "RAND")))) (pair (call "senc" (v σ33 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ33 "k") (fr σ33 "RAND")) (call "f4" (fr σ33 "k") (fr σ33 "RAND"))) (pair (fr σ33 "RAND") (pair (fr σ33 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ33 "k") (fr σ33 "RAND")) (call "f4" (fr σ33 "k") (fr σ33 "RAND"))) (pair (fr σ33 "RAND") (pair (fr σ33 "supi") (lit "GPI_integrity")))) (pair (fr σ33 "RAND") (pair (pair (call "xor" (call "union" (v σ33 "SqnHN") (lit "1")) (call "f5" (fr σ33 "k") (fr σ33 "RAND"))) (call "f1" (fr σ33 "k") (pair (call "union" (v σ33 "SqnHN") (lit "1")) (fr σ33 "RAND")))) (call "senc" (v σ33 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ33 "k") (fr σ33 "RAND")) (call "f4" (fr σ33 "k") (fr σ33 "RAND"))) (pair (fr σ33 "RAND") (pair (fr σ33 "supi") (lit "GPI_confidentiality")))))))))))) := (AgreementEvents.parts m eq117).2
  have eq119 : m.cls (v σ26 "UP_PRUKID") = m.cls (v σ33 "UP_PRUKID") := (AgreementEvents.parts m eq118).1
  have eq120 : m.cls (pair (v σ2 "RAND") (pair (pair (call "xor" (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (call "f5" (fr σ2 "k") (v σ2 "RAND"))) (call "f1" (fr σ2 "k") (pair (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (v σ2 "RAND")))) (pair (call "senc" (v σ2 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_integrity")))) (pair (v σ2 "RAND") (pair (pair (call "xor" (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (call "f5" (fr σ2 "k") (v σ2 "RAND"))) (call "f1" (fr σ2 "k") (pair (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (v σ2 "RAND")))) (call "senc" (v σ2 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_confidentiality"))))))))))) = m.cls (pair (v σ22 "RAND") (pair (v σ22 "AUTN") (pair (v σ22 "P_TID") (v σ22 "GPI_MAC")))) := (AgreementEvents.parts m eq104).2
  have eq121 : m.cls (pair (pair (call "xor" (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (call "f5" (fr σ2 "k") (v σ2 "RAND"))) (call "f1" (fr σ2 "k") (pair (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (v σ2 "RAND")))) (pair (call "senc" (v σ2 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_integrity")))) (pair (v σ2 "RAND") (pair (pair (call "xor" (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (call "f5" (fr σ2 "k") (v σ2 "RAND"))) (call "f1" (fr σ2 "k") (pair (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (v σ2 "RAND")))) (call "senc" (v σ2 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_confidentiality")))))))))) = m.cls (pair (v σ22 "AUTN") (pair (v σ22 "P_TID") (v σ22 "GPI_MAC"))) := (AgreementEvents.parts m eq120).2
  have eq122 : m.cls (pair (v σ22 "RAND") (pair (v σ22 "AUTN") (pair (v σ22 "P_TID") (v σ22 "GPI_MAC")))) = m.cls (pair (v σ26 "RAND") (pair (v σ26 "AUTN") (pair (v σ26 "P_TID") (v σ26 "GPI_MAC")))) := (AgreementEvents.parts m eq111).2
  have eq123 : m.cls (pair (v σ22 "AUTN") (pair (v σ22 "P_TID") (v σ22 "GPI_MAC"))) = m.cls (pair (v σ26 "AUTN") (pair (v σ26 "P_TID") (v σ26 "GPI_MAC"))) := (AgreementEvents.parts m eq122).2
  have eq124 : m.cls (pair (v σ26 "RAND") (pair (v σ26 "AUTN") (pair (v σ26 "P_TID") (v σ26 "GPI_MAC")))) = m.cls (pair (fr σ33 "RAND") (pair (pair (call "xor" (call "union" (v σ33 "SqnHN") (lit "1")) (call "f5" (fr σ33 "k") (fr σ33 "RAND"))) (call "f1" (fr σ33 "k") (pair (call "union" (v σ33 "SqnHN") (lit "1")) (fr σ33 "RAND")))) (pair (call "senc" (v σ33 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ33 "k") (fr σ33 "RAND")) (call "f4" (fr σ33 "k") (fr σ33 "RAND"))) (pair (fr σ33 "RAND") (pair (fr σ33 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ33 "k") (fr σ33 "RAND")) (call "f4" (fr σ33 "k") (fr σ33 "RAND"))) (pair (fr σ33 "RAND") (pair (fr σ33 "supi") (lit "GPI_integrity")))) (pair (fr σ33 "RAND") (pair (pair (call "xor" (call "union" (v σ33 "SqnHN") (lit "1")) (call "f5" (fr σ33 "k") (fr σ33 "RAND"))) (call "f1" (fr σ33 "k") (pair (call "union" (v σ33 "SqnHN") (lit "1")) (fr σ33 "RAND")))) (call "senc" (v σ33 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ33 "k") (fr σ33 "RAND")) (call "f4" (fr σ33 "k") (fr σ33 "RAND"))) (pair (fr σ33 "RAND") (pair (fr σ33 "supi") (lit "GPI_confidentiality"))))))))))) := (AgreementEvents.parts m eq118).2
  have eq125 : m.cls (pair (v σ26 "AUTN") (pair (v σ26 "P_TID") (v σ26 "GPI_MAC"))) = m.cls (pair (pair (call "xor" (call "union" (v σ33 "SqnHN") (lit "1")) (call "f5" (fr σ33 "k") (fr σ33 "RAND"))) (call "f1" (fr σ33 "k") (pair (call "union" (v σ33 "SqnHN") (lit "1")) (fr σ33 "RAND")))) (pair (call "senc" (v σ33 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ33 "k") (fr σ33 "RAND")) (call "f4" (fr σ33 "k") (fr σ33 "RAND"))) (pair (fr σ33 "RAND") (pair (fr σ33 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ33 "k") (fr σ33 "RAND")) (call "f4" (fr σ33 "k") (fr σ33 "RAND"))) (pair (fr σ33 "RAND") (pair (fr σ33 "supi") (lit "GPI_integrity")))) (pair (fr σ33 "RAND") (pair (pair (call "xor" (call "union" (v σ33 "SqnHN") (lit "1")) (call "f5" (fr σ33 "k") (fr σ33 "RAND"))) (call "f1" (fr σ33 "k") (pair (call "union" (v σ33 "SqnHN") (lit "1")) (fr σ33 "RAND")))) (call "senc" (v σ33 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ33 "k") (fr σ33 "RAND")) (call "f4" (fr σ33 "k") (fr σ33 "RAND"))) (pair (fr σ33 "RAND") (pair (fr σ33 "supi") (lit "GPI_confidentiality")))))))))) := (AgreementEvents.parts m eq124).2
  have eq126 : m.cls (pair (pair (call "xor" (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (call "f5" (fr σ2 "k") (v σ2 "RAND"))) (call "f1" (fr σ2 "k") (pair (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (v σ2 "RAND")))) (pair (call "senc" (v σ2 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_integrity")))) (pair (v σ2 "RAND") (pair (pair (call "xor" (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (call "f5" (fr σ2 "k") (v σ2 "RAND"))) (call "f1" (fr σ2 "k") (pair (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (v σ2 "RAND")))) (call "senc" (v σ2 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_confidentiality")))))))))) = m.cls (pair (pair (call "xor" (call "union" (v σ33 "SqnHN") (lit "1")) (call "f5" (fr σ33 "k") (fr σ33 "RAND"))) (call "f1" (fr σ33 "k") (pair (call "union" (v σ33 "SqnHN") (lit "1")) (fr σ33 "RAND")))) (pair (call "senc" (v σ33 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ33 "k") (fr σ33 "RAND")) (call "f4" (fr σ33 "k") (fr σ33 "RAND"))) (pair (fr σ33 "RAND") (pair (fr σ33 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ33 "k") (fr σ33 "RAND")) (call "f4" (fr σ33 "k") (fr σ33 "RAND"))) (pair (fr σ33 "RAND") (pair (fr σ33 "supi") (lit "GPI_integrity")))) (pair (fr σ33 "RAND") (pair (pair (call "xor" (call "union" (v σ33 "SqnHN") (lit "1")) (call "f5" (fr σ33 "k") (fr σ33 "RAND"))) (call "f1" (fr σ33 "k") (pair (call "union" (v σ33 "SqnHN") (lit "1")) (fr σ33 "RAND")))) (call "senc" (v σ33 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ33 "k") (fr σ33 "RAND")) (call "f4" (fr σ33 "k") (fr σ33 "RAND"))) (pair (fr σ33 "RAND") (pair (fr σ33 "supi") (lit "GPI_confidentiality")))))))))) := (eq121.trans (eq123.trans eq125))
  have eq127 : m.cls (pair (call "senc" (v σ2 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_integrity")))) (pair (v σ2 "RAND") (pair (pair (call "xor" (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (call "f5" (fr σ2 "k") (v σ2 "RAND"))) (call "f1" (fr σ2 "k") (pair (call "union" (v σ2 "SqnUE") (v σ2 "dif")) (v σ2 "RAND")))) (call "senc" (v σ2 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_confidentiality"))))))))) = m.cls (pair (call "senc" (v σ33 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ33 "k") (fr σ33 "RAND")) (call "f4" (fr σ33 "k") (fr σ33 "RAND"))) (pair (fr σ33 "RAND") (pair (fr σ33 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ33 "k") (fr σ33 "RAND")) (call "f4" (fr σ33 "k") (fr σ33 "RAND"))) (pair (fr σ33 "RAND") (pair (fr σ33 "supi") (lit "GPI_integrity")))) (pair (fr σ33 "RAND") (pair (pair (call "xor" (call "union" (v σ33 "SqnHN") (lit "1")) (call "f5" (fr σ33 "k") (fr σ33 "RAND"))) (call "f1" (fr σ33 "k") (pair (call "union" (v σ33 "SqnHN") (lit "1")) (fr σ33 "RAND")))) (call "senc" (v σ33 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ33 "k") (fr σ33 "RAND")) (call "f4" (fr σ33 "k") (fr σ33 "RAND"))) (pair (fr σ33 "RAND") (pair (fr σ33 "supi") (lit "GPI_confidentiality"))))))))) := (AgreementEvents.parts m eq126).2
  have eq128 : m.cls (call "senc" (v σ2 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_confidentiality"))))) = m.cls (call "senc" (v σ33 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ33 "k") (fr σ33 "RAND")) (call "f4" (fr σ33 "k") (fr σ33 "RAND"))) (pair (fr σ33 "RAND") (pair (fr σ33 "supi") (lit "GPI_confidentiality"))))) := (AgreementEvents.parts m eq127).1
  have eq129 : m.cls (v σ2 "UP_PRUKID") = m.cls (v σ33 "UP_PRUKID") := TamarinDyLean.free_application_argument Path.sessionSig (f := "senc") (xs := [(v σ2 "UP_PRUKID"),(call "KDF" (pair (call "f3" (fr σ2 "k") (v σ2 "RAND")) (call "f4" (fr σ2 "k") (v σ2 "RAND"))) (pair (v σ2 "RAND") (pair (fr σ2 "supi") (lit "GPI_confidentiality"))))]) (ys := [(v σ33 "UP_PRUKID"),(call "KDF" (pair (call "f3" (fr σ33 "k") (fr σ33 "RAND")) (call "f4" (fr σ33 "k") (fr σ33 "RAND"))) (pair (fr σ33 "RAND") (pair (fr σ33 "supi") (lit "GPI_confidentiality"))))]) (by decide +kernel) (by decide : T.sig.hasSym "senc" 2 = true) (by decide : T.sig.hasSym "senc" 2 = true) eq128 0 rfl rfl (T.built_term (by intro h; contradiction) f2.sorted (.var ⟨"UP_PRUKID",.msg⟩) (by decide +kernel)) (T.built_term (by intro h; contradiction) f33.sorted (.var ⟨"UP_PRUKID",.msg⟩) (by decide +kernel))
  have eq130 : m.cls (v σ2 "UP_PRUKID") = m.cls (v σ1 "UP_PRUKID") := Option.some.inj (col args2 17)
  have eq131 : m.cls (v σ3 "UP_PRUKID") = m.cls (v σ1 "UP_PRUKID") := (eq97.symm.trans (eq107.trans (eq112.trans (eq119.trans (eq129.symm.trans eq130)))))
  have eq132 : m.cls (v σ5 "K_NRp") = m.cls (v σ3 "K_NRp") := Option.some.inj (col args5 14)
  have eq133 : m.cls (R[24].conclusions[0].args[18].inst σ2) = m.cls (v σ1 "K_NRp") := Option.some.inj (col args2 18)
  have eq134 : m.cls (v σ3 "K_NRp") = m.cls (v σ1 "K_NRp") := (eq132.symm.trans (eq49.symm.trans eq133))
  have eq135 : m.cls (fr σ5 "RSC") = m.cls (fr σ3 "RSC") := Option.some.inj (col args5 7)
  have eq136 : m.cls (fr σ8 "RSC") = m.cls (fr σ5 "RSC") := Option.some.inj (col args8 7)
  have projection137 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[3]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined8_14
  change some (m.cls (fr σ8 "RSC")) = some (m.cls (fr σ14 "RSC")) at projection137
  have eq137 : m.cls (fr σ8 "RSC") = m.cls (fr σ14 "RSC") := Option.some.inj projection137
  have eq138 : m.cls (pair (v σ11 "RSC") (pair (v σ11 "Nonce1") (fr σ11 "PLMNID"))) = m.cls (pair (fr σ14 "RSC") (pair (v σ14 "Nonce1") (fr σ14 "PLMNID"))) := (AgreementEvents.parts m eq28).2
  have eq139 : m.cls (v σ11 "RSC") = m.cls (fr σ14 "RSC") := (AgreementEvents.parts m eq138).1
  have projection140 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[7]?) joined11_15
  change some (m.cls (v σ11 "RSC")) = some (m.cls (v σ15 "RSC")) at projection140
  have eq140 : m.cls (v σ11 "RSC") = m.cls (v σ15 "RSC") := Option.some.inj projection140
  have eq141 : m.cls (pair (fr σ12 "RSC") (pair (v σ12 "Nonce1") (pair (fr σ12 "supi_relay") (fr σ12 "PLMNID")))) = m.cls (pair (v σ15 "RSC") (pair (v σ15 "Nonce1") (pair (v σ15 "supi_relay") (fr σ15 "PLMNID")))) := (AgreementEvents.parts m eq39).2
  have eq142 : m.cls (fr σ12 "RSC") = m.cls (v σ15 "RSC") := (AgreementEvents.parts m eq141).1
  have eq143 : m.cls (pair (fr σ2 "RSC") (pair (v σ2 "Nonce1") (fr σ2 "Nonce2"))) = m.cls (pair (fr σ12 "RSC") (pair (v σ12 "Nonce1") (fr σ12 "Nonce2"))) := (binaryFields m (name := "KDF") (by decide) eq56).2
  have eq144 : m.cls (fr σ2 "RSC") = m.cls (fr σ12 "RSC") := (AgreementEvents.parts m eq143).1
  have eq145 : m.cls (fr σ2 "RSC") = m.cls (fr σ1 "RSC") := Option.some.inj (col args2 7)
  have eq146 : m.cls (fr σ3 "RSC") = m.cls (fr σ1 "RSC") := (eq135.symm.trans (eq136.symm.trans (eq137.trans (eq139.symm.trans (eq140.trans (eq142.symm.trans (eq144.symm.trans eq145)))))))
  have eq147 : m.cls (fr σ5 "SeCap") = m.cls (fr σ3 "SeCap") := Option.some.inj (col args5 9)
  have projection148 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[1]?.bind fun (f : GFact FV PV E) => f.args[9]?) joined5_22
  change some (m.cls (fr σ5 "SeCap")) = some (m.cls (fr σ22 "SeCap")) at projection148
  have eq148 : m.cls (fr σ5 "SeCap") = m.cls (fr σ22 "SeCap") := Option.some.inj projection148
  have eq149 : m.cls (fr σ2 "SeCap") = m.cls (fr σ22 "SeCap") := (AgreementEvents.parts m eq103).1
  have eq150 : m.cls (fr σ2 "SeCap") = m.cls (fr σ1 "SeCap") := Option.some.inj (col args2 11)
  have eq151 : m.cls (fr σ3 "SeCap") = m.cls (fr σ1 "SeCap") := (eq147.symm.trans (eq148.trans (eq149.symm.trans eq150)))
  have eq152 : m.cls (fr σ5 "CP_Se_Po") = m.cls (fr σ3 "CP_Se_Po") := Option.some.inj (col args5 10)
  have projection153 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[1]?.bind fun (f : GFact FV PV E) => f.args[10]?) joined5_22
  change some (m.cls (fr σ5 "CP_Se_Po")) = some (m.cls (fr σ22 "CP_Se_Po")) at projection153
  have eq153 : m.cls (fr σ5 "CP_Se_Po") = m.cls (fr σ22 "CP_Se_Po") := Option.some.inj projection153
  have eq154 : m.cls (fr σ2 "CP_Se_Po") = m.cls (fr σ22 "CP_Se_Po") := (AgreementEvents.parts m eq99.symm).1
  have eq155 : m.cls (fr σ2 "CP_Se_Po") = m.cls (fr σ1 "CP_Se_Po") := Option.some.inj (col args2 12)
  have eq156 : m.cls (fr σ3 "CP_Se_Po") = m.cls (fr σ1 "CP_Se_Po") := (eq152.symm.trans (eq153.trans (eq154.symm.trans eq155)))
  exact ⟨i3,σ3,by omega,f3,eq17,eq62,eq89,eq77.symm,eq92,eq96,eq45,eq131,eq134,eq146,eq151,eq156⟩

end UP_5G_Prose_authentication_protocol.HandsetCompletionLink
