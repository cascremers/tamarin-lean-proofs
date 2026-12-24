import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.RelayCompletion
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.CommandAuthentication
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.IdentifierAuthentication

namespace UP_5G_Prose_authentication_protocol.RelayCompletionLink
open Tamarin.Semantics CorpusLarge.Prose CorpusLarge.Prose.Derivation
abbrev m := Variant.up
abbrev T := m.theory
abbrev R := T.rules
abbrev E := m.equations
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384

/-- Fields shared by the two source rule instances. -/
structure Fields (τ σ : GSubst FV PV) : Prop where
  actor : m.cls (fr τ "supi") = m.cls (fr σ "supi")
  peer : m.cls (fr τ "supi_relay") = m.cls (fr σ "supi_relay")
  UP_PRUKID : m.cls (v τ "UP_PRUKID") = m.cls (v σ "UP_PRUKID")
  K_NRp : m.cls (R[24].conclusions[0].args[18].inst τ) = m.cls (v σ "K_NRp")
  RSC : m.cls (fr τ "RSC") = m.cls (fr σ "RSC")
  K_sessID : m.cls (pair (fr τ "LSB_KsessID") (fr τ "MSB_KsessID")) = m.cls (v σ "KsessID")
  K_relay_sess : m.cls (R[24].conclusions[0].args[20].inst τ) = m.cls (v σ "K_relay_sess")
  K_relay_enc : m.cls (R[24].conclusions[0].args[21].inst τ) = m.cls (v σ "K_relay_enc")
  K_relay_int : m.cls (R[24].conclusions[0].args[22].inst τ) = m.cls (v σ "K_relay_int")
  SeCap : m.cls (fr τ "SeCap") = m.cls (fr σ "SeCap")
  CPsecurity_policy : m.cls (fr τ "CP_Se_Po") = m.cls (fr σ "CP_Se_Po")
  UPsecurity_policy : m.cls (fr τ "UP_Se_Po") = m.cls (fr σ "UP_Se_Po")

/-- Recover the peer firing and its matching event data. -/
theorem origin {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i1 σ1} (f1 : Execution.Fired T ex i1 R[25] σ1) (clean : NoChannelLeak m ex)
    (hidden : QuietHome m ex (m.cls (v σ1 "idHN"))) :
    ∃ j τ, j < i1 ∧ Execution.Fired T ex j R[24] τ ∧ Fields τ σ1 := by
  obtain ⟨i3,σ3,lt3,f3,args3⟩ := RelayCompletion.handset valid f1 clean hidden
  have eq1 : m.cls (R[24].conclusions[0].args[22].inst σ3) = m.cls (v σ1 "K_relay_int") := Option.some.inj (col args3 0)
  obtain ⟨ep,he,σ2,i2,lt2,f2,fact2⟩ := f1.origin valid R[25].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[23],R[23].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  have eq2 : m.cls (R[23].conclusions[0].args[19].inst σ2) = m.cls (v σ1 "K_relay_int") := Option.some.inj (col args2 19)
  have eq3 : m.cls (R[24].conclusions[0].args[22].inst σ3) = m.cls (R[23].conclusions[0].args[19].inst σ2) := (eq1.trans eq2.symm)
  have eq4 : m.cls (R[24].conclusions[0].args[20].inst σ3) = m.cls (call "KDF" (v σ2 "K_NRp") (pair (v σ2 "Nonce1") (fr σ2 "Nonce2"))) := (binaryFields m (name := "KDF") (by decide) eq3).1
  have eq5 : m.cls (R[24].conclusions[0].args[18].inst σ3) = m.cls (v σ2 "K_NRp") := (binaryFields m (name := "KDF") (by decide) eq4).1
  obtain ⟨ep,he,σ5,i5,lt5,f5,args5⟩ := Path.sessionTransmission valid clean f2 R[23].premises[2] (List.getElem_mem ..) rfl
    "relay_auth_request" (RelaySession.content R[23].premises[2] σ2) rfl
  change ep ∈ [(R[22],R[22].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,σ9,i9,lt9,f9,args9⟩ := Path.sessionTransmission valid clean f5 R[22].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateResponse" (RelaySession.content R[22].premises[1] σ5) rfl
  change ep ∈ [(R[21],R[21].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq6 : m.cls (R[21].conclusions[2].args[3].inst σ9) = m.cls (R[22].premises[1].args[3].inst σ5) := Option.some.inj (col args9 3)
  have eq7 : m.cls (R[21].actions[1].args[0].inst σ9) = m.cls (R[22].actions[0].args[0].inst σ5) := (AgreementEvents.parts m eq6).2
  have eq8 : m.cls (R[22].conclusions[1].args[3].inst σ5) = m.cls (R[23].premises[2].args[3].inst σ2) := Option.some.inj (col args5 3)
  have eq9 : m.cls (pair (v σ2 "K_NRp") (pair (fr σ2 "Nonce2") (pair (v σ2 "UP_PRUKID") (pair (v σ2 "RAND") (pair (v σ2 "AUTN") (pair (v σ2 "P_TID") (v σ2 "GPI_MAC"))))))) = m.cls (R[22].actions[0].args[0].inst σ5) := (AgreementEvents.parts m eq8.symm).2
  have eq10 : m.cls (R[21].actions[1].args[0].inst σ9) = m.cls (pair (v σ2 "K_NRp") (pair (fr σ2 "Nonce2") (pair (v σ2 "UP_PRUKID") (pair (v σ2 "RAND") (pair (v σ2 "AUTN") (pair (v σ2 "P_TID") (v σ2 "GPI_MAC"))))))) := (eq7.trans eq9.symm)
  have eq11 : m.cls (R[21].actions[7].args[2].inst σ9) = m.cls (v σ2 "K_NRp") := (AgreementEvents.parts m eq10).1
  have eq12 : m.cls (R[24].conclusions[0].args[18].inst σ3) = m.cls (R[21].actions[7].args[2].inst σ9) := (eq5.trans eq11.symm)
  have eq13 : m.cls (R[24].conclusions[0].args[16].inst σ3) = m.cls (R[21].actions[3].args[2].inst σ9) := (binaryFields m (name := "KDF") (by decide) eq12).1
  have eq14 : m.cls (pair (v σ3 "RAND") (pair (fr σ3 "supi") (fr σ3 "idHN"))) = m.cls (pair (fr σ9 "RAND") (pair (fr σ9 "supi") (fr σ9 "idHN"))) := (binaryFields m (name := "KDF") (by decide) eq13).2
  have eq15 : m.cls (pair (fr σ3 "supi") (fr σ3 "idHN")) = m.cls (pair (fr σ9 "supi") (fr σ9 "idHN")) := (AgreementEvents.parts m eq14).2
  have eq16 : m.cls (fr σ3 "supi") = m.cls (fr σ9 "supi") := (AgreementEvents.parts m eq15).1
  obtain ⟨ep,he,σ14,i14,lt14,f14,args14⟩ := Path.sessionTransmission valid clean f9 R[21].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateRequest" (RelaySession.content R[21].premises[1] σ9) rfl
  change ep ∈ [(R[20],R[20].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq17 : m.cls (R[20].conclusions[1].args[3].inst σ14) = m.cls (R[21].premises[1].args[3].inst σ9) := Option.some.inj (col args14 3)
  have eq18 : m.cls (pair (pair (call "aenc" (pair (fr σ9 "supi") (fr σ9 "R")) (.app "pk" [(fr σ9 "sk_HN")])) (fr σ9 "idHN")) (pair (fr σ9 "RSC") (pair (v σ9 "Nonce1") (pair (fr σ9 "supi_relay") (fr σ9 "PLMNID"))))) = m.cls (pair (pair (call "aenc" (pair (fr σ14 "supi") (fr σ14 "R")) (v σ14 "pk_HN")) (v σ14 "idHN")) (pair (v σ14 "RSC") (pair (v σ14 "Nonce1") (pair (v σ14 "supi_relay") (fr σ14 "PLMNID"))))) := (AgreementEvents.parts m eq17.symm).2
  have eq19 : m.cls (pair (call "aenc" (pair (fr σ9 "supi") (fr σ9 "R")) (.app "pk" [(fr σ9 "sk_HN")])) (fr σ9 "idHN")) = m.cls (pair (call "aenc" (pair (fr σ14 "supi") (fr σ14 "R")) (v σ14 "pk_HN")) (v σ14 "idHN")) := (AgreementEvents.parts m eq18).1
  have eq20 : m.cls (call "aenc" (pair (fr σ9 "supi") (fr σ9 "R")) (.app "pk" [(fr σ9 "sk_HN")])) = m.cls (call "aenc" (pair (fr σ14 "supi") (fr σ14 "R")) (v σ14 "pk_HN")) := (AgreementEvents.parts m eq19).1
  have eq21 : m.cls (pair (fr σ9 "supi") (fr σ9 "R")) = m.cls (pair (fr σ14 "supi") (fr σ14 "R")) := TamarinDyLean.free_application_argument Path.sessionSig (f := "aenc") (xs := [(pair (fr σ9 "supi") (fr σ9 "R")),(.app "pk" [(fr σ9 "sk_HN")])]) (ys := [(pair (fr σ14 "supi") (fr σ14 "R")),(v σ14 "pk_HN")]) (by decide +kernel) (by decide : T.sig.hasSym "aenc" 2 = true) (by decide : T.sig.hasSym "aenc" 2 = true) eq20 0 rfl rfl (T.built_term (by intro h; contradiction) f9.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel)) (T.built_term (by intro h; contradiction) f14.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel))
  have eq22 : m.cls (fr σ9 "supi") = m.cls (fr σ14 "supi") := (AgreementEvents.parts m eq21).1
  obtain ⟨ep,he,σ8,i8,lt8,f8,fact8⟩ := f5.origin valid R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args8 := congrArg (fun f : GFact FV PV E => f.args) fact8
  have eq23 : m.cls (fr σ8 "cid") = m.cls (fr σ5 "cid") := Option.some.inj (col args8 9)
  have eq24 : m.cls (fr σ9 "cid") = m.cls (fr σ5 "cid") := Option.some.inj (col args9 0)
  have eq25 : m.cls (fr σ14 "cid") = m.cls (fr σ9 "cid") := Option.some.inj (col args14 0)
  have eq26 : m.cls (fr σ8 "cid") = m.cls (fr σ14 "cid") := (eq23.trans (eq24.symm.trans eq25.symm))
  have joined8_14 := f8.sameAllocation f14 valid (by decide +kernel) eq26 (List.getElem_mem (n := 1) (by change 1 < 4; decide)) (List.getElem_mem (n := 1) (by change 1 < 4; decide))
  have projection27 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[3]?) joined8_14
  change some (m.cls (fr σ8 "supi")) = some (m.cls (fr σ14 "supi")) at projection27
  have eq27 : m.cls (fr σ8 "supi") = m.cls (fr σ14 "supi") := Option.some.inj projection27
  obtain ⟨ep,he,σ13,i13,lt13,f13,args13⟩ := Path.sessionTransmission valid clean f8 R[20].premises[3] (List.getElem_mem ..) rfl
    "relaykeyrequest" (RelaySession.content R[20].premises[3] σ8) rfl
  change ep ∈ [(R[19],R[19].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq28 : m.cls (R[19].conclusions[1].args[3].inst σ13) = m.cls (R[20].premises[3].args[3].inst σ8) := Option.some.inj (col args13 3)
  have eq29 : m.cls (pair (v σ8 "transactionid") (pair (pair (call "aenc" (pair (fr σ8 "supi") (fr σ8 "R")) (v σ8 "pk_HN")) (v σ8 "idHN")) (pair (v σ8 "RSC") (pair (v σ8 "Nonce1") (fr σ8 "PLMNID"))))) = m.cls (pair (fr σ13 "transactionid") (pair (pair (call "aenc" (pair (fr σ13 "supi") (fr σ13 "R")) (v σ13 "pk_HN")) (fr σ13 "idHN")) (pair (fr σ13 "RSC") (pair (v σ13 "Nonce1") (fr σ13 "PLMNID"))))) := (AgreementEvents.parts m eq28.symm).2
  have eq30 : m.cls (pair (pair (call "aenc" (pair (fr σ8 "supi") (fr σ8 "R")) (v σ8 "pk_HN")) (v σ8 "idHN")) (pair (v σ8 "RSC") (pair (v σ8 "Nonce1") (fr σ8 "PLMNID")))) = m.cls (pair (pair (call "aenc" (pair (fr σ13 "supi") (fr σ13 "R")) (v σ13 "pk_HN")) (fr σ13 "idHN")) (pair (fr σ13 "RSC") (pair (v σ13 "Nonce1") (fr σ13 "PLMNID")))) := (AgreementEvents.parts m eq29).2
  have eq31 : m.cls (pair (call "aenc" (pair (fr σ8 "supi") (fr σ8 "R")) (v σ8 "pk_HN")) (v σ8 "idHN")) = m.cls (pair (call "aenc" (pair (fr σ13 "supi") (fr σ13 "R")) (v σ13 "pk_HN")) (fr σ13 "idHN")) := (AgreementEvents.parts m eq30).1
  have eq32 : m.cls (call "aenc" (pair (fr σ8 "supi") (fr σ8 "R")) (v σ8 "pk_HN")) = m.cls (call "aenc" (pair (fr σ13 "supi") (fr σ13 "R")) (v σ13 "pk_HN")) := (AgreementEvents.parts m eq31).1
  have eq33 : m.cls (pair (fr σ8 "supi") (fr σ8 "R")) = m.cls (pair (fr σ13 "supi") (fr σ13 "R")) := TamarinDyLean.free_application_argument Path.sessionSig (f := "aenc") (xs := [(pair (fr σ8 "supi") (fr σ8 "R")),(v σ8 "pk_HN")]) (ys := [(pair (fr σ13 "supi") (fr σ13 "R")),(v σ13 "pk_HN")]) (by decide +kernel) (by decide : T.sig.hasSym "aenc" 2 = true) (by decide : T.sig.hasSym "aenc" 2 = true) eq32 0 rfl rfl (T.built_term (by intro h; contradiction) f8.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel)) (T.built_term (by intro h; contradiction) f13.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel))
  have eq34 : m.cls (fr σ8 "supi") = m.cls (fr σ13 "supi") := (AgreementEvents.parts m eq33).1
  obtain ⟨ep,he,σ4,i4,lt4,f4,fact4⟩ := f2.origin valid R[23].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[19],R[19].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args4 := congrArg (fun f : GFact FV PV E => f.args) fact4
  have eq35 : m.cls (fr σ4 "transactionid") = m.cls (fr σ2 "transactionid") := Option.some.inj (col args4 0)
  have eq36 : m.cls (v σ5 "transactionid") = m.cls (fr σ2 "transactionid") := Option.some.inj (col args5 0)
  have eq37 : m.cls (v σ8 "transactionid") = m.cls (v σ5 "transactionid") := Option.some.inj (col args8 0)
  have eq38 : m.cls (fr σ13 "transactionid") = m.cls (v σ8 "transactionid") := Option.some.inj (col args13 0)
  have eq39 : m.cls (fr σ4 "transactionid") = m.cls (fr σ13 "transactionid") := (eq35.trans (eq36.symm.trans (eq37.symm.trans eq38.symm)))
  have joined4_13 := f4.sameAllocation f13 valid (by decide +kernel) eq39 (List.getElem_mem (n := 0) (by change 0 < 5; decide)) (List.getElem_mem (n := 0) (by change 0 < 5; decide))
  have projection40 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[2]?) joined4_13
  change some (m.cls (fr σ4 "supi")) = some (m.cls (fr σ13 "supi")) at projection40
  have eq40 : m.cls (fr σ4 "supi") = m.cls (fr σ13 "supi") := Option.some.inj projection40
  have eq41 : m.cls (fr σ4 "supi") = m.cls (fr σ2 "supi") := Option.some.inj (col args4 2)
  have eq42 : m.cls (fr σ2 "supi") = m.cls (fr σ1 "supi") := Option.some.inj (col args2 2)
  have eq43 : m.cls (fr σ3 "supi") = m.cls (fr σ1 "supi") := (eq16.trans (eq22.trans (eq27.symm.trans (eq34.trans (eq40.symm.trans (eq41.trans eq42))))))
  obtain ⟨ep,he,σ6,i6,lt6,f6,fact6⟩ := f3.origin valid R[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[18],R[18].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args6 := congrArg (fun f : GFact FV PV E => f.args) fact6
  have eq44 : m.cls (fr σ6 "supi_relay") = m.cls (fr σ3 "supi_relay") := Option.some.inj (col args6 0)
  obtain ⟨ep,he,σ11,i11,lt11,f11,fact11⟩ := f6.origin valid R[18].premises[3] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args11 := congrArg (fun f : GFact FV PV E => f.args) fact11
  have eq45 : m.cls (fr σ11 "supi_relay") = m.cls (fr σ6 "supi_relay") := Option.some.inj (col args11 1)
  obtain ⟨ep,he,σ7,i7,lt7,f7,fact7⟩ := f4.origin valid R[19].premises[4] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args7 := congrArg (fun f : GFact FV PV E => f.args) fact7
  have eq46 : m.cls (fr σ7 "User_info_relay") = m.cls (fr σ4 "User_info_relay") := Option.some.inj (col args7 0)
  have eq47 : m.cls (fr σ4 "User_info_relay") = m.cls (fr σ2 "User_info_relay") := Option.some.inj (col args4 3)
  have eq48 : m.cls (fr σ3 "idHN") = m.cls (fr σ9 "idHN") := (AgreementEvents.parts m eq15).2
  have eq49 : m.cls (fr σ9 "idHN") = m.cls (v σ5 "idHN") := Option.some.inj (col args9 1)
  have eq50 : m.cls (v σ8 "idHN") = m.cls (v σ5 "idHN") := Option.some.inj (col args8 6)
  have eq51 : m.cls (v σ8 "idHN") = m.cls (fr σ13 "idHN") := (AgreementEvents.parts m eq31).2
  have projection52 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[5]?) joined4_13
  change some (m.cls (fr σ4 "idHN")) = some (m.cls (fr σ13 "idHN")) at projection52
  have eq52 : m.cls (fr σ4 "idHN") = m.cls (fr σ13 "idHN") := Option.some.inj projection52
  have eq53 : m.cls (fr σ4 "idHN") = m.cls (v σ2 "idHN") := Option.some.inj (col args4 5)
  have eq54 : m.cls (v σ2 "idHN") = m.cls (v σ1 "idHN") := Option.some.inj (col args2 5)
  have eq55 : m.cls (fr σ3 "idHN") = m.cls (v σ1 "idHN") := (eq48.trans (eq49.trans (eq50.symm.trans (eq51.trans (eq52.symm.trans (eq53.trans eq54))))))
  have hidden21 : QuietHome m ex (m.cls (fr σ3 "idHN")) := by rw [eq55]; exact hidden
  obtain ⟨i21,σ21,lt21,f21,args21⟩ := CommandAuthentication.sender valid f3 clean hidden21
  have eq56 : m.cls (pair (fr σ2 "LSB_KsessID") (fr σ2 "MSB_KsessID")) = m.cls (v σ1 "KsessID") := Option.some.inj (col args2 20)
  have eq57 : m.cls (pair (fr σ3 "UP_Se_Po") (pair (fr σ3 "LSB_KsessID") (fr σ3 "MSB_KsessID"))) = m.cls (pair (fr σ1 "UP_Se_Po") (v σ1 "KsessID")) := Option.some.inj (col args3 1)
  have eq58 : m.cls (v σ1 "KsessID") = m.cls (pair (fr σ3 "LSB_KsessID") (fr σ3 "MSB_KsessID")) := (AgreementEvents.parts m eq57.symm).2
  have eq59 : m.cls (pair (fr σ2 "LSB_KsessID") (fr σ2 "MSB_KsessID")) = m.cls (pair (fr σ3 "LSB_KsessID") (fr σ3 "MSB_KsessID")) := (eq56.trans eq58)
  have eq60 : m.cls (fr σ2 "LSB_KsessID") = m.cls (fr σ3 "LSB_KsessID") := (AgreementEvents.parts m eq59).1
  have eq61 : m.cls (pair (fr σ21 "CP_Se_Po") (pair (fr σ21 "User_info_relay") (pair (fr σ21 "PLMNID") (pair (fr σ21 "Nonce2") (pair (fr σ21 "SeCap") (pair (fr σ21 "LSB_KsessID") (pair (v σ21 "RAND") (pair (v σ21 "AUTN") (pair (v σ21 "P_TID") (v σ21 "GPI_MAC")))))))))) = m.cls (pair (fr σ3 "CP_Se_Po") (pair (fr σ3 "User_info_relay") (pair (fr σ3 "PLMNID") (pair (fr σ3 "Nonce2") (pair (fr σ3 "SeCap") (pair (fr σ3 "LSB_KsessID") (pair (v σ3 "RAND") (pair (pair (call "xor" (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (call "f5" (fr σ3 "k") (v σ3 "RAND"))) (call "f1" (fr σ3 "k") (pair (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (v σ3 "RAND")))) (pair (call "senc" (v σ3 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_integrity")))) (pair (v σ3 "RAND") (pair (pair (call "xor" (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (call "f5" (fr σ3 "k") (v σ3 "RAND"))) (call "f1" (fr σ3 "k") (pair (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (v σ3 "RAND")))) (call "senc" (v σ3 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_confidentiality"))))))))))))))))) := Option.some.inj (col args21 1)
  have eq62 : m.cls (pair (fr σ3 "User_info_relay") (pair (fr σ3 "PLMNID") (pair (fr σ3 "Nonce2") (pair (fr σ3 "SeCap") (pair (fr σ3 "LSB_KsessID") (pair (v σ3 "RAND") (pair (pair (call "xor" (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (call "f5" (fr σ3 "k") (v σ3 "RAND"))) (call "f1" (fr σ3 "k") (pair (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (v σ3 "RAND")))) (pair (call "senc" (v σ3 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_integrity")))) (pair (v σ3 "RAND") (pair (pair (call "xor" (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (call "f5" (fr σ3 "k") (v σ3 "RAND"))) (call "f1" (fr σ3 "k") (pair (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (v σ3 "RAND")))) (call "senc" (v σ3 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_confidentiality")))))))))))))))) = m.cls (pair (fr σ21 "User_info_relay") (pair (fr σ21 "PLMNID") (pair (fr σ21 "Nonce2") (pair (fr σ21 "SeCap") (pair (fr σ21 "LSB_KsessID") (pair (v σ21 "RAND") (pair (v σ21 "AUTN") (pair (v σ21 "P_TID") (v σ21 "GPI_MAC"))))))))) := (AgreementEvents.parts m eq61.symm).2
  have eq63 : m.cls (pair (fr σ3 "PLMNID") (pair (fr σ3 "Nonce2") (pair (fr σ3 "SeCap") (pair (fr σ3 "LSB_KsessID") (pair (v σ3 "RAND") (pair (pair (call "xor" (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (call "f5" (fr σ3 "k") (v σ3 "RAND"))) (call "f1" (fr σ3 "k") (pair (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (v σ3 "RAND")))) (pair (call "senc" (v σ3 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_integrity")))) (pair (v σ3 "RAND") (pair (pair (call "xor" (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (call "f5" (fr σ3 "k") (v σ3 "RAND"))) (call "f1" (fr σ3 "k") (pair (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (v σ3 "RAND")))) (call "senc" (v σ3 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_confidentiality"))))))))))))))) = m.cls (pair (fr σ21 "PLMNID") (pair (fr σ21 "Nonce2") (pair (fr σ21 "SeCap") (pair (fr σ21 "LSB_KsessID") (pair (v σ21 "RAND") (pair (v σ21 "AUTN") (pair (v σ21 "P_TID") (v σ21 "GPI_MAC")))))))) := (AgreementEvents.parts m eq62).2
  have eq64 : m.cls (pair (fr σ3 "Nonce2") (pair (fr σ3 "SeCap") (pair (fr σ3 "LSB_KsessID") (pair (v σ3 "RAND") (pair (pair (call "xor" (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (call "f5" (fr σ3 "k") (v σ3 "RAND"))) (call "f1" (fr σ3 "k") (pair (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (v σ3 "RAND")))) (pair (call "senc" (v σ3 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_integrity")))) (pair (v σ3 "RAND") (pair (pair (call "xor" (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (call "f5" (fr σ3 "k") (v σ3 "RAND"))) (call "f1" (fr σ3 "k") (pair (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (v σ3 "RAND")))) (call "senc" (v σ3 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_confidentiality")))))))))))))) = m.cls (pair (fr σ21 "Nonce2") (pair (fr σ21 "SeCap") (pair (fr σ21 "LSB_KsessID") (pair (v σ21 "RAND") (pair (v σ21 "AUTN") (pair (v σ21 "P_TID") (v σ21 "GPI_MAC"))))))) := (AgreementEvents.parts m eq63).2
  have eq65 : m.cls (pair (fr σ3 "SeCap") (pair (fr σ3 "LSB_KsessID") (pair (v σ3 "RAND") (pair (pair (call "xor" (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (call "f5" (fr σ3 "k") (v σ3 "RAND"))) (call "f1" (fr σ3 "k") (pair (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (v σ3 "RAND")))) (pair (call "senc" (v σ3 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_integrity")))) (pair (v σ3 "RAND") (pair (pair (call "xor" (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (call "f5" (fr σ3 "k") (v σ3 "RAND"))) (call "f1" (fr σ3 "k") (pair (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (v σ3 "RAND")))) (call "senc" (v σ3 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_confidentiality"))))))))))))) = m.cls (pair (fr σ21 "SeCap") (pair (fr σ21 "LSB_KsessID") (pair (v σ21 "RAND") (pair (v σ21 "AUTN") (pair (v σ21 "P_TID") (v σ21 "GPI_MAC")))))) := (AgreementEvents.parts m eq64).2
  have eq66 : m.cls (pair (fr σ3 "LSB_KsessID") (pair (v σ3 "RAND") (pair (pair (call "xor" (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (call "f5" (fr σ3 "k") (v σ3 "RAND"))) (call "f1" (fr σ3 "k") (pair (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (v σ3 "RAND")))) (pair (call "senc" (v σ3 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_integrity")))) (pair (v σ3 "RAND") (pair (pair (call "xor" (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (call "f5" (fr σ3 "k") (v σ3 "RAND"))) (call "f1" (fr σ3 "k") (pair (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (v σ3 "RAND")))) (call "senc" (v σ3 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_confidentiality")))))))))))) = m.cls (pair (fr σ21 "LSB_KsessID") (pair (v σ21 "RAND") (pair (v σ21 "AUTN") (pair (v σ21 "P_TID") (v σ21 "GPI_MAC"))))) := (AgreementEvents.parts m eq65).2
  have eq67 : m.cls (fr σ3 "LSB_KsessID") = m.cls (fr σ21 "LSB_KsessID") := (AgreementEvents.parts m eq66).1
  have eq68 : m.cls (fr σ2 "LSB_KsessID") = m.cls (fr σ21 "LSB_KsessID") := (eq60.trans eq67)
  have joined2_21 := f2.sameAllocation f21 valid (by decide +kernel) eq68 (List.getElem_mem (n := 0) (by change 0 < 3; decide)) (List.getElem_mem (n := 0) (by change 0 < 3; decide))
  have projection69 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[1]?.bind fun (f : GFact FV PV E) => f.args[3]?) joined2_21
  change some (m.cls (fr σ2 "User_info_relay")) = some (m.cls (fr σ21 "User_info_relay")) at projection69
  have eq69 : m.cls (fr σ2 "User_info_relay") = m.cls (fr σ21 "User_info_relay") := Option.some.inj projection69
  have eq70 : m.cls (fr σ3 "User_info_relay") = m.cls (fr σ21 "User_info_relay") := (AgreementEvents.parts m eq62).1
  have eq71 : m.cls (fr σ6 "User_info_relay") = m.cls (fr σ3 "User_info_relay") := Option.some.inj (col args6 3)
  have eq72 : m.cls (fr σ11 "User_info_relay") = m.cls (fr σ6 "User_info_relay") := Option.some.inj (col args11 0)
  have eq73 : m.cls (fr σ7 "User_info_relay") = m.cls (fr σ11 "User_info_relay") := (eq46.trans (eq47.trans (eq69.trans (eq70.symm.trans (eq71.symm.trans eq72.symm)))))
  have joined7_11 := f7.sameAllocation f11 valid (by decide +kernel) eq73 (List.getElem_mem (n := 0) (by change 0 < 3; decide)) (List.getElem_mem (n := 0) (by change 0 < 3; decide))
  have projection74 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[2]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined7_11
  change some (m.cls (fr σ7 "supi_relay")) = some (m.cls (fr σ11 "supi_relay")) at projection74
  have eq74 : m.cls (fr σ7 "supi_relay") = m.cls (fr σ11 "supi_relay") := Option.some.inj projection74
  have eq75 : m.cls (fr σ7 "supi_relay") = m.cls (fr σ4 "supi_relay") := Option.some.inj (col args7 1)
  have eq76 : m.cls (fr σ4 "supi_relay") = m.cls (fr σ2 "supi_relay") := Option.some.inj (col args4 6)
  have eq77 : m.cls (fr σ2 "supi_relay") = m.cls (fr σ1 "supi_relay") := Option.some.inj (col args2 6)
  have eq78 : m.cls (fr σ3 "supi_relay") = m.cls (fr σ1 "supi_relay") := (eq44.symm.trans (eq45.symm.trans (eq74.symm.trans (eq75.trans (eq76.trans eq77)))))
  have eq79 : m.cls (pair (v σ3 "RAND") (pair (pair (call "xor" (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (call "f5" (fr σ3 "k") (v σ3 "RAND"))) (call "f1" (fr σ3 "k") (pair (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (v σ3 "RAND")))) (pair (call "senc" (v σ3 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_integrity")))) (pair (v σ3 "RAND") (pair (pair (call "xor" (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (call "f5" (fr σ3 "k") (v σ3 "RAND"))) (call "f1" (fr σ3 "k") (pair (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (v σ3 "RAND")))) (call "senc" (v σ3 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_confidentiality"))))))))))) = m.cls (pair (v σ21 "RAND") (pair (v σ21 "AUTN") (pair (v σ21 "P_TID") (v σ21 "GPI_MAC")))) := (AgreementEvents.parts m eq66).2
  have eq80 : m.cls (pair (pair (call "xor" (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (call "f5" (fr σ3 "k") (v σ3 "RAND"))) (call "f1" (fr σ3 "k") (pair (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (v σ3 "RAND")))) (pair (call "senc" (v σ3 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_integrity")))) (pair (v σ3 "RAND") (pair (pair (call "xor" (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (call "f5" (fr σ3 "k") (v σ3 "RAND"))) (call "f1" (fr σ3 "k") (pair (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (v σ3 "RAND")))) (call "senc" (v σ3 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_confidentiality")))))))))) = m.cls (pair (v σ21 "AUTN") (pair (v σ21 "P_TID") (v σ21 "GPI_MAC"))) := (AgreementEvents.parts m eq79).2
  obtain ⟨ep,he,σ24,i24,lt24,f24,args24⟩ := Path.sessionTransmission valid clean f21 R[23].premises[2] (List.getElem_mem ..) rfl
    "relay_auth_request" (RelaySession.content R[23].premises[2] σ21) rfl
  change ep ∈ [(R[22],R[22].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq81 : m.cls (R[22].conclusions[1].args[3].inst σ24) = m.cls (R[23].premises[2].args[3].inst σ21) := Option.some.inj (col args24 3)
  have eq82 : m.cls (pair (v σ21 "K_NRp") (pair (fr σ21 "Nonce2") (pair (v σ21 "UP_PRUKID") (pair (v σ21 "RAND") (pair (v σ21 "AUTN") (pair (v σ21 "P_TID") (v σ21 "GPI_MAC"))))))) = m.cls (R[22].actions[0].args[0].inst σ24) := (AgreementEvents.parts m eq81.symm).2
  have eq83 : m.cls (pair (fr σ21 "Nonce2") (pair (v σ21 "UP_PRUKID") (pair (v σ21 "RAND") (pair (v σ21 "AUTN") (pair (v σ21 "P_TID") (v σ21 "GPI_MAC")))))) = m.cls (pair (fr σ24 "Nonce2") (pair (v σ24 "UP_PRUKID") (pair (v σ24 "RAND") (pair (v σ24 "AUTN") (pair (v σ24 "P_TID") (v σ24 "GPI_MAC")))))) := (AgreementEvents.parts m eq82).2
  have eq84 : m.cls (pair (v σ21 "UP_PRUKID") (pair (v σ21 "RAND") (pair (v σ21 "AUTN") (pair (v σ21 "P_TID") (v σ21 "GPI_MAC"))))) = m.cls (pair (v σ24 "UP_PRUKID") (pair (v σ24 "RAND") (pair (v σ24 "AUTN") (pair (v σ24 "P_TID") (v σ24 "GPI_MAC"))))) := (AgreementEvents.parts m eq83).2
  have eq85 : m.cls (pair (v σ21 "RAND") (pair (v σ21 "AUTN") (pair (v σ21 "P_TID") (v σ21 "GPI_MAC")))) = m.cls (pair (v σ24 "RAND") (pair (v σ24 "AUTN") (pair (v σ24 "P_TID") (v σ24 "GPI_MAC")))) := (AgreementEvents.parts m eq84).2
  have eq86 : m.cls (pair (v σ21 "AUTN") (pair (v σ21 "P_TID") (v σ21 "GPI_MAC"))) = m.cls (pair (v σ24 "AUTN") (pair (v σ24 "P_TID") (v σ24 "GPI_MAC"))) := (AgreementEvents.parts m eq85).2
  obtain ⟨ep,he,σ30,i30,lt30,f30,args30⟩ := Path.sessionTransmission valid clean f24 R[22].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateResponse" (RelaySession.content R[22].premises[1] σ24) rfl
  change ep ∈ [(R[21],R[21].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq87 : m.cls (R[21].conclusions[2].args[3].inst σ30) = m.cls (R[22].premises[1].args[3].inst σ24) := Option.some.inj (col args30 3)
  have eq88 : m.cls (R[21].actions[1].args[0].inst σ30) = m.cls (R[22].actions[0].args[0].inst σ24) := (AgreementEvents.parts m eq87).2
  have eq89 : m.cls (R[21].actions[1].args[0].inst σ30) = m.cls (pair (v σ21 "K_NRp") (pair (fr σ21 "Nonce2") (pair (v σ21 "UP_PRUKID") (pair (v σ21 "RAND") (pair (v σ21 "AUTN") (pair (v σ21 "P_TID") (v σ21 "GPI_MAC"))))))) := (eq88.trans eq82.symm)
  have eq90 : m.cls (pair (fr σ30 "Nonce2") (pair (v σ30 "UP_PRUKID") (pair (fr σ30 "RAND") (pair (pair (call "xor" (call "union" (v σ30 "SqnHN") (lit "1")) (call "f5" (fr σ30 "k") (fr σ30 "RAND"))) (call "f1" (fr σ30 "k") (pair (call "union" (v σ30 "SqnHN") (lit "1")) (fr σ30 "RAND")))) (pair (call "senc" (v σ30 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ30 "k") (fr σ30 "RAND")) (call "f4" (fr σ30 "k") (fr σ30 "RAND"))) (pair (fr σ30 "RAND") (pair (fr σ30 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ30 "k") (fr σ30 "RAND")) (call "f4" (fr σ30 "k") (fr σ30 "RAND"))) (pair (fr σ30 "RAND") (pair (fr σ30 "supi") (lit "GPI_integrity")))) (pair (fr σ30 "RAND") (pair (pair (call "xor" (call "union" (v σ30 "SqnHN") (lit "1")) (call "f5" (fr σ30 "k") (fr σ30 "RAND"))) (call "f1" (fr σ30 "k") (pair (call "union" (v σ30 "SqnHN") (lit "1")) (fr σ30 "RAND")))) (call "senc" (v σ30 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ30 "k") (fr σ30 "RAND")) (call "f4" (fr σ30 "k") (fr σ30 "RAND"))) (pair (fr σ30 "RAND") (pair (fr σ30 "supi") (lit "GPI_confidentiality"))))))))))))) = m.cls (pair (fr σ21 "Nonce2") (pair (v σ21 "UP_PRUKID") (pair (v σ21 "RAND") (pair (v σ21 "AUTN") (pair (v σ21 "P_TID") (v σ21 "GPI_MAC")))))) := (AgreementEvents.parts m eq89).2
  have eq91 : m.cls (pair (fr σ24 "Nonce2") (pair (v σ24 "UP_PRUKID") (pair (v σ24 "RAND") (pair (v σ24 "AUTN") (pair (v σ24 "P_TID") (v σ24 "GPI_MAC")))))) = m.cls (pair (fr σ30 "Nonce2") (pair (v σ30 "UP_PRUKID") (pair (fr σ30 "RAND") (pair (pair (call "xor" (call "union" (v σ30 "SqnHN") (lit "1")) (call "f5" (fr σ30 "k") (fr σ30 "RAND"))) (call "f1" (fr σ30 "k") (pair (call "union" (v σ30 "SqnHN") (lit "1")) (fr σ30 "RAND")))) (pair (call "senc" (v σ30 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ30 "k") (fr σ30 "RAND")) (call "f4" (fr σ30 "k") (fr σ30 "RAND"))) (pair (fr σ30 "RAND") (pair (fr σ30 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ30 "k") (fr σ30 "RAND")) (call "f4" (fr σ30 "k") (fr σ30 "RAND"))) (pair (fr σ30 "RAND") (pair (fr σ30 "supi") (lit "GPI_integrity")))) (pair (fr σ30 "RAND") (pair (pair (call "xor" (call "union" (v σ30 "SqnHN") (lit "1")) (call "f5" (fr σ30 "k") (fr σ30 "RAND"))) (call "f1" (fr σ30 "k") (pair (call "union" (v σ30 "SqnHN") (lit "1")) (fr σ30 "RAND")))) (call "senc" (v σ30 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ30 "k") (fr σ30 "RAND")) (call "f4" (fr σ30 "k") (fr σ30 "RAND"))) (pair (fr σ30 "RAND") (pair (fr σ30 "supi") (lit "GPI_confidentiality"))))))))))))) := (eq83.symm.trans eq90.symm)
  have eq92 : m.cls (pair (v σ24 "UP_PRUKID") (pair (v σ24 "RAND") (pair (v σ24 "AUTN") (pair (v σ24 "P_TID") (v σ24 "GPI_MAC"))))) = m.cls (pair (v σ30 "UP_PRUKID") (pair (fr σ30 "RAND") (pair (pair (call "xor" (call "union" (v σ30 "SqnHN") (lit "1")) (call "f5" (fr σ30 "k") (fr σ30 "RAND"))) (call "f1" (fr σ30 "k") (pair (call "union" (v σ30 "SqnHN") (lit "1")) (fr σ30 "RAND")))) (pair (call "senc" (v σ30 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ30 "k") (fr σ30 "RAND")) (call "f4" (fr σ30 "k") (fr σ30 "RAND"))) (pair (fr σ30 "RAND") (pair (fr σ30 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ30 "k") (fr σ30 "RAND")) (call "f4" (fr σ30 "k") (fr σ30 "RAND"))) (pair (fr σ30 "RAND") (pair (fr σ30 "supi") (lit "GPI_integrity")))) (pair (fr σ30 "RAND") (pair (pair (call "xor" (call "union" (v σ30 "SqnHN") (lit "1")) (call "f5" (fr σ30 "k") (fr σ30 "RAND"))) (call "f1" (fr σ30 "k") (pair (call "union" (v σ30 "SqnHN") (lit "1")) (fr σ30 "RAND")))) (call "senc" (v σ30 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ30 "k") (fr σ30 "RAND")) (call "f4" (fr σ30 "k") (fr σ30 "RAND"))) (pair (fr σ30 "RAND") (pair (fr σ30 "supi") (lit "GPI_confidentiality")))))))))))) := (AgreementEvents.parts m eq91).2
  have eq93 : m.cls (pair (v σ24 "RAND") (pair (v σ24 "AUTN") (pair (v σ24 "P_TID") (v σ24 "GPI_MAC")))) = m.cls (pair (fr σ30 "RAND") (pair (pair (call "xor" (call "union" (v σ30 "SqnHN") (lit "1")) (call "f5" (fr σ30 "k") (fr σ30 "RAND"))) (call "f1" (fr σ30 "k") (pair (call "union" (v σ30 "SqnHN") (lit "1")) (fr σ30 "RAND")))) (pair (call "senc" (v σ30 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ30 "k") (fr σ30 "RAND")) (call "f4" (fr σ30 "k") (fr σ30 "RAND"))) (pair (fr σ30 "RAND") (pair (fr σ30 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ30 "k") (fr σ30 "RAND")) (call "f4" (fr σ30 "k") (fr σ30 "RAND"))) (pair (fr σ30 "RAND") (pair (fr σ30 "supi") (lit "GPI_integrity")))) (pair (fr σ30 "RAND") (pair (pair (call "xor" (call "union" (v σ30 "SqnHN") (lit "1")) (call "f5" (fr σ30 "k") (fr σ30 "RAND"))) (call "f1" (fr σ30 "k") (pair (call "union" (v σ30 "SqnHN") (lit "1")) (fr σ30 "RAND")))) (call "senc" (v σ30 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ30 "k") (fr σ30 "RAND")) (call "f4" (fr σ30 "k") (fr σ30 "RAND"))) (pair (fr σ30 "RAND") (pair (fr σ30 "supi") (lit "GPI_confidentiality"))))))))))) := (AgreementEvents.parts m eq92).2
  have eq94 : m.cls (pair (v σ24 "AUTN") (pair (v σ24 "P_TID") (v σ24 "GPI_MAC"))) = m.cls (pair (pair (call "xor" (call "union" (v σ30 "SqnHN") (lit "1")) (call "f5" (fr σ30 "k") (fr σ30 "RAND"))) (call "f1" (fr σ30 "k") (pair (call "union" (v σ30 "SqnHN") (lit "1")) (fr σ30 "RAND")))) (pair (call "senc" (v σ30 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ30 "k") (fr σ30 "RAND")) (call "f4" (fr σ30 "k") (fr σ30 "RAND"))) (pair (fr σ30 "RAND") (pair (fr σ30 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ30 "k") (fr σ30 "RAND")) (call "f4" (fr σ30 "k") (fr σ30 "RAND"))) (pair (fr σ30 "RAND") (pair (fr σ30 "supi") (lit "GPI_integrity")))) (pair (fr σ30 "RAND") (pair (pair (call "xor" (call "union" (v σ30 "SqnHN") (lit "1")) (call "f5" (fr σ30 "k") (fr σ30 "RAND"))) (call "f1" (fr σ30 "k") (pair (call "union" (v σ30 "SqnHN") (lit "1")) (fr σ30 "RAND")))) (call "senc" (v σ30 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ30 "k") (fr σ30 "RAND")) (call "f4" (fr σ30 "k") (fr σ30 "RAND"))) (pair (fr σ30 "RAND") (pair (fr σ30 "supi") (lit "GPI_confidentiality")))))))))) := (AgreementEvents.parts m eq93).2
  have eq95 : m.cls (pair (pair (call "xor" (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (call "f5" (fr σ3 "k") (v σ3 "RAND"))) (call "f1" (fr σ3 "k") (pair (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (v σ3 "RAND")))) (pair (call "senc" (v σ3 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_integrity")))) (pair (v σ3 "RAND") (pair (pair (call "xor" (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (call "f5" (fr σ3 "k") (v σ3 "RAND"))) (call "f1" (fr σ3 "k") (pair (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (v σ3 "RAND")))) (call "senc" (v σ3 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_confidentiality")))))))))) = m.cls (pair (pair (call "xor" (call "union" (v σ30 "SqnHN") (lit "1")) (call "f5" (fr σ30 "k") (fr σ30 "RAND"))) (call "f1" (fr σ30 "k") (pair (call "union" (v σ30 "SqnHN") (lit "1")) (fr σ30 "RAND")))) (pair (call "senc" (v σ30 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ30 "k") (fr σ30 "RAND")) (call "f4" (fr σ30 "k") (fr σ30 "RAND"))) (pair (fr σ30 "RAND") (pair (fr σ30 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ30 "k") (fr σ30 "RAND")) (call "f4" (fr σ30 "k") (fr σ30 "RAND"))) (pair (fr σ30 "RAND") (pair (fr σ30 "supi") (lit "GPI_integrity")))) (pair (fr σ30 "RAND") (pair (pair (call "xor" (call "union" (v σ30 "SqnHN") (lit "1")) (call "f5" (fr σ30 "k") (fr σ30 "RAND"))) (call "f1" (fr σ30 "k") (pair (call "union" (v σ30 "SqnHN") (lit "1")) (fr σ30 "RAND")))) (call "senc" (v σ30 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ30 "k") (fr σ30 "RAND")) (call "f4" (fr σ30 "k") (fr σ30 "RAND"))) (pair (fr σ30 "RAND") (pair (fr σ30 "supi") (lit "GPI_confidentiality")))))))))) := (eq80.trans (eq86.trans eq94))
  have eq96 : m.cls (pair (call "senc" (v σ3 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_integrity")))) (pair (v σ3 "RAND") (pair (pair (call "xor" (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (call "f5" (fr σ3 "k") (v σ3 "RAND"))) (call "f1" (fr σ3 "k") (pair (call "union" (v σ3 "SqnUE") (v σ3 "dif")) (v σ3 "RAND")))) (call "senc" (v σ3 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_confidentiality"))))))))) = m.cls (pair (call "senc" (v σ30 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ30 "k") (fr σ30 "RAND")) (call "f4" (fr σ30 "k") (fr σ30 "RAND"))) (pair (fr σ30 "RAND") (pair (fr σ30 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ30 "k") (fr σ30 "RAND")) (call "f4" (fr σ30 "k") (fr σ30 "RAND"))) (pair (fr σ30 "RAND") (pair (fr σ30 "supi") (lit "GPI_integrity")))) (pair (fr σ30 "RAND") (pair (pair (call "xor" (call "union" (v σ30 "SqnHN") (lit "1")) (call "f5" (fr σ30 "k") (fr σ30 "RAND"))) (call "f1" (fr σ30 "k") (pair (call "union" (v σ30 "SqnHN") (lit "1")) (fr σ30 "RAND")))) (call "senc" (v σ30 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ30 "k") (fr σ30 "RAND")) (call "f4" (fr σ30 "k") (fr σ30 "RAND"))) (pair (fr σ30 "RAND") (pair (fr σ30 "supi") (lit "GPI_confidentiality"))))))))) := (AgreementEvents.parts m eq95).2
  have eq97 : m.cls (call "senc" (v σ3 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_confidentiality"))))) = m.cls (call "senc" (v σ30 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ30 "k") (fr σ30 "RAND")) (call "f4" (fr σ30 "k") (fr σ30 "RAND"))) (pair (fr σ30 "RAND") (pair (fr σ30 "supi") (lit "GPI_confidentiality"))))) := (AgreementEvents.parts m eq96).1
  have eq98 : m.cls (v σ3 "UP_PRUKID") = m.cls (v σ30 "UP_PRUKID") := TamarinDyLean.free_application_argument Path.sessionSig (f := "senc") (xs := [(v σ3 "UP_PRUKID"),(call "KDF" (pair (call "f3" (fr σ3 "k") (v σ3 "RAND")) (call "f4" (fr σ3 "k") (v σ3 "RAND"))) (pair (v σ3 "RAND") (pair (fr σ3 "supi") (lit "GPI_confidentiality"))))]) (ys := [(v σ30 "UP_PRUKID"),(call "KDF" (pair (call "f3" (fr σ30 "k") (fr σ30 "RAND")) (call "f4" (fr σ30 "k") (fr σ30 "RAND"))) (pair (fr σ30 "RAND") (pair (fr σ30 "supi") (lit "GPI_confidentiality"))))]) (by decide +kernel) (by decide : T.sig.hasSym "senc" 2 = true) (by decide : T.sig.hasSym "senc" 2 = true) eq97 0 rfl rfl (T.built_term (by intro h; contradiction) f3.sorted (.var ⟨"UP_PRUKID",.msg⟩) (by decide +kernel)) (T.built_term (by intro h; contradiction) f30.sorted (.var ⟨"UP_PRUKID",.msg⟩) (by decide +kernel))
  have eq99 : m.cls (v σ24 "UP_PRUKID") = m.cls (v σ30 "UP_PRUKID") := (AgreementEvents.parts m eq92).1
  have eq100 : m.cls (v σ21 "UP_PRUKID") = m.cls (v σ24 "UP_PRUKID") := (AgreementEvents.parts m eq84).1
  have projection101 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[15]?) joined2_21
  change some (m.cls (v σ2 "UP_PRUKID")) = some (m.cls (v σ21 "UP_PRUKID")) at projection101
  have eq101 : m.cls (v σ2 "UP_PRUKID") = m.cls (v σ21 "UP_PRUKID") := Option.some.inj projection101
  have eq102 : m.cls (v σ2 "UP_PRUKID") = m.cls (v σ1 "UP_PRUKID") := Option.some.inj (col args2 15)
  have eq103 : m.cls (v σ3 "UP_PRUKID") = m.cls (v σ1 "UP_PRUKID") := (eq98.trans (eq99.symm.trans (eq100.symm.trans (eq101.symm.trans eq102))))
  have eq104 : m.cls (v σ2 "K_NRp") = m.cls (v σ1 "K_NRp") := Option.some.inj (col args2 14)
  have eq105 : m.cls (R[24].conclusions[0].args[18].inst σ3) = m.cls (v σ1 "K_NRp") := (eq5.trans eq104)
  have eq106 : m.cls (pair (fr σ3 "RSC") (pair (v σ3 "Nonce1") (fr σ3 "Nonce2"))) = m.cls (pair (fr σ9 "RSC") (pair (v σ9 "Nonce1") (fr σ9 "Nonce2"))) := (binaryFields m (name := "KDF") (by decide) eq12).2
  have eq107 : m.cls (fr σ3 "RSC") = m.cls (fr σ9 "RSC") := (AgreementEvents.parts m eq106).1
  have eq108 : m.cls (pair (fr σ9 "RSC") (pair (v σ9 "Nonce1") (pair (fr σ9 "supi_relay") (fr σ9 "PLMNID")))) = m.cls (pair (v σ14 "RSC") (pair (v σ14 "Nonce1") (pair (v σ14 "supi_relay") (fr σ14 "PLMNID")))) := (AgreementEvents.parts m eq18).2
  have eq109 : m.cls (fr σ9 "RSC") = m.cls (v σ14 "RSC") := (AgreementEvents.parts m eq108).1
  have projection110 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[7]?) joined8_14
  change some (m.cls (v σ8 "RSC")) = some (m.cls (v σ14 "RSC")) at projection110
  have eq110 : m.cls (v σ8 "RSC") = m.cls (v σ14 "RSC") := Option.some.inj projection110
  have eq111 : m.cls (pair (v σ8 "RSC") (pair (v σ8 "Nonce1") (fr σ8 "PLMNID"))) = m.cls (pair (fr σ13 "RSC") (pair (v σ13 "Nonce1") (fr σ13 "PLMNID"))) := (AgreementEvents.parts m eq30).2
  have eq112 : m.cls (v σ8 "RSC") = m.cls (fr σ13 "RSC") := (AgreementEvents.parts m eq111).1
  have projection113 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[3]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined4_13
  change some (m.cls (fr σ4 "RSC")) = some (m.cls (fr σ13 "RSC")) at projection113
  have eq113 : m.cls (fr σ4 "RSC") = m.cls (fr σ13 "RSC") := Option.some.inj projection113
  have eq114 : m.cls (fr σ4 "RSC") = m.cls (fr σ2 "RSC") := Option.some.inj (col args4 7)
  have eq115 : m.cls (fr σ2 "RSC") = m.cls (fr σ1 "RSC") := Option.some.inj (col args2 7)
  have eq116 : m.cls (fr σ3 "RSC") = m.cls (fr σ1 "RSC") := (eq107.trans (eq109.trans (eq110.symm.trans (eq112.trans (eq113.symm.trans (eq114.trans eq115))))))
  have eq117 : m.cls (call "KDF" (v σ2 "K_NRp") (pair (v σ2 "Nonce1") (fr σ2 "Nonce2"))) = m.cls (v σ1 "K_relay_sess") := Option.some.inj (col args2 17)
  have eq118 : m.cls (R[24].conclusions[0].args[20].inst σ3) = m.cls (v σ1 "K_relay_sess") := (eq4.trans eq117)
  have eq119 : m.cls (R[24].conclusions[0].args[21].inst σ3) = m.cls (R[23].conclusions[0].args[18].inst σ2) := binaryCong m "KDF" eq4 rfl
  have eq120 : m.cls (R[23].conclusions[0].args[18].inst σ2) = m.cls (v σ1 "K_relay_enc") := Option.some.inj (col args2 18)
  have eq121 : m.cls (R[24].conclusions[0].args[21].inst σ3) = m.cls (v σ1 "K_relay_enc") := (eq119.trans eq120)
  have eq122 : m.cls (fr σ3 "SeCap") = m.cls (fr σ21 "SeCap") := (AgreementEvents.parts m eq65).1
  have projection123 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[1]?.bind fun (f : GFact FV PV E) => f.args[9]?) joined2_21
  change some (m.cls (fr σ2 "SeCap")) = some (m.cls (fr σ21 "SeCap")) at projection123
  have eq123 : m.cls (fr σ2 "SeCap") = m.cls (fr σ21 "SeCap") := Option.some.inj projection123
  have eq124 : m.cls (fr σ2 "SeCap") = m.cls (fr σ1 "SeCap") := Option.some.inj (col args2 9)
  have eq125 : m.cls (fr σ3 "SeCap") = m.cls (fr σ1 "SeCap") := (eq122.trans (eq123.symm.trans eq124))
  have eq126 : m.cls (fr σ3 "CP_Se_Po") = m.cls (fr σ21 "CP_Se_Po") := (AgreementEvents.parts m eq61.symm).1
  have projection127 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[1]?.bind fun (f : GFact FV PV E) => f.args[10]?) joined2_21
  change some (m.cls (fr σ2 "CP_Se_Po")) = some (m.cls (fr σ21 "CP_Se_Po")) at projection127
  have eq127 : m.cls (fr σ2 "CP_Se_Po") = m.cls (fr σ21 "CP_Se_Po") := Option.some.inj projection127
  have eq128 : m.cls (fr σ2 "CP_Se_Po") = m.cls (fr σ1 "CP_Se_Po") := Option.some.inj (col args2 10)
  have eq129 : m.cls (fr σ3 "CP_Se_Po") = m.cls (fr σ1 "CP_Se_Po") := (eq126.trans (eq127.symm.trans eq128))
  have eq130 : m.cls (fr σ1 "UP_Se_Po") = m.cls (fr σ3 "UP_Se_Po") := (AgreementEvents.parts m eq57.symm).1
  exact ⟨i3,σ3,by omega,f3,eq43,eq78,eq103,eq105,eq116,eq58.symm,eq118,eq121,eq1,eq125,eq129,eq130.symm⟩

end UP_5G_Prose_authentication_protocol.RelayCompletionLink
