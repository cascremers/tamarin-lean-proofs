import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.RelayCompletion
import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.CommandAuthentication

namespace CP_5G_Prose_authentication_protocol.RelayCompletionLink
open Tamarin.Semantics CorpusLarge.Prose CorpusLarge.Prose.Derivation
abbrev m := Variant.cp
abbrev T := m.theory
abbrev R := T.rules
abbrev E := m.equations
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384

/-- Fields shared by the two source rule instances. -/
structure Fields (τ σ : GSubst FV PV) : Prop where
  actor : m.cls (fr τ "supi") = m.cls (fr σ "supi")
  peer : m.cls (fr τ "supi_relay") = m.cls (fr σ "supi_relay")
  CP_PRUKID : m.cls (v τ "CP_PRUKID") = m.cls (v σ "CP_PRUKID")
  RSC : m.cls (fr τ "RSC") = m.cls (fr σ "RSC")
  K_sessID : m.cls (pair (fr τ "LSB_KsessID") (fr τ "MSB_KsessID")) = m.cls (v σ "KsessID")
  K_relay_sess : m.cls (R[34].conclusions[0].args[19].inst τ) = m.cls (v σ "K_relay_sess")
  K_relay_enc : m.cls (R[34].conclusions[0].args[20].inst τ) = m.cls (v σ "K_relay_enc")
  K_relay_int : m.cls (R[34].conclusions[0].args[21].inst τ) = m.cls (v σ "K_relay_int")
  SeCap : m.cls (fr τ "SeCap") = m.cls (fr σ "SeCap")
  CPsecurity_policy : m.cls (fr τ "CP_Se_Po") = m.cls (fr σ "CP_Se_Po")
  UPsecurity_policy : m.cls (fr τ "UP_Se_Po") = m.cls (fr σ "UP_Se_Po")
  K_NRprose : m.cls (call "KDF" (v τ "CP_PRUK") (pair (fr τ "Nonce1") (fr τ "Nonce2"))) = m.cls (v σ "K_NRprose")

/-- Recover the peer firing and its matching event data. -/
theorem origin {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i1 σ1} (f1 : Execution.Fired T ex i1 R[35] σ1) (clean : NoChannelLeak m ex)
    (hidden : QuietHome m ex (m.cls (v σ1 "idHN"))) :
    ∃ j τ, j < i1 ∧ Execution.Fired T ex j R[34] τ ∧ Fields τ σ1 := by
  obtain ⟨i3,σ3,lt3,f3,args3⟩ := RelayCompletion.handset valid f1 clean hidden
  obtain ⟨ep,he,σ6,i6,lt6,f6,fact6⟩ := f3.origin valid R[34].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[24],R[24].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args6 := congrArg (fun f : GFact FV PV E => f.args) fact6
  have eq1 : m.cls (fr σ6 "supi") = m.cls (fr σ3 "supi") := Option.some.inj (col args6 0)
  have eq2 : m.cls (R[24].conclusions[0].args[16].inst σ6) = m.cls (v σ3 "CP_PRUK") := Option.some.inj (col args6 16)
  obtain ⟨ep,he,σ2,i2,lt2,f2,fact2⟩ := f1.origin valid R[35].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[32],R[32].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  obtain ⟨ep,he,σ5,i5,lt5,f5,args5⟩ := Path.sessionTransmission valid clean f2 R[32].premises[2] (List.getElem_mem ..) rfl
    "relaykeyresponse" (RelaySession.content R[32].premises[2] σ2) rfl
  change ep ∈ [(R[31],R[31].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,σ9,i9,lt9,f9,args9⟩ := Path.sessionTransmission valid clean f5 R[31].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateResponse2" (RelaySession.content R[31].premises[1] σ5) rfl
  change ep ∈ [(R[30],R[30].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq3 : m.cls (R[30].conclusions[1].args[3].inst σ9) = m.cls (R[31].premises[1].args[3].inst σ5) := Option.some.inj (col args9 3)
  have eq4 : m.cls (R[30].actions[0].args[0].inst σ9) = m.cls (pair (v σ5 "CP_PRUKID") (pair (v σ5 "K_NRprose") (fr σ5 "Nonce2"))) := (AgreementEvents.parts m eq3).2
  have eq5 : m.cls (pair (lit "relaykeyresponse") (pair (v σ5 "CP_PRUKID") (pair (v σ5 "K_NRprose") (fr σ5 "Nonce2")))) = m.cls (pair (lit "relaykeyresponse") (pair (v σ2 "CP_PRUKID") (pair (v σ2 "K_NRprose") (fr σ2 "Nonce2")))) := Option.some.inj (col args5 3)
  have eq6 : m.cls (pair (v σ2 "CP_PRUKID") (pair (v σ2 "K_NRprose") (fr σ2 "Nonce2"))) = m.cls (pair (v σ5 "CP_PRUKID") (pair (v σ5 "K_NRprose") (fr σ5 "Nonce2"))) := (AgreementEvents.parts m eq5.symm).2
  have eq7 : m.cls (R[30].actions[0].args[0].inst σ9) = m.cls (pair (v σ2 "CP_PRUKID") (pair (v σ2 "K_NRprose") (fr σ2 "Nonce2"))) := (eq4.trans eq6.symm)
  have eq8 : m.cls (pair (R[30].conclusions[0].args[15].inst σ9) (fr σ9 "Nonce2")) = m.cls (pair (v σ2 "K_NRprose") (fr σ2 "Nonce2")) := (AgreementEvents.parts m eq7).2
  have eq9 : m.cls (R[30].conclusions[0].args[15].inst σ9) = m.cls (v σ2 "K_NRprose") := (AgreementEvents.parts m eq8).1
  have eq10 : m.cls (R[34].conclusions[0].args[21].inst σ3) = m.cls (v σ1 "K_relay_int") := Option.some.inj (col args3 0)
  have eq11 : m.cls (R[32].conclusions[0].args[18].inst σ2) = m.cls (v σ1 "K_relay_int") := Option.some.inj (col args2 18)
  have eq12 : m.cls (R[34].conclusions[0].args[21].inst σ3) = m.cls (R[32].conclusions[0].args[18].inst σ2) := (eq10.trans eq11.symm)
  have eq13 : m.cls (R[34].conclusions[0].args[19].inst σ3) = m.cls (call "KDF" (v σ2 "K_NRprose") (pair (v σ2 "Nonce1") (fr σ2 "Nonce2"))) := (binaryFields m (name := "KDF") (by decide) eq12).1
  have eq14 : m.cls (call "KDF" (v σ3 "CP_PRUK") (pair (fr σ3 "Nonce1") (fr σ3 "Nonce2"))) = m.cls (v σ2 "K_NRprose") := (binaryFields m (name := "KDF") (by decide) eq13).1
  have eq15 : m.cls (R[30].conclusions[0].args[15].inst σ9) = m.cls (call "KDF" (v σ3 "CP_PRUK") (pair (fr σ3 "Nonce1") (fr σ3 "Nonce2"))) := (eq9.trans eq14.symm)
  have eq16 : m.cls (R[30].conclusions[0].args[14].inst σ9) = m.cls (v σ3 "CP_PRUK") := (binaryFields m (name := "KDF") (by decide) eq15).1
  have eq17 : m.cls (R[24].conclusions[0].args[16].inst σ6) = m.cls (R[30].conclusions[0].args[14].inst σ9) := (eq2.trans eq16.symm)
  have eq18 : m.cls (pair (fr σ6 "supi") (fr σ6 "RSC")) = m.cls (pair (fr σ9 "supi") (v σ9 "RSC")) := (binaryFields m (name := "KDF") (by decide) eq17).2
  have eq19 : m.cls (fr σ6 "supi") = m.cls (fr σ9 "supi") := (AgreementEvents.parts m eq18).1
  obtain ⟨ep,he,σ15,i15,lt15,f15,fact15⟩ := f9.origin valid R[30].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[21],R[21].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args15 := congrArg (fun f : GFact FV PV E => f.args) fact15
  have eq20 : m.cls (fr σ15 "supi") = m.cls (fr σ9 "supi") := Option.some.inj (col args15 1)
  obtain ⟨ep,he,σ25,i25,lt25,f25,args25⟩ := Path.sessionTransmission valid clean f15 R[21].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateRequest" (RelaySession.content R[21].premises[1] σ15) rfl
  change ep ∈ [(R[20],R[20].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq21 : m.cls (R[20].conclusions[1].args[3].inst σ25) = m.cls (R[21].premises[1].args[3].inst σ15) := Option.some.inj (col args25 3)
  have eq22 : m.cls (pair (pair (call "aenc" (pair (fr σ15 "supi") (fr σ15 "R")) (.app "pk" [(fr σ15 "sk_HN")])) (fr σ15 "idHN")) (pair (fr σ15 "RSC") (pair (v σ15 "Nonce1") (pair (pair (lit "5G") (v σ15 "idSN")) (fr σ15 "supi_relay"))))) = m.cls (pair (pair (call "aenc" (pair (fr σ25 "supi") (fr σ25 "R")) (v σ25 "pk_HN")) (fr σ25 "idHN")) (pair (v σ25 "RSC") (pair (v σ25 "Nonce1") (pair (v σ25 "SNID") (v σ25 "supi_relay"))))) := (AgreementEvents.parts m eq21.symm).2
  have eq23 : m.cls (pair (call "aenc" (pair (fr σ15 "supi") (fr σ15 "R")) (.app "pk" [(fr σ15 "sk_HN")])) (fr σ15 "idHN")) = m.cls (pair (call "aenc" (pair (fr σ25 "supi") (fr σ25 "R")) (v σ25 "pk_HN")) (fr σ25 "idHN")) := (AgreementEvents.parts m eq22).1
  have eq24 : m.cls (call "aenc" (pair (fr σ15 "supi") (fr σ15 "R")) (.app "pk" [(fr σ15 "sk_HN")])) = m.cls (call "aenc" (pair (fr σ25 "supi") (fr σ25 "R")) (v σ25 "pk_HN")) := (AgreementEvents.parts m eq23).1
  have eq25 : m.cls (pair (fr σ15 "supi") (fr σ15 "R")) = m.cls (pair (fr σ25 "supi") (fr σ25 "R")) := TamarinDyLean.free_application_argument Path.sessionSig (f := "aenc") (xs := [(pair (fr σ15 "supi") (fr σ15 "R")),(.app "pk" [(fr σ15 "sk_HN")])]) (ys := [(pair (fr σ25 "supi") (fr σ25 "R")),(v σ25 "pk_HN")]) (by decide +kernel) (by decide : T.sig.hasSym "aenc" 2 = true) (by decide : T.sig.hasSym "aenc" 2 = true) eq24 0 rfl rfl (T.built_term (by intro h; contradiction) f15.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel)) (T.built_term (by intro h; contradiction) f25.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel))
  have eq26 : m.cls (fr σ15 "supi") = m.cls (fr σ25 "supi") := (AgreementEvents.parts m eq25).1
  obtain ⟨ep,he,σ8,i8,lt8,f8,fact8⟩ := f5.origin valid R[31].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[28],R[28].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args8 := congrArg (fun f : GFact FV PV E => f.args) fact8
  obtain ⟨ep,he,σ13,i13,lt13,f13,fact13⟩ := f8.origin valid R[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[22],R[22].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args13 := congrArg (fun f : GFact FV PV E => f.args) fact13
  obtain ⟨ep,he,σ22,i22,lt22,f22,fact22⟩ := f13.origin valid R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args22 := congrArg (fun f : GFact FV PV E => f.args) fact22
  have eq27 : m.cls (fr σ22 "cid") = m.cls (fr σ13 "cid") := Option.some.inj (col args22 7)
  have eq28 : m.cls (fr σ13 "cid") = m.cls (fr σ8 "cid") := Option.some.inj (col args13 7)
  have eq29 : m.cls (fr σ8 "cid") = m.cls (fr σ5 "cid") := Option.some.inj (col args8 7)
  have eq30 : m.cls (fr σ9 "cid") = m.cls (fr σ5 "cid") := Option.some.inj (col args9 0)
  have eq31 : m.cls (fr σ15 "cid") = m.cls (fr σ9 "cid") := Option.some.inj (col args15 10)
  have eq32 : m.cls (fr σ25 "cid") = m.cls (fr σ15 "cid") := Option.some.inj (col args25 0)
  have eq33 : m.cls (fr σ22 "cid") = m.cls (fr σ25 "cid") := (eq27.trans (eq28.trans (eq29.trans (eq30.symm.trans (eq31.symm.trans eq32.symm)))))
  have joined22_25 := f22.sameAllocation f25 valid (by decide +kernel) eq33 (List.getElem_mem (n := 1) (by change 1 < 4; decide)) (List.getElem_mem (n := 1) (by change 1 < 4; decide))
  have projection34 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[2]?) joined22_25
  change some (m.cls (fr σ22 "supi")) = some (m.cls (fr σ25 "supi")) at projection34
  have eq34 : m.cls (fr σ22 "supi") = m.cls (fr σ25 "supi") := Option.some.inj projection34
  obtain ⟨ep,he,σ36,i36,lt36,f36,args36⟩ := Path.sessionTransmission valid clean f22 R[20].premises[3] (List.getElem_mem ..) rfl
    "relaykeyrequest" (RelaySession.content R[20].premises[3] σ22) rfl
  change ep ∈ [(R[19],R[19].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq35 : m.cls (R[19].conclusions[1].args[3].inst σ36) = m.cls (R[20].premises[3].args[3].inst σ22) := Option.some.inj (col args36 3)
  have eq36 : m.cls (pair (v σ22 "transactionid") (pair (pair (call "aenc" (pair (fr σ22 "supi") (fr σ22 "R")) (v σ22 "pk_HN")) (fr σ22 "idHN")) (pair (v σ22 "RSC") (v σ22 "Nonce1")))) = m.cls (pair (fr σ36 "transactionid") (pair (pair (call "aenc" (pair (fr σ36 "supi") (fr σ36 "R")) (v σ36 "pk_HN")) (fr σ36 "idHN")) (pair (fr σ36 "RSC") (v σ36 "Nonce1")))) := (AgreementEvents.parts m eq35.symm).2
  have eq37 : m.cls (pair (pair (call "aenc" (pair (fr σ22 "supi") (fr σ22 "R")) (v σ22 "pk_HN")) (fr σ22 "idHN")) (pair (v σ22 "RSC") (v σ22 "Nonce1"))) = m.cls (pair (pair (call "aenc" (pair (fr σ36 "supi") (fr σ36 "R")) (v σ36 "pk_HN")) (fr σ36 "idHN")) (pair (fr σ36 "RSC") (v σ36 "Nonce1"))) := (AgreementEvents.parts m eq36).2
  have eq38 : m.cls (pair (call "aenc" (pair (fr σ22 "supi") (fr σ22 "R")) (v σ22 "pk_HN")) (fr σ22 "idHN")) = m.cls (pair (call "aenc" (pair (fr σ36 "supi") (fr σ36 "R")) (v σ36 "pk_HN")) (fr σ36 "idHN")) := (AgreementEvents.parts m eq37).1
  have eq39 : m.cls (call "aenc" (pair (fr σ22 "supi") (fr σ22 "R")) (v σ22 "pk_HN")) = m.cls (call "aenc" (pair (fr σ36 "supi") (fr σ36 "R")) (v σ36 "pk_HN")) := (AgreementEvents.parts m eq38).1
  have eq40 : m.cls (pair (fr σ22 "supi") (fr σ22 "R")) = m.cls (pair (fr σ36 "supi") (fr σ36 "R")) := TamarinDyLean.free_application_argument Path.sessionSig (f := "aenc") (xs := [(pair (fr σ22 "supi") (fr σ22 "R")),(v σ22 "pk_HN")]) (ys := [(pair (fr σ36 "supi") (fr σ36 "R")),(v σ36 "pk_HN")]) (by decide +kernel) (by decide : T.sig.hasSym "aenc" 2 = true) (by decide : T.sig.hasSym "aenc" 2 = true) eq39 0 rfl rfl (T.built_term (by intro h; contradiction) f22.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel)) (T.built_term (by intro h; contradiction) f36.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel))
  have eq41 : m.cls (fr σ22 "supi") = m.cls (fr σ36 "supi") := (AgreementEvents.parts m eq40).1
  obtain ⟨ep,he,σ4,i4,lt4,f4,fact4⟩ := f2.origin valid R[32].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[26],R[26].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args4 := congrArg (fun f : GFact FV PV E => f.args) fact4
  obtain ⟨ep,he,σ7,i7,lt7,f7,fact7⟩ := f4.origin valid R[26].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[23],R[23].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args7 := congrArg (fun f : GFact FV PV E => f.args) fact7
  obtain ⟨ep,he,σ11,i11,lt11,f11,fact11⟩ := f7.origin valid R[23].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[19],R[19].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args11 := congrArg (fun f : GFact FV PV E => f.args) fact11
  have eq42 : m.cls (fr σ11 "transactionid") = m.cls (fr σ7 "transactionid") := Option.some.inj (col args11 0)
  have eq43 : m.cls (fr σ7 "transactionid") = m.cls (fr σ4 "transactionid") := Option.some.inj (col args7 0)
  have eq44 : m.cls (fr σ4 "transactionid") = m.cls (fr σ2 "transactionid") := Option.some.inj (col args4 0)
  have eq45 : m.cls (v σ5 "transactionid") = m.cls (fr σ2 "transactionid") := Option.some.inj (col args5 0)
  have eq46 : m.cls (v σ8 "transactionid") = m.cls (v σ5 "transactionid") := Option.some.inj (col args8 0)
  have eq47 : m.cls (v σ13 "transactionid") = m.cls (v σ8 "transactionid") := Option.some.inj (col args13 0)
  have eq48 : m.cls (v σ22 "transactionid") = m.cls (v σ13 "transactionid") := Option.some.inj (col args22 0)
  have eq49 : m.cls (fr σ36 "transactionid") = m.cls (v σ22 "transactionid") := Option.some.inj (col args36 0)
  have eq50 : m.cls (fr σ11 "transactionid") = m.cls (fr σ36 "transactionid") := (eq42.trans (eq43.trans (eq44.trans (eq45.symm.trans (eq46.symm.trans (eq47.symm.trans (eq48.symm.trans eq49.symm)))))))
  have joined11_36 := f11.sameAllocation f36 valid (by decide +kernel) eq50 (List.getElem_mem (n := 0) (by change 0 < 4; decide)) (List.getElem_mem (n := 0) (by change 0 < 4; decide))
  have projection51 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[2]?) joined11_36
  change some (m.cls (fr σ11 "supi")) = some (m.cls (fr σ36 "supi")) at projection51
  have eq51 : m.cls (fr σ11 "supi") = m.cls (fr σ36 "supi") := Option.some.inj projection51
  have eq52 : m.cls (fr σ11 "supi") = m.cls (fr σ7 "supi") := Option.some.inj (col args11 2)
  have eq53 : m.cls (fr σ7 "supi") = m.cls (fr σ4 "supi") := Option.some.inj (col args7 2)
  have eq54 : m.cls (fr σ4 "supi") = m.cls (fr σ2 "supi") := Option.some.inj (col args4 2)
  have eq55 : m.cls (fr σ2 "supi") = m.cls (fr σ1 "supi") := Option.some.inj (col args2 2)
  have eq56 : m.cls (fr σ3 "supi") = m.cls (fr σ1 "supi") := (eq1.symm.trans (eq19.trans (eq20.symm.trans (eq26.trans (eq34.symm.trans (eq41.trans (eq51.symm.trans (eq52.trans (eq53.trans (eq54.trans eq55))))))))))
  have eq57 : m.cls (fr σ6 "supi_relay") = m.cls (fr σ3 "supi_relay") := Option.some.inj (col args6 1)
  obtain ⟨ep,he,σ10,i10,lt10,f10,fact10⟩ := f6.origin valid R[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[18],R[18].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args10 := congrArg (fun f : GFact FV PV E => f.args) fact10
  have eq58 : m.cls (fr σ10 "supi_relay") = m.cls (fr σ6 "supi_relay") := Option.some.inj (col args10 1)
  obtain ⟨ep,he,σ18,i18,lt18,f18,fact18⟩ := f10.origin valid R[18].premises[9] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args18 := congrArg (fun f : GFact FV PV E => f.args) fact18
  have eq59 : m.cls (fr σ18 "supi_relay") = m.cls (fr σ10 "supi_relay") := Option.some.inj (col args18 1)
  obtain ⟨ep,he,σ19,i19,lt19,f19,fact19⟩ := f11.origin valid R[19].premises[3] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args19 := congrArg (fun f : GFact FV PV E => f.args) fact19
  have eq60 : m.cls (fr σ18 "User_info_relay") = m.cls (fr σ10 "User_info_relay") := Option.some.inj (col args18 0)
  have eq61 : m.cls (fr σ10 "User_info_relay") = m.cls (fr σ6 "User_info_relay") := Option.some.inj (col args10 3)
  have eq62 : m.cls (fr σ6 "User_info_relay") = m.cls (fr σ3 "User_info_relay") := Option.some.inj (col args6 3)
  have eq63 : m.cls (fr σ6 "idHN") = m.cls (fr σ3 "idHN") := Option.some.inj (col args6 4)
  have eq64 : m.cls (fr σ10 "idHN") = m.cls (fr σ6 "idHN") := Option.some.inj (col args10 4)
  obtain ⟨ep,he,σ17,i17,lt17,f17,fact17⟩ := f10.origin valid R[18].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[7],R[7].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args17 := congrArg (fun f : GFact FV PV E => f.args) fact17
  have eq65 : m.cls (fr σ17 "idHN") = m.cls (fr σ10 "idHN") := Option.some.inj (col args17 1)
  obtain ⟨ep,he,σ26,i26,lt26,f26,fact26⟩ := f15.origin valid R[21].premises[2] (List.getElem_mem ..)
  change ep ∈ [(R[7],R[7].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args26 := congrArg (fun f : GFact FV PV E => f.args) fact26
  have eq66 : m.cls (fr σ17 "supi") = m.cls (fr σ10 "supi") := Option.some.inj (col args17 0)
  have eq67 : m.cls (fr σ10 "supi") = m.cls (fr σ6 "supi") := Option.some.inj (col args10 0)
  have eq68 : m.cls (fr σ26 "supi") = m.cls (fr σ15 "supi") := Option.some.inj (col args26 0)
  have eq69 : m.cls (fr σ17 "supi") = m.cls (fr σ26 "supi") := (eq66.trans (eq67.trans (eq19.trans (eq20.symm.trans eq68.symm))))
  have joined17_26 := f17.sameAllocation f26 valid (by decide +kernel) eq69 (List.getElem_mem (n := 0) (by change 0 < 5; decide)) (List.getElem_mem (n := 0) (by change 0 < 5; decide))
  have projection70 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[4]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined17_26
  change some (m.cls (fr σ17 "idHN")) = some (m.cls (fr σ26 "idHN")) at projection70
  have eq70 : m.cls (fr σ17 "idHN") = m.cls (fr σ26 "idHN") := Option.some.inj projection70
  have eq71 : m.cls (fr σ26 "idHN") = m.cls (fr σ15 "idHN") := Option.some.inj (col args26 1)
  have eq72 : m.cls (fr σ15 "idHN") = m.cls (fr σ9 "idHN") := Option.some.inj (col args15 0)
  have eq73 : m.cls (fr σ9 "idHN") = m.cls (v σ5 "idHN") := Option.some.inj (col args9 1)
  have eq74 : m.cls (v σ8 "idHN") = m.cls (v σ5 "idHN") := Option.some.inj (col args8 4)
  have eq75 : m.cls (v σ13 "idHN") = m.cls (v σ8 "idHN") := Option.some.inj (col args13 4)
  have eq76 : m.cls (fr σ22 "idHN") = m.cls (v σ13 "idHN") := Option.some.inj (col args22 4)
  have eq77 : m.cls (fr σ22 "idHN") = m.cls (fr σ36 "idHN") := (AgreementEvents.parts m eq38).2
  have projection78 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[5]?) joined11_36
  change some (m.cls (fr σ11 "idHN")) = some (m.cls (fr σ36 "idHN")) at projection78
  have eq78 : m.cls (fr σ11 "idHN") = m.cls (fr σ36 "idHN") := Option.some.inj projection78
  have eq79 : m.cls (fr σ11 "idHN") = m.cls (v σ7 "idHN") := Option.some.inj (col args11 5)
  have eq80 : m.cls (v σ7 "idHN") = m.cls (fr σ4 "idHN") := Option.some.inj (col args7 5)
  have eq81 : m.cls (fr σ4 "idHN") = m.cls (v σ2 "idHN") := Option.some.inj (col args4 5)
  have eq82 : m.cls (v σ2 "idHN") = m.cls (v σ1 "idHN") := Option.some.inj (col args2 5)
  have eq83 : m.cls (fr σ3 "idHN") = m.cls (v σ1 "idHN") := (eq63.symm.trans (eq64.symm.trans (eq65.symm.trans (eq70.trans (eq71.trans (eq72.trans (eq73.trans (eq74.symm.trans (eq75.symm.trans (eq76.symm.trans (eq77.trans (eq78.symm.trans (eq79.trans (eq80.trans (eq81.trans eq82)))))))))))))))
  have hidden91 : QuietHome m ex (m.cls (fr σ3 "idHN")) := by rw [eq83]; exact hidden
  obtain ⟨i91,σ91,lt91,f91,args91⟩ := CommandAuthentication.sender valid f3 clean hidden91
  have eq84 : m.cls (pair (fr σ91 "CP_Se_Po") (pair (fr σ91 "Nonce2") (pair (fr σ91 "SeCap") (pair (fr σ91 "User_info_relay") (fr σ91 "LSB_KsessID"))))) = m.cls (pair (fr σ3 "CP_Se_Po") (pair (fr σ3 "Nonce2") (pair (fr σ3 "SeCap") (pair (fr σ3 "User_info_relay") (fr σ3 "LSB_KsessID"))))) := Option.some.inj (col args91 1)
  have eq85 : m.cls (pair (fr σ3 "Nonce2") (pair (fr σ3 "SeCap") (pair (fr σ3 "User_info_relay") (fr σ3 "LSB_KsessID")))) = m.cls (pair (fr σ91 "Nonce2") (pair (fr σ91 "SeCap") (pair (fr σ91 "User_info_relay") (fr σ91 "LSB_KsessID")))) := (AgreementEvents.parts m eq84.symm).2
  have eq86 : m.cls (pair (fr σ3 "SeCap") (pair (fr σ3 "User_info_relay") (fr σ3 "LSB_KsessID"))) = m.cls (pair (fr σ91 "SeCap") (pair (fr σ91 "User_info_relay") (fr σ91 "LSB_KsessID"))) := (AgreementEvents.parts m eq85).2
  have eq87 : m.cls (pair (fr σ3 "User_info_relay") (fr σ3 "LSB_KsessID")) = m.cls (pair (fr σ91 "User_info_relay") (fr σ91 "LSB_KsessID")) := (AgreementEvents.parts m eq86).2
  have eq88 : m.cls (fr σ3 "User_info_relay") = m.cls (fr σ91 "User_info_relay") := (AgreementEvents.parts m eq87).1
  have eq89 : m.cls (pair (fr σ2 "LSB_KsessID") (fr σ2 "MSB_KsessID")) = m.cls (v σ1 "KsessID") := Option.some.inj (col args2 19)
  have eq90 : m.cls (pair (fr σ3 "UP_Se_Po") (pair (fr σ3 "LSB_KsessID") (fr σ3 "MSB_KsessID"))) = m.cls (pair (fr σ1 "UP_Se_Po") (v σ1 "KsessID")) := Option.some.inj (col args3 1)
  have eq91 : m.cls (v σ1 "KsessID") = m.cls (pair (fr σ3 "LSB_KsessID") (fr σ3 "MSB_KsessID")) := (AgreementEvents.parts m eq90.symm).2
  have eq92 : m.cls (pair (fr σ2 "LSB_KsessID") (fr σ2 "MSB_KsessID")) = m.cls (pair (fr σ3 "LSB_KsessID") (fr σ3 "MSB_KsessID")) := (eq89.trans eq91)
  have eq93 : m.cls (fr σ2 "LSB_KsessID") = m.cls (fr σ3 "LSB_KsessID") := (AgreementEvents.parts m eq92).1
  have eq94 : m.cls (fr σ3 "LSB_KsessID") = m.cls (fr σ91 "LSB_KsessID") := (AgreementEvents.parts m eq87).2
  have eq95 : m.cls (fr σ2 "LSB_KsessID") = m.cls (fr σ91 "LSB_KsessID") := (eq93.trans eq94)
  have joined2_91 := f2.sameAllocation f91 valid (by decide +kernel) eq95 (List.getElem_mem (n := 0) (by change 0 < 3; decide)) (List.getElem_mem (n := 0) (by change 0 < 3; decide))
  have projection96 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[1]?.bind fun (f : GFact FV PV E) => f.args[3]?) joined2_91
  change some (m.cls (fr σ2 "User_info_relay")) = some (m.cls (fr σ91 "User_info_relay")) at projection96
  have eq96 : m.cls (fr σ2 "User_info_relay") = m.cls (fr σ91 "User_info_relay") := Option.some.inj projection96
  have eq97 : m.cls (fr σ4 "User_info_relay") = m.cls (fr σ2 "User_info_relay") := Option.some.inj (col args4 3)
  have eq98 : m.cls (fr σ7 "User_info_relay") = m.cls (fr σ4 "User_info_relay") := Option.some.inj (col args7 3)
  have eq99 : m.cls (fr σ11 "User_info_relay") = m.cls (fr σ7 "User_info_relay") := Option.some.inj (col args11 3)
  have eq100 : m.cls (fr σ19 "User_info_relay") = m.cls (fr σ11 "User_info_relay") := Option.some.inj (col args19 0)
  have eq101 : m.cls (fr σ18 "User_info_relay") = m.cls (fr σ19 "User_info_relay") := (eq60.trans (eq61.trans (eq62.trans (eq88.trans (eq96.symm.trans (eq97.symm.trans (eq98.symm.trans (eq99.symm.trans eq100.symm))))))))
  have joined18_19 := f18.sameAllocation f19 valid (by decide +kernel) eq101 (List.getElem_mem (n := 0) (by change 0 < 3; decide)) (List.getElem_mem (n := 0) (by change 0 < 3; decide))
  have projection102 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[2]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined18_19
  change some (m.cls (fr σ18 "supi_relay")) = some (m.cls (fr σ19 "supi_relay")) at projection102
  have eq102 : m.cls (fr σ18 "supi_relay") = m.cls (fr σ19 "supi_relay") := Option.some.inj projection102
  have eq103 : m.cls (fr σ19 "supi_relay") = m.cls (fr σ11 "supi_relay") := Option.some.inj (col args19 1)
  have eq104 : m.cls (fr σ11 "supi_relay") = m.cls (fr σ7 "supi_relay") := Option.some.inj (col args11 6)
  have eq105 : m.cls (fr σ7 "supi_relay") = m.cls (fr σ4 "supi_relay") := Option.some.inj (col args7 6)
  have eq106 : m.cls (fr σ4 "supi_relay") = m.cls (fr σ2 "supi_relay") := Option.some.inj (col args4 6)
  have eq107 : m.cls (fr σ2 "supi_relay") = m.cls (fr σ1 "supi_relay") := Option.some.inj (col args2 6)
  have eq108 : m.cls (fr σ3 "supi_relay") = m.cls (fr σ1 "supi_relay") := (eq57.symm.trans (eq58.symm.trans (eq59.symm.trans (eq102.trans (eq103.trans (eq104.trans (eq105.trans (eq106.trans eq107))))))))
  have eq109 : m.cls (R[24].conclusions[0].args[17].inst σ6) = m.cls (v σ3 "CP_PRUKID") := Option.some.inj (col args6 17)
  have eq110 : m.cls (call "KDF" (call "KDF" (pair (call "f3" (fr σ6 "k") (v σ6 "RAND")) (call "f4" (fr σ6 "k") (v σ6 "RAND"))) (pair (pair (lit "5G") (v σ6 "idSN")) (call "xor" (call "union" (v σ6 "SqnUE") (v σ6 "dif")) (call "f5" (fr σ6 "k") (v σ6 "RAND"))))) (pair (lit "EAPAKA") (pair (fr σ6 "supi") (lit "K_ausf")))) = m.cls (call "KDF" (call "KDF" (pair (call "f3" (fr σ9 "k") (fr σ9 "RAND")) (call "f4" (fr σ9 "k") (fr σ9 "RAND"))) (pair (pair (lit "5G") (v σ9 "idSN")) (call "xor" (v σ9 "SqnNext") (call "f5" (fr σ9 "k") (fr σ9 "RAND"))))) (pair (lit "EAPAKA") (pair (fr σ9 "supi") (lit "K_ausf")))) := (binaryFields m (name := "KDF") (by decide) eq17).1
  have eq111 : m.cls (fr σ6 "RSC") = m.cls (v σ9 "RSC") := (AgreementEvents.parts m eq18).2
  have eq112 : m.cls (pair (fr σ6 "RSC") (fr σ6 "supi")) = m.cls (pair (v σ9 "RSC") (fr σ9 "supi")) := binaryCong m "pair" eq111 eq19
  have eq113 : m.cls (pair (lit "CP_PRUKID") (pair (fr σ6 "RSC") (fr σ6 "supi"))) = m.cls (pair (lit "CP_PRUKID") (pair (v σ9 "RSC") (fr σ9 "supi"))) := binaryCong m "pair" rfl eq112
  have eq114 : m.cls (R[24].conclusions[0].args[17].inst σ6) = m.cls (R[30].conclusions[0].args[13].inst σ9) := binaryCong m "KDF" eq110 eq113
  have eq115 : m.cls (R[30].conclusions[0].args[13].inst σ9) = m.cls (v σ2 "CP_PRUKID") := (AgreementEvents.parts m eq7).1
  have eq116 : m.cls (v σ2 "CP_PRUKID") = m.cls (v σ1 "CP_PRUKID") := Option.some.inj (col args2 14)
  have eq117 : m.cls (v σ3 "CP_PRUKID") = m.cls (v σ1 "CP_PRUKID") := (eq109.symm.trans (eq114.trans (eq115.trans eq116)))
  have eq118 : m.cls (fr σ6 "RSC") = m.cls (fr σ3 "RSC") := Option.some.inj (col args6 7)
  have eq119 : m.cls (fr σ15 "RSC") = m.cls (v σ9 "RSC") := Option.some.inj (col args15 11)
  have eq120 : m.cls (pair (fr σ15 "RSC") (pair (v σ15 "Nonce1") (pair (pair (lit "5G") (v σ15 "idSN")) (fr σ15 "supi_relay")))) = m.cls (pair (v σ25 "RSC") (pair (v σ25 "Nonce1") (pair (v σ25 "SNID") (v σ25 "supi_relay")))) := (AgreementEvents.parts m eq22).2
  have eq121 : m.cls (fr σ15 "RSC") = m.cls (v σ25 "RSC") := (AgreementEvents.parts m eq120).1
  have projection122 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[5]?) joined22_25
  change some (m.cls (v σ22 "RSC")) = some (m.cls (v σ25 "RSC")) at projection122
  have eq122 : m.cls (v σ22 "RSC") = m.cls (v σ25 "RSC") := Option.some.inj projection122
  have eq123 : m.cls (pair (v σ22 "RSC") (v σ22 "Nonce1")) = m.cls (pair (fr σ36 "RSC") (v σ36 "Nonce1")) := (AgreementEvents.parts m eq37).2
  have eq124 : m.cls (v σ22 "RSC") = m.cls (fr σ36 "RSC") := (AgreementEvents.parts m eq123).1
  have projection125 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[2]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined11_36
  change some (m.cls (fr σ11 "RSC")) = some (m.cls (fr σ36 "RSC")) at projection125
  have eq125 : m.cls (fr σ11 "RSC") = m.cls (fr σ36 "RSC") := Option.some.inj projection125
  have eq126 : m.cls (fr σ11 "RSC") = m.cls (fr σ7 "RSC") := Option.some.inj (col args11 7)
  have eq127 : m.cls (fr σ7 "RSC") = m.cls (fr σ4 "RSC") := Option.some.inj (col args7 7)
  have eq128 : m.cls (fr σ4 "RSC") = m.cls (fr σ2 "RSC") := Option.some.inj (col args4 7)
  have eq129 : m.cls (fr σ2 "RSC") = m.cls (fr σ1 "RSC") := Option.some.inj (col args2 7)
  have eq130 : m.cls (fr σ3 "RSC") = m.cls (fr σ1 "RSC") := (eq118.symm.trans (eq111.trans (eq119.symm.trans (eq121.trans (eq122.symm.trans (eq124.trans (eq125.symm.trans (eq126.trans (eq127.trans (eq128.trans eq129))))))))))
  have eq131 : m.cls (call "KDF" (v σ2 "K_NRprose") (pair (v σ2 "Nonce1") (fr σ2 "Nonce2"))) = m.cls (v σ1 "K_relay_sess") := Option.some.inj (col args2 16)
  have eq132 : m.cls (R[34].conclusions[0].args[19].inst σ3) = m.cls (v σ1 "K_relay_sess") := (eq13.trans eq131)
  have eq133 : m.cls (R[34].conclusions[0].args[20].inst σ3) = m.cls (R[32].conclusions[0].args[17].inst σ2) := binaryCong m "KDF" eq13 rfl
  have eq134 : m.cls (R[32].conclusions[0].args[17].inst σ2) = m.cls (v σ1 "K_relay_enc") := Option.some.inj (col args2 17)
  have eq135 : m.cls (R[34].conclusions[0].args[20].inst σ3) = m.cls (v σ1 "K_relay_enc") := (eq133.trans eq134)
  have eq136 : m.cls (fr σ3 "SeCap") = m.cls (fr σ91 "SeCap") := (AgreementEvents.parts m eq86).1
  have projection137 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[1]?.bind fun (f : GFact FV PV E) => f.args[9]?) joined2_91
  change some (m.cls (fr σ2 "SeCap")) = some (m.cls (fr σ91 "SeCap")) at projection137
  have eq137 : m.cls (fr σ2 "SeCap") = m.cls (fr σ91 "SeCap") := Option.some.inj projection137
  have eq138 : m.cls (fr σ2 "SeCap") = m.cls (fr σ1 "SeCap") := Option.some.inj (col args2 9)
  have eq139 : m.cls (fr σ3 "SeCap") = m.cls (fr σ1 "SeCap") := (eq136.trans (eq137.symm.trans eq138))
  have eq140 : m.cls (fr σ3 "CP_Se_Po") = m.cls (fr σ91 "CP_Se_Po") := (AgreementEvents.parts m eq84.symm).1
  have projection141 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[1]?.bind fun (f : GFact FV PV E) => f.args[10]?) joined2_91
  change some (m.cls (fr σ2 "CP_Se_Po")) = some (m.cls (fr σ91 "CP_Se_Po")) at projection141
  have eq141 : m.cls (fr σ2 "CP_Se_Po") = m.cls (fr σ91 "CP_Se_Po") := Option.some.inj projection141
  have eq142 : m.cls (fr σ2 "CP_Se_Po") = m.cls (fr σ1 "CP_Se_Po") := Option.some.inj (col args2 10)
  have eq143 : m.cls (fr σ3 "CP_Se_Po") = m.cls (fr σ1 "CP_Se_Po") := (eq140.trans (eq141.symm.trans eq142))
  have eq144 : m.cls (fr σ1 "UP_Se_Po") = m.cls (fr σ3 "UP_Se_Po") := (AgreementEvents.parts m eq90.symm).1
  have eq145 : m.cls (v σ2 "K_NRprose") = m.cls (v σ1 "K_NRprose") := Option.some.inj (col args2 13)
  have eq146 : m.cls (call "KDF" (v σ3 "CP_PRUK") (pair (fr σ3 "Nonce1") (fr σ3 "Nonce2"))) = m.cls (v σ1 "K_NRprose") := (eq14.trans eq145)
  exact ⟨i3,σ3,by omega,f3,eq56,eq108,eq117,eq130,eq91.symm,eq132,eq135,eq10,eq139,eq143,eq144.symm,eq146⟩

end CP_5G_Prose_authentication_protocol.RelayCompletionLink
