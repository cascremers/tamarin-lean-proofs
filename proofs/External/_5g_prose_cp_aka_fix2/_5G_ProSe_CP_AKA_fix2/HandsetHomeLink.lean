import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.RelayCompletion
import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.CommandAuthentication
import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.AccessSuccess
import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.HomeRequest

namespace CP_5G_Prose_authentication_protocol.HandsetHomeLink
open Tamarin.Semantics CorpusLarge.Prose CorpusLarge.Prose.Derivation
abbrev m := Variant.cp
abbrev T := m.theory
abbrev R := T.rules
abbrev E := m.equations
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384

/-- Fields shared by the two source rule instances. -/
structure Fields (τ σ : GSubst FV PV) : Prop where
  actor : m.cls (fr τ "idHN") = m.cls (fr σ "idHN")
  peer : m.cls (fr τ "supi") = m.cls (fr σ "supi")
  RSC : m.cls (v τ "RSC") = m.cls (fr σ "RSC")
  CP_PRUK : m.cls (R[30].conclusions[0].args[14].inst τ) = m.cls (v σ "CP_PRUK")
  CP_PRUKID : m.cls (R[30].conclusions[0].args[13].inst τ) = m.cls (v σ "CP_PRUKID")
  supi : m.cls (fr τ "supi") = m.cls (fr σ "supi")
  PLMNID : m.cls (v τ "idSN") = m.cls (v σ "idSN")

/-- Recover the peer firing and its matching event data. -/
theorem origin {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i1 σ1} (f1 : Execution.Fired T ex i1 R[36] σ1) (clean : NoChannelLeak m ex)
    (hidden : QuietHome m ex (m.cls (fr σ1 "idHN"))) :
    ∃ j τ, j < i1 ∧ Execution.Fired T ex j R[30] τ ∧ Fields τ σ1 := by
  obtain ⟨i4,σ4,lt4,f4,args4⟩ := RelayCompletion.relay valid f1 clean hidden
  obtain ⟨ep,he,σ6,i6,lt6,f6,fact6⟩ := f4.origin valid R[35].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[32],R[32].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args6 := congrArg (fun f : GFact FV PV E => f.args) fact6
  obtain ⟨ep,he,σ9,i9,lt9,f9,args9⟩ := Path.sessionTransmission valid clean f6 R[32].premises[2] (List.getElem_mem ..) rfl
    "relaykeyresponse" (RelaySession.content R[32].premises[2] σ6) rfl
  change ep ∈ [(R[31],R[31].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,σ14,i14,lt14,f14,args14⟩ := Path.sessionTransmission valid clean f9 R[31].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateResponse2" (RelaySession.content R[31].premises[1] σ9) rfl
  change ep ∈ [(R[30],R[30].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,σ19,i19,lt19,f19,fact19⟩ := f14.origin valid R[30].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[21],R[21].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args19 := congrArg (fun f : GFact FV PV E => f.args) fact19
  have eq1 : m.cls (fr σ19 "idHN") = m.cls (fr σ14 "idHN") := Option.some.inj (col args19 0)
  obtain ⟨ep,he,σ28,i28,lt28,f28,fact28⟩ := f19.origin valid R[21].premises[2] (List.getElem_mem ..)
  change ep ∈ [(R[7],R[7].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args28 := congrArg (fun f : GFact FV PV E => f.args) fact28
  have eq2 : m.cls (fr σ28 "idHN") = m.cls (fr σ19 "idHN") := Option.some.inj (col args28 1)
  obtain ⟨ep,he,σ2,i2,lt2,f2,fact2⟩ := f1.origin valid R[36].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[34],R[34].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  obtain ⟨ep,he,σ5,i5,lt5,f5,fact5⟩ := f2.origin valid R[34].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[24],R[24].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args5 := congrArg (fun f : GFact FV PV E => f.args) fact5
  obtain ⟨ep,he,σ7,i7,lt7,f7,fact7⟩ := f5.origin valid R[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[18],R[18].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args7 := congrArg (fun f : GFact FV PV E => f.args) fact7
  obtain ⟨ep,he,σ10,i10,lt10,f10,fact10⟩ := f7.origin valid R[18].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[7],R[7].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args10 := congrArg (fun f : GFact FV PV E => f.args) fact10
  have eq3 : m.cls (fr σ10 "supi") = m.cls (fr σ7 "supi") := Option.some.inj (col args10 0)
  have eq4 : m.cls (fr σ7 "supi") = m.cls (fr σ5 "supi") := Option.some.inj (col args7 0)
  have eq5 : m.cls (R[24].conclusions[0].args[16].inst σ5) = m.cls (v σ2 "CP_PRUK") := Option.some.inj (col args5 16)
  have eq6 : m.cls (R[30].conclusions[1].args[3].inst σ14) = m.cls (R[31].premises[1].args[3].inst σ9) := Option.some.inj (col args14 3)
  have eq7 : m.cls (R[30].actions[0].args[0].inst σ14) = m.cls (pair (v σ9 "CP_PRUKID") (pair (v σ9 "K_NRprose") (fr σ9 "Nonce2"))) := (AgreementEvents.parts m eq6).2
  have eq8 : m.cls (pair (lit "relaykeyresponse") (pair (v σ9 "CP_PRUKID") (pair (v σ9 "K_NRprose") (fr σ9 "Nonce2")))) = m.cls (pair (lit "relaykeyresponse") (pair (v σ6 "CP_PRUKID") (pair (v σ6 "K_NRprose") (fr σ6 "Nonce2")))) := Option.some.inj (col args9 3)
  have eq9 : m.cls (pair (v σ6 "CP_PRUKID") (pair (v σ6 "K_NRprose") (fr σ6 "Nonce2"))) = m.cls (pair (v σ9 "CP_PRUKID") (pair (v σ9 "K_NRprose") (fr σ9 "Nonce2"))) := (AgreementEvents.parts m eq8.symm).2
  have eq10 : m.cls (R[30].actions[0].args[0].inst σ14) = m.cls (pair (v σ6 "CP_PRUKID") (pair (v σ6 "K_NRprose") (fr σ6 "Nonce2"))) := (eq7.trans eq9.symm)
  have eq11 : m.cls (pair (R[30].conclusions[0].args[15].inst σ14) (fr σ14 "Nonce2")) = m.cls (pair (v σ6 "K_NRprose") (fr σ6 "Nonce2")) := (AgreementEvents.parts m eq10).2
  have eq12 : m.cls (R[30].conclusions[0].args[15].inst σ14) = m.cls (v σ6 "K_NRprose") := (AgreementEvents.parts m eq11).1
  have eq13 : m.cls (R[34].conclusions[0].args[21].inst σ2) = m.cls (v σ1 "K_relay_int") := Option.some.inj (col args2 21)
  have eq14 : m.cls (v σ4 "K_relay_int") = m.cls (v σ1 "K_relay_int") := Option.some.inj (col args4 0)
  have eq15 : m.cls (R[32].conclusions[0].args[18].inst σ6) = m.cls (v σ4 "K_relay_int") := Option.some.inj (col args6 18)
  have eq16 : m.cls (R[34].conclusions[0].args[21].inst σ2) = m.cls (R[32].conclusions[0].args[18].inst σ6) := (eq13.trans (eq14.symm.trans eq15.symm))
  have eq17 : m.cls (R[34].conclusions[0].args[19].inst σ2) = m.cls (call "KDF" (v σ6 "K_NRprose") (pair (v σ6 "Nonce1") (fr σ6 "Nonce2"))) := (binaryFields m (name := "KDF") (by decide) eq16).1
  have eq18 : m.cls (call "KDF" (v σ2 "CP_PRUK") (pair (fr σ2 "Nonce1") (fr σ2 "Nonce2"))) = m.cls (v σ6 "K_NRprose") := (binaryFields m (name := "KDF") (by decide) eq17).1
  have eq19 : m.cls (R[30].conclusions[0].args[15].inst σ14) = m.cls (call "KDF" (v σ2 "CP_PRUK") (pair (fr σ2 "Nonce1") (fr σ2 "Nonce2"))) := (eq12.trans eq18.symm)
  have eq20 : m.cls (R[30].conclusions[0].args[14].inst σ14) = m.cls (v σ2 "CP_PRUK") := (binaryFields m (name := "KDF") (by decide) eq19).1
  have eq21 : m.cls (R[24].conclusions[0].args[16].inst σ5) = m.cls (R[30].conclusions[0].args[14].inst σ14) := (eq5.trans eq20.symm)
  have eq22 : m.cls (pair (fr σ5 "supi") (fr σ5 "RSC")) = m.cls (pair (fr σ14 "supi") (v σ14 "RSC")) := (binaryFields m (name := "KDF") (by decide) eq21).2
  have eq23 : m.cls (fr σ5 "supi") = m.cls (fr σ14 "supi") := (AgreementEvents.parts m eq22).1
  have eq24 : m.cls (fr σ19 "supi") = m.cls (fr σ14 "supi") := Option.some.inj (col args19 1)
  have eq25 : m.cls (fr σ28 "supi") = m.cls (fr σ19 "supi") := Option.some.inj (col args28 0)
  have eq26 : m.cls (fr σ10 "supi") = m.cls (fr σ28 "supi") := (eq3.trans (eq4.trans (eq23.trans (eq24.symm.trans eq25.symm))))
  have joined10_28 := f10.sameAllocation f28 valid (by decide +kernel) eq26 (List.getElem_mem (n := 0) (by change 0 < 5; decide)) (List.getElem_mem (n := 0) (by change 0 < 5; decide))
  have projection27 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[4]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined10_28
  change some (m.cls (fr σ10 "idHN")) = some (m.cls (fr σ28 "idHN")) at projection27
  have eq27 : m.cls (fr σ10 "idHN") = m.cls (fr σ28 "idHN") := Option.some.inj projection27
  have eq28 : m.cls (fr σ10 "idHN") = m.cls (fr σ7 "idHN") := Option.some.inj (col args10 1)
  have eq29 : m.cls (fr σ7 "idHN") = m.cls (fr σ5 "idHN") := Option.some.inj (col args7 4)
  have eq30 : m.cls (fr σ5 "idHN") = m.cls (fr σ2 "idHN") := Option.some.inj (col args5 4)
  have eq31 : m.cls (fr σ2 "idHN") = m.cls (fr σ1 "idHN") := Option.some.inj (col args2 4)
  have eq32 : m.cls (fr σ14 "idHN") = m.cls (fr σ1 "idHN") := (eq1.symm.trans (eq2.symm.trans (eq27.symm.trans (eq28.trans (eq29.trans (eq30.trans eq31))))))
  have eq33 : m.cls (fr σ5 "supi") = m.cls (fr σ2 "supi") := Option.some.inj (col args5 0)
  have eq34 : m.cls (fr σ2 "supi") = m.cls (fr σ1 "supi") := Option.some.inj (col args2 0)
  have eq35 : m.cls (fr σ14 "supi") = m.cls (fr σ1 "supi") := (eq23.symm.trans (eq33.trans eq34))
  have eq36 : m.cls (fr σ5 "RSC") = m.cls (v σ14 "RSC") := (AgreementEvents.parts m eq22).2
  have eq37 : m.cls (fr σ5 "RSC") = m.cls (fr σ2 "RSC") := Option.some.inj (col args5 7)
  have eq38 : m.cls (fr σ2 "RSC") = m.cls (fr σ1 "RSC") := Option.some.inj (col args2 7)
  have eq39 : m.cls (v σ14 "RSC") = m.cls (fr σ1 "RSC") := (eq36.symm.trans (eq37.trans eq38))
  have eq40 : m.cls (v σ2 "CP_PRUK") = m.cls (v σ1 "CP_PRUK") := Option.some.inj (col args2 16)
  have eq41 : m.cls (R[30].conclusions[0].args[14].inst σ14) = m.cls (v σ1 "CP_PRUK") := (eq20.trans eq40)
  have eq42 : m.cls (call "KDF" (call "KDF" (pair (call "f3" (fr σ5 "k") (v σ5 "RAND")) (call "f4" (fr σ5 "k") (v σ5 "RAND"))) (pair (pair (lit "5G") (v σ5 "idSN")) (call "xor" (call "union" (v σ5 "SqnUE") (v σ5 "dif")) (call "f5" (fr σ5 "k") (v σ5 "RAND"))))) (pair (lit "EAPAKA") (pair (fr σ5 "supi") (lit "K_ausf")))) = m.cls (call "KDF" (call "KDF" (pair (call "f3" (fr σ14 "k") (fr σ14 "RAND")) (call "f4" (fr σ14 "k") (fr σ14 "RAND"))) (pair (pair (lit "5G") (v σ14 "idSN")) (call "xor" (v σ14 "SqnNext") (call "f5" (fr σ14 "k") (fr σ14 "RAND"))))) (pair (lit "EAPAKA") (pair (fr σ14 "supi") (lit "K_ausf")))) := (binaryFields m (name := "KDF") (by decide) eq21).1
  have eq43 : m.cls (pair (fr σ5 "RSC") (fr σ5 "supi")) = m.cls (pair (v σ14 "RSC") (fr σ14 "supi")) := binaryCong m "pair" eq36 eq23
  have eq44 : m.cls (pair (lit "CP_PRUKID") (pair (fr σ5 "RSC") (fr σ5 "supi"))) = m.cls (pair (lit "CP_PRUKID") (pair (v σ14 "RSC") (fr σ14 "supi"))) := binaryCong m "pair" rfl eq43
  have eq45 : m.cls (R[24].conclusions[0].args[17].inst σ5) = m.cls (R[30].conclusions[0].args[13].inst σ14) := binaryCong m "KDF" eq42 eq44
  have eq46 : m.cls (R[24].conclusions[0].args[17].inst σ5) = m.cls (v σ2 "CP_PRUKID") := Option.some.inj (col args5 17)
  have eq47 : m.cls (v σ2 "CP_PRUKID") = m.cls (v σ1 "CP_PRUKID") := Option.some.inj (col args2 17)
  have eq48 : m.cls (R[30].conclusions[0].args[13].inst σ14) = m.cls (v σ1 "CP_PRUKID") := (eq45.symm.trans (eq46.trans eq47))
  have eq49 : m.cls (call "KDF" (pair (call "f3" (fr σ5 "k") (v σ5 "RAND")) (call "f4" (fr σ5 "k") (v σ5 "RAND"))) (pair (pair (lit "5G") (v σ5 "idSN")) (call "xor" (call "union" (v σ5 "SqnUE") (v σ5 "dif")) (call "f5" (fr σ5 "k") (v σ5 "RAND"))))) = m.cls (call "KDF" (pair (call "f3" (fr σ14 "k") (fr σ14 "RAND")) (call "f4" (fr σ14 "k") (fr σ14 "RAND"))) (pair (pair (lit "5G") (v σ14 "idSN")) (call "xor" (v σ14 "SqnNext") (call "f5" (fr σ14 "k") (fr σ14 "RAND"))))) := (binaryFields m (name := "KDF") (by decide) eq42).1
  have eq50 : m.cls (pair (pair (lit "5G") (v σ5 "idSN")) (call "xor" (call "union" (v σ5 "SqnUE") (v σ5 "dif")) (call "f5" (fr σ5 "k") (v σ5 "RAND")))) = m.cls (pair (pair (lit "5G") (v σ14 "idSN")) (call "xor" (v σ14 "SqnNext") (call "f5" (fr σ14 "k") (fr σ14 "RAND")))) := (binaryFields m (name := "KDF") (by decide) eq49).2
  have eq51 : m.cls (pair (lit "5G") (v σ5 "idSN")) = m.cls (pair (lit "5G") (v σ14 "idSN")) := (AgreementEvents.parts m eq50).1
  have eq52 : m.cls (v σ5 "idSN") = m.cls (v σ14 "idSN") := (AgreementEvents.parts m eq51).2
  have eq53 : m.cls (v σ5 "idSN") = m.cls (v σ2 "idSN") := Option.some.inj (col args5 15)
  have eq54 : m.cls (v σ2 "idSN") = m.cls (v σ1 "idSN") := Option.some.inj (col args2 15)
  have eq55 : m.cls (v σ14 "idSN") = m.cls (v σ1 "idSN") := (eq52.symm.trans (eq53.trans eq54))
  exact ⟨i14,σ14,by omega,f14,eq32,eq35,eq39,eq41,eq48,eq35,eq55⟩

end CP_5G_Prose_authentication_protocol.HandsetHomeLink
