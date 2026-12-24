import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.RelayCompletion
import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.CommandAuthentication
import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.AccessSuccess
import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.HomeRequest

namespace CP_5G_Prose_authentication_protocol.HomeHandsetLink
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
  peer : m.cls (fr τ "idHN") = m.cls (fr σ "idHN")
  RSC : m.cls (fr τ "RSC") = m.cls (v σ "RSC")
  supi : m.cls (fr τ "supi") = m.cls (fr σ "supi")
  CP_PRUK : m.cls (R[24].conclusions[0].args[16].inst τ) = m.cls (v σ "CP_PRUK")
  CP_PRUKID : m.cls (R[24].conclusions[0].args[17].inst τ) = m.cls (v σ "CP_PRUKID")
  PLMNID : m.cls (v τ "idSN") = m.cls (v σ "idSN")

/-- Recover the peer firing and its matching event data. -/
theorem origin {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i1 σ1} (f1 : Execution.Fired T ex i1 R[38] σ1) (clean : NoChannelLeak m ex)
    (hidden : QuietHome m ex (m.cls (fr σ1 "idHN"))) :
    ∃ j τ, j < i1 ∧ Execution.Fired T ex j R[24] τ ∧ Fields τ σ1 := by
  obtain ⟨i3,σ3,lt3,f3,args3⟩ := AccessSuccess.home valid clean f1
  obtain ⟨i7,σ7,lt7,f7,args7⟩ := AccessSuccess.serving valid clean f3
  obtain ⟨ep,he,σ15,i15,lt15,f15,fact15⟩ := f7.origin valid R[35].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[32],R[32].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args15 := congrArg (fun f : GFact FV PV E => f.args) fact15
  have eq1 : m.cls (v σ15 "idHN") = m.cls (v σ7 "idHN") := Option.some.inj (col args15 5)
  obtain ⟨ep,he,σ25,i25,lt25,f25,fact25⟩ := f15.origin valid R[32].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[26],R[26].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args25 := congrArg (fun f : GFact FV PV E => f.args) fact25
  have eq2 : m.cls (fr σ25 "idHN") = m.cls (v σ15 "idHN") := Option.some.inj (col args25 5)
  obtain ⟨ep,he,σ43,i43,lt43,f43,fact43⟩ := f25.origin valid R[26].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[23],R[23].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args43 := congrArg (fun f : GFact FV PV E => f.args) fact43
  have eq3 : m.cls (v σ43 "idHN") = m.cls (fr σ25 "idHN") := Option.some.inj (col args43 5)
  obtain ⟨ep,he,σ64,i64,lt64,f64,fact64⟩ := f43.origin valid R[23].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[19],R[19].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args64 := congrArg (fun f : GFact FV PV E => f.args) fact64
  have eq4 : m.cls (fr σ64 "idHN") = m.cls (v σ43 "idHN") := Option.some.inj (col args64 5)
  obtain ⟨ep,he,σ2,i2,lt2,f2,fact2⟩ := f1.origin valid R[38].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[30],R[30].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  obtain ⟨ep,he,σ4,i4,lt4,f4,fact4⟩ := f2.origin valid R[30].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[21],R[21].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args4 := congrArg (fun f : GFact FV PV E => f.args) fact4
  obtain ⟨ep,he,σ8,i8,lt8,f8,args8⟩ := Path.sessionTransmission valid clean f4 R[21].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateRequest" (RelaySession.content R[21].premises[1] σ4) rfl
  change ep ∈ [(R[20],R[20].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,σ17,i17,lt17,f17,args17⟩ := Path.sessionTransmission valid clean f8 R[20].premises[3] (List.getElem_mem ..) rfl
    "relaykeyrequest" (RelaySession.content R[20].premises[3] σ8) rfl
  change ep ∈ [(R[19],R[19].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq5 : m.cls (fr σ17 "transactionid") = m.cls (v σ8 "transactionid") := Option.some.inj (col args17 0)
  obtain ⟨ep,he,σ6,i6,lt6,f6,fact6⟩ := f3.origin valid R[37].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[31],R[31].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args6 := congrArg (fun f : GFact FV PV E => f.args) fact6
  obtain ⟨ep,he,σ13,i13,lt13,f13,fact13⟩ := f6.origin valid R[31].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[28],R[28].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args13 := congrArg (fun f : GFact FV PV E => f.args) fact13
  obtain ⟨ep,he,σ21,i21,lt21,f21,fact21⟩ := f13.origin valid R[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[22],R[22].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args21 := congrArg (fun f : GFact FV PV E => f.args) fact21
  obtain ⟨ep,he,σ35,i35,lt35,f35,fact35⟩ := f21.origin valid R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args35 := congrArg (fun f : GFact FV PV E => f.args) fact35
  have eq6 : m.cls (fr σ8 "cid") = m.cls (fr σ4 "cid") := Option.some.inj (col args8 0)
  have eq7 : m.cls (fr σ4 "cid") = m.cls (fr σ2 "cid") := Option.some.inj (col args4 10)
  have eq8 : m.cls (fr σ2 "cid") = m.cls (fr σ1 "cid") := Option.some.inj (col args2 10)
  have eq9 : m.cls (fr σ3 "cid") = m.cls (fr σ1 "cid") := Option.some.inj (col args3 0)
  have eq10 : m.cls (fr σ6 "cid") = m.cls (fr σ3 "cid") := Option.some.inj (col args6 7)
  have eq11 : m.cls (fr σ13 "cid") = m.cls (fr σ6 "cid") := Option.some.inj (col args13 7)
  have eq12 : m.cls (fr σ21 "cid") = m.cls (fr σ13 "cid") := Option.some.inj (col args21 7)
  have eq13 : m.cls (fr σ35 "cid") = m.cls (fr σ21 "cid") := Option.some.inj (col args35 7)
  have eq14 : m.cls (fr σ8 "cid") = m.cls (fr σ35 "cid") := (eq6.trans (eq7.trans (eq8.trans (eq9.symm.trans (eq10.symm.trans (eq11.symm.trans (eq12.symm.trans eq13.symm)))))))
  have joined8_35 := f8.sameAllocation f35 valid (by decide +kernel) eq14 (List.getElem_mem (n := 1) (by change 1 < 4; decide)) (List.getElem_mem (n := 1) (by change 1 < 4; decide))
  have projection15 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[3]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined8_35
  change some (m.cls (v σ8 "transactionid")) = some (m.cls (v σ35 "transactionid")) at projection15
  have eq15 : m.cls (v σ8 "transactionid") = m.cls (v σ35 "transactionid") := Option.some.inj projection15
  have eq16 : m.cls (v σ35 "transactionid") = m.cls (v σ21 "transactionid") := Option.some.inj (col args35 0)
  have eq17 : m.cls (v σ21 "transactionid") = m.cls (v σ13 "transactionid") := Option.some.inj (col args21 0)
  have eq18 : m.cls (v σ13 "transactionid") = m.cls (v σ6 "transactionid") := Option.some.inj (col args13 0)
  have eq19 : m.cls (v σ6 "transactionid") = m.cls (v σ3 "transactionid") := Option.some.inj (col args6 0)
  have eq20 : m.cls (fr σ7 "transactionid") = m.cls (v σ3 "transactionid") := Option.some.inj (col args7 0)
  have eq21 : m.cls (fr σ15 "transactionid") = m.cls (fr σ7 "transactionid") := Option.some.inj (col args15 0)
  have eq22 : m.cls (fr σ25 "transactionid") = m.cls (fr σ15 "transactionid") := Option.some.inj (col args25 0)
  have eq23 : m.cls (fr σ43 "transactionid") = m.cls (fr σ25 "transactionid") := Option.some.inj (col args43 0)
  have eq24 : m.cls (fr σ64 "transactionid") = m.cls (fr σ43 "transactionid") := Option.some.inj (col args64 0)
  have eq25 : m.cls (fr σ17 "transactionid") = m.cls (fr σ64 "transactionid") := (eq5.trans (eq15.trans (eq16.trans (eq17.trans (eq18.trans (eq19.trans (eq20.symm.trans (eq21.symm.trans (eq22.symm.trans (eq23.symm.trans eq24.symm))))))))))
  have joined17_64 := f17.sameAllocation f64 valid (by decide +kernel) eq25 (List.getElem_mem (n := 0) (by change 0 < 4; decide)) (List.getElem_mem (n := 0) (by change 0 < 4; decide))
  have projection26 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[5]?) joined17_64
  change some (m.cls (fr σ17 "idHN")) = some (m.cls (fr σ64 "idHN")) at projection26
  have eq26 : m.cls (fr σ17 "idHN") = m.cls (fr σ64 "idHN") := Option.some.inj projection26
  have eq27 : m.cls (R[19].conclusions[1].args[3].inst σ17) = m.cls (R[20].premises[3].args[3].inst σ8) := Option.some.inj (col args17 3)
  have eq28 : m.cls (pair (v σ8 "transactionid") (pair (pair (call "aenc" (pair (fr σ8 "supi") (fr σ8 "R")) (v σ8 "pk_HN")) (fr σ8 "idHN")) (pair (v σ8 "RSC") (v σ8 "Nonce1")))) = m.cls (pair (fr σ17 "transactionid") (pair (pair (call "aenc" (pair (fr σ17 "supi") (fr σ17 "R")) (v σ17 "pk_HN")) (fr σ17 "idHN")) (pair (fr σ17 "RSC") (v σ17 "Nonce1")))) := (AgreementEvents.parts m eq27.symm).2
  have eq29 : m.cls (pair (pair (call "aenc" (pair (fr σ8 "supi") (fr σ8 "R")) (v σ8 "pk_HN")) (fr σ8 "idHN")) (pair (v σ8 "RSC") (v σ8 "Nonce1"))) = m.cls (pair (pair (call "aenc" (pair (fr σ17 "supi") (fr σ17 "R")) (v σ17 "pk_HN")) (fr σ17 "idHN")) (pair (fr σ17 "RSC") (v σ17 "Nonce1"))) := (AgreementEvents.parts m eq28).2
  have eq30 : m.cls (pair (call "aenc" (pair (fr σ8 "supi") (fr σ8 "R")) (v σ8 "pk_HN")) (fr σ8 "idHN")) = m.cls (pair (call "aenc" (pair (fr σ17 "supi") (fr σ17 "R")) (v σ17 "pk_HN")) (fr σ17 "idHN")) := (AgreementEvents.parts m eq29).1
  have eq31 : m.cls (fr σ8 "idHN") = m.cls (fr σ17 "idHN") := (AgreementEvents.parts m eq30).2
  have eq32 : m.cls (fr σ8 "idHN") = m.cls (fr σ4 "idHN") := Option.some.inj (col args8 2)
  have eq33 : m.cls (fr σ4 "idHN") = m.cls (fr σ2 "idHN") := Option.some.inj (col args4 0)
  have eq34 : m.cls (fr σ2 "idHN") = m.cls (fr σ1 "idHN") := Option.some.inj (col args2 0)
  have eq35 : m.cls (v σ7 "idHN") = m.cls (fr σ1 "idHN") := (eq1.symm.trans (eq2.symm.trans (eq3.symm.trans (eq4.symm.trans (eq26.symm.trans (eq31.symm.trans (eq32.trans (eq33.trans eq34))))))))
  have hidden192 : QuietHome m ex (m.cls (v σ7 "idHN")) := by rw [eq35]; exact hidden
  obtain ⟨i192,σ192,lt192,f192,args192⟩ := RelayCompletion.handset valid f7 clean hidden192
  obtain ⟨ep,he,σ193,i193,lt193,f193,fact193⟩ := f192.origin valid R[34].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[24],R[24].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args193 := congrArg (fun f : GFact FV PV E => f.args) fact193
  obtain ⟨ep,he,σ26,i26,lt26,f26,args26⟩ := Path.sessionTransmission valid clean f15 R[32].premises[2] (List.getElem_mem ..) rfl
    "relaykeyresponse" (RelaySession.content R[32].premises[2] σ15) rfl
  change ep ∈ [(R[31],R[31].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,σ45,i45,lt45,f45,args45⟩ := Path.sessionTransmission valid clean f26 R[31].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateResponse2" (RelaySession.content R[31].premises[1] σ26) rfl
  change ep ∈ [(R[30],R[30].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq36 : m.cls (R[30].conclusions[1].args[3].inst σ45) = m.cls (R[31].premises[1].args[3].inst σ26) := Option.some.inj (col args45 3)
  have eq37 : m.cls (R[30].actions[0].args[0].inst σ45) = m.cls (pair (v σ26 "CP_PRUKID") (pair (v σ26 "K_NRprose") (fr σ26 "Nonce2"))) := (AgreementEvents.parts m eq36).2
  have eq38 : m.cls (pair (lit "relaykeyresponse") (pair (v σ26 "CP_PRUKID") (pair (v σ26 "K_NRprose") (fr σ26 "Nonce2")))) = m.cls (pair (lit "relaykeyresponse") (pair (v σ15 "CP_PRUKID") (pair (v σ15 "K_NRprose") (fr σ15 "Nonce2")))) := Option.some.inj (col args26 3)
  have eq39 : m.cls (pair (v σ15 "CP_PRUKID") (pair (v σ15 "K_NRprose") (fr σ15 "Nonce2"))) = m.cls (pair (v σ26 "CP_PRUKID") (pair (v σ26 "K_NRprose") (fr σ26 "Nonce2"))) := (AgreementEvents.parts m eq38.symm).2
  have eq40 : m.cls (R[30].actions[0].args[0].inst σ45) = m.cls (pair (v σ15 "CP_PRUKID") (pair (v σ15 "K_NRprose") (fr σ15 "Nonce2"))) := (eq37.trans eq39.symm)
  have eq41 : m.cls (pair (R[30].conclusions[0].args[15].inst σ45) (fr σ45 "Nonce2")) = m.cls (pair (v σ15 "K_NRprose") (fr σ15 "Nonce2")) := (AgreementEvents.parts m eq40).2
  have eq42 : m.cls (R[30].conclusions[0].args[15].inst σ45) = m.cls (v σ15 "K_NRprose") := (AgreementEvents.parts m eq41).1
  have eq43 : m.cls (R[34].conclusions[0].args[21].inst σ192) = m.cls (v σ7 "K_relay_int") := Option.some.inj (col args192 0)
  have eq44 : m.cls (R[32].conclusions[0].args[18].inst σ15) = m.cls (v σ7 "K_relay_int") := Option.some.inj (col args15 18)
  have eq45 : m.cls (R[34].conclusions[0].args[21].inst σ192) = m.cls (R[32].conclusions[0].args[18].inst σ15) := (eq43.trans eq44.symm)
  have eq46 : m.cls (R[34].conclusions[0].args[19].inst σ192) = m.cls (call "KDF" (v σ15 "K_NRprose") (pair (v σ15 "Nonce1") (fr σ15 "Nonce2"))) := (binaryFields m (name := "KDF") (by decide) eq45).1
  have eq47 : m.cls (call "KDF" (v σ192 "CP_PRUK") (pair (fr σ192 "Nonce1") (fr σ192 "Nonce2"))) = m.cls (v σ15 "K_NRprose") := (binaryFields m (name := "KDF") (by decide) eq46).1
  have eq48 : m.cls (R[30].conclusions[0].args[15].inst σ45) = m.cls (call "KDF" (v σ192 "CP_PRUK") (pair (fr σ192 "Nonce1") (fr σ192 "Nonce2"))) := (eq42.trans eq47.symm)
  have eq49 : m.cls (R[30].conclusions[0].args[14].inst σ45) = m.cls (v σ192 "CP_PRUK") := (binaryFields m (name := "KDF") (by decide) eq48).1
  have eq50 : m.cls (R[24].conclusions[0].args[16].inst σ193) = m.cls (v σ192 "CP_PRUK") := Option.some.inj (col args193 16)
  have eq51 : m.cls (R[30].conclusions[0].args[14].inst σ45) = m.cls (R[24].conclusions[0].args[16].inst σ193) := (eq49.trans eq50.symm)
  have eq52 : m.cls (pair (fr σ45 "supi") (v σ45 "RSC")) = m.cls (pair (fr σ193 "supi") (fr σ193 "RSC")) := (binaryFields m (name := "KDF") (by decide) eq51).2
  have eq53 : m.cls (fr σ45 "supi") = m.cls (fr σ193 "supi") := (AgreementEvents.parts m eq52).1
  obtain ⟨ep,he,σ68,i68,lt68,f68,fact68⟩ := f45.origin valid R[30].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[21],R[21].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args68 := congrArg (fun f : GFact FV PV E => f.args) fact68
  have eq54 : m.cls (fr σ68 "supi") = m.cls (fr σ45 "supi") := Option.some.inj (col args68 1)
  obtain ⟨ep,he,σ96,i96,lt96,f96,args96⟩ := Path.sessionTransmission valid clean f68 R[21].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateRequest" (RelaySession.content R[21].premises[1] σ68) rfl
  change ep ∈ [(R[20],R[20].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq55 : m.cls (R[20].conclusions[1].args[3].inst σ96) = m.cls (R[21].premises[1].args[3].inst σ68) := Option.some.inj (col args96 3)
  have eq56 : m.cls (pair (pair (call "aenc" (pair (fr σ68 "supi") (fr σ68 "R")) (.app "pk" [(fr σ68 "sk_HN")])) (fr σ68 "idHN")) (pair (fr σ68 "RSC") (pair (v σ68 "Nonce1") (pair (pair (lit "5G") (v σ68 "idSN")) (fr σ68 "supi_relay"))))) = m.cls (pair (pair (call "aenc" (pair (fr σ96 "supi") (fr σ96 "R")) (v σ96 "pk_HN")) (fr σ96 "idHN")) (pair (v σ96 "RSC") (pair (v σ96 "Nonce1") (pair (v σ96 "SNID") (v σ96 "supi_relay"))))) := (AgreementEvents.parts m eq55.symm).2
  have eq57 : m.cls (pair (call "aenc" (pair (fr σ68 "supi") (fr σ68 "R")) (.app "pk" [(fr σ68 "sk_HN")])) (fr σ68 "idHN")) = m.cls (pair (call "aenc" (pair (fr σ96 "supi") (fr σ96 "R")) (v σ96 "pk_HN")) (fr σ96 "idHN")) := (AgreementEvents.parts m eq56).1
  have eq58 : m.cls (call "aenc" (pair (fr σ68 "supi") (fr σ68 "R")) (.app "pk" [(fr σ68 "sk_HN")])) = m.cls (call "aenc" (pair (fr σ96 "supi") (fr σ96 "R")) (v σ96 "pk_HN")) := (AgreementEvents.parts m eq57).1
  have eq59 : m.cls (pair (fr σ68 "supi") (fr σ68 "R")) = m.cls (pair (fr σ96 "supi") (fr σ96 "R")) := TamarinDyLean.free_application_argument Path.sessionSig (f := "aenc") (xs := [(pair (fr σ68 "supi") (fr σ68 "R")),(.app "pk" [(fr σ68 "sk_HN")])]) (ys := [(pair (fr σ96 "supi") (fr σ96 "R")),(v σ96 "pk_HN")]) (by decide +kernel) (by decide : T.sig.hasSym "aenc" 2 = true) (by decide : T.sig.hasSym "aenc" 2 = true) eq58 0 rfl rfl (T.built_term (by intro h; contradiction) f68.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel)) (T.built_term (by intro h; contradiction) f96.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel))
  have eq60 : m.cls (fr σ68 "supi") = m.cls (fr σ96 "supi") := (AgreementEvents.parts m eq59).1
  obtain ⟨ep,he,σ44,i44,lt44,f44,fact44⟩ := f26.origin valid R[31].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[28],R[28].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args44 := congrArg (fun f : GFact FV PV E => f.args) fact44
  obtain ⟨ep,he,σ66,i66,lt66,f66,fact66⟩ := f44.origin valid R[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[22],R[22].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args66 := congrArg (fun f : GFact FV PV E => f.args) fact66
  obtain ⟨ep,he,σ93,i93,lt93,f93,fact93⟩ := f66.origin valid R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args93 := congrArg (fun f : GFact FV PV E => f.args) fact93
  have eq61 : m.cls (v σ26 "transactionid") = m.cls (fr σ15 "transactionid") := Option.some.inj (col args26 0)
  have eq62 : m.cls (v σ44 "transactionid") = m.cls (v σ26 "transactionid") := Option.some.inj (col args44 0)
  have eq63 : m.cls (v σ66 "transactionid") = m.cls (v σ44 "transactionid") := Option.some.inj (col args66 0)
  have eq64 : m.cls (v σ93 "transactionid") = m.cls (v σ66 "transactionid") := Option.some.inj (col args93 0)
  have eq65 : m.cls (v σ8 "transactionid") = m.cls (v σ93 "transactionid") := (eq15.trans (eq16.trans (eq17.trans (eq18.trans (eq19.trans (eq20.symm.trans (eq21.symm.trans (eq61.symm.trans (eq62.symm.trans (eq63.symm.trans eq64.symm))))))))))
  have joined8_93 := HomeRequest.serving valid clean f8 f93 eq65
  have projection66 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[1]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined8_93
  change some (m.cls (fr σ8 "cid")) = some (m.cls (fr σ93 "cid")) at projection66
  have eq66 : m.cls (fr σ8 "cid") = m.cls (fr σ93 "cid") := Option.some.inj projection66
  have eq67 : m.cls (fr σ93 "cid") = m.cls (fr σ66 "cid") := Option.some.inj (col args93 7)
  have eq68 : m.cls (fr σ66 "cid") = m.cls (fr σ44 "cid") := Option.some.inj (col args66 7)
  have eq69 : m.cls (fr σ44 "cid") = m.cls (fr σ26 "cid") := Option.some.inj (col args44 7)
  have eq70 : m.cls (fr σ45 "cid") = m.cls (fr σ26 "cid") := Option.some.inj (col args45 0)
  have eq71 : m.cls (fr σ68 "cid") = m.cls (fr σ45 "cid") := Option.some.inj (col args68 10)
  have eq72 : m.cls (fr σ96 "cid") = m.cls (fr σ68 "cid") := Option.some.inj (col args96 0)
  have eq73 : m.cls (fr σ8 "cid") = m.cls (fr σ96 "cid") := (eq66.trans (eq67.trans (eq68.trans (eq69.trans (eq70.symm.trans (eq71.symm.trans eq72.symm))))))
  have joined8_96 := f8.sameAllocation f96 valid (by decide +kernel) eq73 (List.getElem_mem (n := 1) (by change 1 < 4; decide)) (List.getElem_mem (n := 1) (by change 1 < 4; decide))
  have projection74 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[2]?) joined8_96
  change some (m.cls (fr σ8 "supi")) = some (m.cls (fr σ96 "supi")) at projection74
  have eq74 : m.cls (fr σ8 "supi") = m.cls (fr σ96 "supi") := Option.some.inj projection74
  have eq75 : m.cls (R[20].conclusions[1].args[3].inst σ8) = m.cls (R[21].premises[1].args[3].inst σ4) := Option.some.inj (col args8 3)
  have eq76 : m.cls (pair (pair (call "aenc" (pair (fr σ4 "supi") (fr σ4 "R")) (.app "pk" [(fr σ4 "sk_HN")])) (fr σ4 "idHN")) (pair (fr σ4 "RSC") (pair (v σ4 "Nonce1") (pair (pair (lit "5G") (v σ4 "idSN")) (fr σ4 "supi_relay"))))) = m.cls (pair (pair (call "aenc" (pair (fr σ8 "supi") (fr σ8 "R")) (v σ8 "pk_HN")) (fr σ8 "idHN")) (pair (v σ8 "RSC") (pair (v σ8 "Nonce1") (pair (v σ8 "SNID") (v σ8 "supi_relay"))))) := (AgreementEvents.parts m eq75.symm).2
  have eq77 : m.cls (pair (call "aenc" (pair (fr σ4 "supi") (fr σ4 "R")) (.app "pk" [(fr σ4 "sk_HN")])) (fr σ4 "idHN")) = m.cls (pair (call "aenc" (pair (fr σ8 "supi") (fr σ8 "R")) (v σ8 "pk_HN")) (fr σ8 "idHN")) := (AgreementEvents.parts m eq76).1
  have eq78 : m.cls (call "aenc" (pair (fr σ4 "supi") (fr σ4 "R")) (.app "pk" [(fr σ4 "sk_HN")])) = m.cls (call "aenc" (pair (fr σ8 "supi") (fr σ8 "R")) (v σ8 "pk_HN")) := (AgreementEvents.parts m eq77).1
  have eq79 : m.cls (pair (fr σ4 "supi") (fr σ4 "R")) = m.cls (pair (fr σ8 "supi") (fr σ8 "R")) := TamarinDyLean.free_application_argument Path.sessionSig (f := "aenc") (xs := [(pair (fr σ4 "supi") (fr σ4 "R")),(.app "pk" [(fr σ4 "sk_HN")])]) (ys := [(pair (fr σ8 "supi") (fr σ8 "R")),(v σ8 "pk_HN")]) (by decide +kernel) (by decide : T.sig.hasSym "aenc" 2 = true) (by decide : T.sig.hasSym "aenc" 2 = true) eq78 0 rfl rfl (T.built_term (by intro h; contradiction) f4.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel)) (T.built_term (by intro h; contradiction) f8.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel))
  have eq80 : m.cls (fr σ4 "supi") = m.cls (fr σ8 "supi") := (AgreementEvents.parts m eq79).1
  have eq81 : m.cls (fr σ4 "supi") = m.cls (fr σ2 "supi") := Option.some.inj (col args4 1)
  have eq82 : m.cls (fr σ2 "supi") = m.cls (fr σ1 "supi") := Option.some.inj (col args2 1)
  have eq83 : m.cls (fr σ193 "supi") = m.cls (fr σ1 "supi") := (eq53.symm.trans (eq54.symm.trans (eq60.trans (eq74.symm.trans (eq80.symm.trans (eq81.trans eq82))))))
  obtain ⟨ep,he,σ194,i194,lt194,f194,fact194⟩ := f193.origin valid R[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[18],R[18].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args194 := congrArg (fun f : GFact FV PV E => f.args) fact194
  have eq84 : m.cls (fr σ194 "idHN") = m.cls (fr σ193 "idHN") := Option.some.inj (col args194 4)
  obtain ⟨ep,he,σ195,i195,lt195,f195,fact195⟩ := f194.origin valid R[18].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[7],R[7].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args195 := congrArg (fun f : GFact FV PV E => f.args) fact195
  have eq85 : m.cls (fr σ195 "idHN") = m.cls (fr σ194 "idHN") := Option.some.inj (col args195 1)
  obtain ⟨ep,he,σ9,i9,lt9,f9,fact9⟩ := f4.origin valid R[21].premises[2] (List.getElem_mem ..)
  change ep ∈ [(R[7],R[7].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args9 := congrArg (fun f : GFact FV PV E => f.args) fact9
  have eq86 : m.cls (fr σ9 "supi") = m.cls (fr σ4 "supi") := Option.some.inj (col args9 0)
  have eq87 : m.cls (fr σ194 "supi") = m.cls (fr σ193 "supi") := Option.some.inj (col args194 0)
  have eq88 : m.cls (fr σ195 "supi") = m.cls (fr σ194 "supi") := Option.some.inj (col args195 0)
  have eq89 : m.cls (fr σ9 "supi") = m.cls (fr σ195 "supi") := (eq86.trans (eq80.trans (eq74.trans (eq60.symm.trans (eq54.trans (eq53.trans (eq87.symm.trans eq88.symm)))))))
  have joined9_195 := f9.sameAllocation f195 valid (by decide +kernel) eq89 (List.getElem_mem (n := 0) (by change 0 < 5; decide)) (List.getElem_mem (n := 0) (by change 0 < 5; decide))
  have projection90 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[4]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined9_195
  change some (m.cls (fr σ9 "idHN")) = some (m.cls (fr σ195 "idHN")) at projection90
  have eq90 : m.cls (fr σ9 "idHN") = m.cls (fr σ195 "idHN") := Option.some.inj projection90
  have eq91 : m.cls (fr σ9 "idHN") = m.cls (fr σ4 "idHN") := Option.some.inj (col args9 1)
  have eq92 : m.cls (fr σ193 "idHN") = m.cls (fr σ1 "idHN") := (eq84.symm.trans (eq85.symm.trans (eq90.symm.trans (eq91.trans (eq33.trans eq34)))))
  have eq93 : m.cls (v σ45 "RSC") = m.cls (fr σ193 "RSC") := (AgreementEvents.parts m eq52).2
  have eq94 : m.cls (fr σ68 "RSC") = m.cls (v σ45 "RSC") := Option.some.inj (col args68 11)
  have eq95 : m.cls (pair (fr σ68 "RSC") (pair (v σ68 "Nonce1") (pair (pair (lit "5G") (v σ68 "idSN")) (fr σ68 "supi_relay")))) = m.cls (pair (v σ96 "RSC") (pair (v σ96 "Nonce1") (pair (v σ96 "SNID") (v σ96 "supi_relay")))) := (AgreementEvents.parts m eq56).2
  have eq96 : m.cls (fr σ68 "RSC") = m.cls (v σ96 "RSC") := (AgreementEvents.parts m eq95).1
  have projection97 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[5]?) joined8_96
  change some (m.cls (v σ8 "RSC")) = some (m.cls (v σ96 "RSC")) at projection97
  have eq97 : m.cls (v σ8 "RSC") = m.cls (v σ96 "RSC") := Option.some.inj projection97
  have eq98 : m.cls (pair (fr σ4 "RSC") (pair (v σ4 "Nonce1") (pair (pair (lit "5G") (v σ4 "idSN")) (fr σ4 "supi_relay")))) = m.cls (pair (v σ8 "RSC") (pair (v σ8 "Nonce1") (pair (v σ8 "SNID") (v σ8 "supi_relay")))) := (AgreementEvents.parts m eq76).2
  have eq99 : m.cls (fr σ4 "RSC") = m.cls (v σ8 "RSC") := (AgreementEvents.parts m eq98).1
  have eq100 : m.cls (fr σ4 "RSC") = m.cls (v σ2 "RSC") := Option.some.inj (col args4 11)
  have eq101 : m.cls (v σ2 "RSC") = m.cls (v σ1 "RSC") := Option.some.inj (col args2 11)
  have eq102 : m.cls (fr σ193 "RSC") = m.cls (v σ1 "RSC") := (eq93.symm.trans (eq94.symm.trans (eq96.trans (eq97.symm.trans (eq99.symm.trans (eq100.trans eq101))))))
  have eq103 : m.cls (fr σ4 "k") = m.cls (fr σ2 "k") := Option.some.inj (col args4 4)
  have eq104 : m.cls (fr σ9 "k") = m.cls (fr σ4 "k") := Option.some.inj (col args9 2)
  obtain ⟨ep,he,σ97,i97,lt97,f97,fact97⟩ := f68.origin valid R[21].premises[2] (List.getElem_mem ..)
  change ep ∈ [(R[7],R[7].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args97 := congrArg (fun f : GFact FV PV E => f.args) fact97
  have eq105 : m.cls (fr σ97 "supi") = m.cls (fr σ68 "supi") := Option.some.inj (col args97 0)
  have eq106 : m.cls (fr σ9 "supi") = m.cls (fr σ97 "supi") := (eq86.trans (eq80.trans (eq74.trans (eq60.symm.trans eq105.symm))))
  have joined9_97 := f9.sameAllocation f97 valid (by decide +kernel) eq106 (List.getElem_mem (n := 0) (by change 0 < 5; decide)) (List.getElem_mem (n := 0) (by change 0 < 5; decide))
  have projection107 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[1]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined9_97
  change some (m.cls (fr σ9 "k")) = some (m.cls (fr σ97 "k")) at projection107
  have eq107 : m.cls (fr σ9 "k") = m.cls (fr σ97 "k") := Option.some.inj projection107
  have eq108 : m.cls (fr σ97 "k") = m.cls (fr σ68 "k") := Option.some.inj (col args97 2)
  have eq109 : m.cls (fr σ68 "k") = m.cls (fr σ45 "k") := Option.some.inj (col args68 4)
  have eq110 : m.cls (fr σ2 "k") = m.cls (fr σ45 "k") := (eq103.symm.trans (eq104.symm.trans (eq107.trans (eq108.trans eq109))))
  obtain ⟨ep,he,σ14,i14,lt14,f14,args14⟩ := Path.sessionTransmission valid clean f6 R[31].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateResponse2" (RelaySession.content R[31].premises[1] σ6) rfl
  change ep ∈ [(R[30],R[30].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq111 : m.cls (fr σ14 "cid") = m.cls (fr σ6 "cid") := Option.some.inj (col args14 0)
  have eq112 : m.cls (fr σ2 "cid") = m.cls (fr σ14 "cid") := (eq8.trans (eq9.symm.trans (eq10.symm.trans eq111.symm)))
  have joined2_14 := HomeRequest.response valid clean f2 f14 eq112
  have projection113 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[0]?.bind fun (f : GFact FV PV E) => f.args[7]?) joined2_14
  change some (m.cls (fr σ2 "RAND")) = some (m.cls (fr σ14 "RAND")) at projection113
  have eq113 : m.cls (fr σ2 "RAND") = m.cls (fr σ14 "RAND") := Option.some.inj projection113
  have eq114 : m.cls (fr σ14 "cid") = m.cls (fr σ45 "cid") := (eq111.trans (eq10.trans (eq9.trans (eq8.symm.trans (eq7.symm.trans (eq6.symm.trans (eq66.trans (eq67.trans (eq68.trans (eq69.trans eq70.symm))))))))))
  have joined14_45 := HomeRequest.response valid clean f14 f45 eq114
  have projection115 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[0]?.bind fun (f : GFact FV PV E) => f.args[7]?) joined14_45
  change some (m.cls (fr σ14 "RAND")) = some (m.cls (fr σ45 "RAND")) at projection115
  have eq115 : m.cls (fr σ14 "RAND") = m.cls (fr σ45 "RAND") := Option.some.inj projection115
  have eq116 : m.cls (fr σ2 "RAND") = m.cls (fr σ45 "RAND") := (eq113.trans eq115)
  have eq117 : m.cls (call "f3" (fr σ2 "k") (fr σ2 "RAND")) = m.cls (call "f3" (fr σ45 "k") (fr σ45 "RAND")) := binaryCong m "f3" eq110 eq116
  have eq118 : m.cls (call "f4" (fr σ2 "k") (fr σ2 "RAND")) = m.cls (call "f4" (fr σ45 "k") (fr σ45 "RAND")) := binaryCong m "f4" eq110 eq116
  have eq119 : m.cls (pair (call "f3" (fr σ2 "k") (fr σ2 "RAND")) (call "f4" (fr σ2 "k") (fr σ2 "RAND"))) = m.cls (pair (call "f3" (fr σ45 "k") (fr σ45 "RAND")) (call "f4" (fr σ45 "k") (fr σ45 "RAND"))) := binaryCong m "pair" eq117 eq118
  have eq120 : m.cls (v σ2 "idSN") = m.cls (v σ1 "idSN") := Option.some.inj (col args2 3)
  have eq121 : m.cls (fr σ3 "idSN") = m.cls (v σ1 "idSN") := Option.some.inj (col args3 1)
  have eq122 : m.cls (fr σ7 "idSN") = m.cls (fr σ3 "idSN") := Option.some.inj (col args7 2)
  have eq123 : m.cls (fr σ15 "idSN") = m.cls (fr σ7 "idSN") := Option.some.inj (col args15 4)
  have eq124 : m.cls (fr σ26 "idSN") = m.cls (fr σ15 "idSN") := Option.some.inj (col args26 1)
  have eq125 : m.cls (v σ45 "idSN") = m.cls (fr σ26 "idSN") := Option.some.inj (col args45 2)
  have eq126 : m.cls (v σ2 "idSN") = m.cls (v σ45 "idSN") := (eq120.trans (eq121.symm.trans (eq122.symm.trans (eq123.symm.trans (eq124.symm.trans eq125.symm)))))
  have eq127 : m.cls (pair (lit "5G") (v σ2 "idSN")) = m.cls (pair (lit "5G") (v σ45 "idSN")) := binaryCong m "pair" rfl eq126
  obtain ⟨ep,he,σ5,i5,lt5,f5,args5⟩ := Path.sessionTransmission valid clean f2 R[30].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateRequest2" (RelaySession.content R[30].premises[1] σ2) rfl
  change ep ∈ [(R[28],R[28].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,σ11,i11,lt11,f11,fact11⟩ := f5.origin valid R[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[22],R[22].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args11 := congrArg (fun f : GFact FV PV E => f.args) fact11
  obtain ⟨ep,he,σ19,i19,lt19,f19,args19⟩ := Path.sessionTransmission valid clean f11 R[22].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateResponse" (RelaySession.content R[22].premises[1] σ11) rfl
  change ep ∈ [(R[21],R[21].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq128 : m.cls (fr σ5 "cid") = m.cls (fr σ2 "cid") := Option.some.inj (col args5 0)
  have eq129 : m.cls (fr σ11 "cid") = m.cls (fr σ5 "cid") := Option.some.inj (col args11 7)
  have eq130 : m.cls (fr σ19 "cid") = m.cls (fr σ11 "cid") := Option.some.inj (col args19 0)
  have eq131 : m.cls (fr σ4 "cid") = m.cls (fr σ19 "cid") := (eq7.trans (eq128.symm.trans (eq129.symm.trans eq130.symm)))
  have joined4_19 := HomeRequest.request valid clean f4 f19 eq131
  have projection132 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[4]?.bind fun (f : GFact FV PV E) => f.args[2]?) joined4_19
  change some (m.cls (v σ4 "SqnHN")) = some (m.cls (v σ19 "SqnHN")) at projection132
  have eq132 : m.cls (v σ4 "SqnHN") = m.cls (v σ19 "SqnHN") := Option.some.inj projection132
  have eq133 : m.cls (call "union" (v σ4 "SqnHN") (lit "1")) = m.cls (call "union" (v σ19 "SqnHN") (lit "1")) := binaryCong m "union" eq132 rfl
  have eq134 : m.cls (call "union" (v σ4 "SqnHN") (lit "1")) = m.cls (v σ2 "SqnNext") := Option.some.inj (col args4 5)
  have eq135 : m.cls (call "union" (v σ19 "SqnHN") (lit "1")) = m.cls (v σ2 "SqnNext") := (eq133.symm.trans eq134)
  have projection136 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[2]?.bind fun (f : GFact FV PV E) => f.args[2]?) joined4_19
  change some (m.cls (fr σ4 "k")) = some (m.cls (fr σ19 "k")) at projection136
  have eq136 : m.cls (fr σ4 "k") = m.cls (fr σ19 "k") := Option.some.inj projection136
  have eq137 : m.cls (fr σ2 "k") = m.cls (fr σ19 "k") := (eq103.symm.trans eq136)
  have eq138 : m.cls (fr σ4 "RAND") = m.cls (fr σ2 "RAND") := Option.some.inj (col args4 7)
  have projection139 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[5]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined4_19
  change some (m.cls (fr σ4 "RAND")) = some (m.cls (fr σ19 "RAND")) at projection139
  have eq139 : m.cls (fr σ4 "RAND") = m.cls (fr σ19 "RAND") := Option.some.inj projection139
  have eq140 : m.cls (fr σ2 "RAND") = m.cls (fr σ19 "RAND") := (eq138.symm.trans eq139)
  have eq141 : m.cls (call "f5" (fr σ2 "k") (fr σ2 "RAND")) = m.cls (call "f5" (fr σ19 "k") (fr σ19 "RAND")) := binaryCong m "f5" eq137 eq140
  have eq142 : m.cls (call "xor" (call "union" (v σ19 "SqnHN") (lit "1")) (call "f5" (fr σ19 "k") (fr σ19 "RAND"))) = m.cls (call "xor" (v σ2 "SqnNext") (call "f5" (fr σ2 "k") (fr σ2 "RAND"))) := binaryCong m "xor" eq135 eq141.symm
  have projection143 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[0]?.bind fun (f : GFact FV PV E) => f.args[5]?) joined2_14
  change some (m.cls (v σ2 "SqnNext")) = some (m.cls (v σ14 "SqnNext")) at projection143
  have eq143 : m.cls (v σ2 "SqnNext") = m.cls (v σ14 "SqnNext") := Option.some.inj projection143
  have projection144 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[0]?.bind fun (f : GFact FV PV E) => f.args[5]?) joined14_45
  change some (m.cls (v σ14 "SqnNext")) = some (m.cls (v σ45 "SqnNext")) at projection144
  have eq144 : m.cls (v σ14 "SqnNext") = m.cls (v σ45 "SqnNext") := Option.some.inj projection144
  have eq145 : m.cls (call "union" (v σ19 "SqnHN") (lit "1")) = m.cls (v σ45 "SqnNext") := (eq133.symm.trans (eq134.trans (eq143.trans eq144)))
  have eq146 : m.cls (call "f5" (fr σ2 "k") (fr σ2 "RAND")) = m.cls (call "f5" (fr σ45 "k") (fr σ45 "RAND")) := binaryCong m "f5" eq110 eq116
  have eq147 : m.cls (call "f5" (fr σ19 "k") (fr σ19 "RAND")) = m.cls (call "f5" (fr σ45 "k") (fr σ45 "RAND")) := (eq141.symm.trans eq146)
  have eq148 : m.cls (call "xor" (call "union" (v σ19 "SqnHN") (lit "1")) (call "f5" (fr σ19 "k") (fr σ19 "RAND"))) = m.cls (call "xor" (v σ45 "SqnNext") (call "f5" (fr σ45 "k") (fr σ45 "RAND"))) := binaryCong m "xor" eq145 eq147
  have eq149 : m.cls (call "xor" (v σ2 "SqnNext") (call "f5" (fr σ2 "k") (fr σ2 "RAND"))) = m.cls (call "xor" (v σ45 "SqnNext") (call "f5" (fr σ45 "k") (fr σ45 "RAND"))) := (eq142.symm.trans eq148)
  have eq150 : m.cls (pair (pair (lit "5G") (v σ2 "idSN")) (call "xor" (v σ2 "SqnNext") (call "f5" (fr σ2 "k") (fr σ2 "RAND")))) = m.cls (pair (pair (lit "5G") (v σ45 "idSN")) (call "xor" (v σ45 "SqnNext") (call "f5" (fr σ45 "k") (fr σ45 "RAND")))) := binaryCong m "pair" eq127 eq149
  have eq151 : m.cls (call "KDF" (pair (call "f3" (fr σ2 "k") (fr σ2 "RAND")) (call "f4" (fr σ2 "k") (fr σ2 "RAND"))) (pair (pair (lit "5G") (v σ2 "idSN")) (call "xor" (v σ2 "SqnNext") (call "f5" (fr σ2 "k") (fr σ2 "RAND"))))) = m.cls (call "KDF" (pair (call "f3" (fr σ45 "k") (fr σ45 "RAND")) (call "f4" (fr σ45 "k") (fr σ45 "RAND"))) (pair (pair (lit "5G") (v σ45 "idSN")) (call "xor" (v σ45 "SqnNext") (call "f5" (fr σ45 "k") (fr σ45 "RAND"))))) := binaryCong m "KDF" eq119 eq150
  have eq152 : m.cls (fr σ2 "supi") = m.cls (fr σ45 "supi") := (eq81.symm.trans (eq80.trans (eq74.trans (eq60.symm.trans eq54))))
  have eq153 : m.cls (pair (fr σ2 "supi") (lit "K_ausf")) = m.cls (pair (fr σ45 "supi") (lit "K_ausf")) := binaryCong m "pair" eq152 rfl
  have eq154 : m.cls (pair (lit "EAPAKA") (pair (fr σ2 "supi") (lit "K_ausf"))) = m.cls (pair (lit "EAPAKA") (pair (fr σ45 "supi") (lit "K_ausf"))) := binaryCong m "pair" rfl eq153
  have eq155 : m.cls (call "KDF" (call "KDF" (pair (call "f3" (fr σ2 "k") (fr σ2 "RAND")) (call "f4" (fr σ2 "k") (fr σ2 "RAND"))) (pair (pair (lit "5G") (v σ2 "idSN")) (call "xor" (v σ2 "SqnNext") (call "f5" (fr σ2 "k") (fr σ2 "RAND"))))) (pair (lit "EAPAKA") (pair (fr σ2 "supi") (lit "K_ausf")))) = m.cls (call "KDF" (call "KDF" (pair (call "f3" (fr σ45 "k") (fr σ45 "RAND")) (call "f4" (fr σ45 "k") (fr σ45 "RAND"))) (pair (pair (lit "5G") (v σ45 "idSN")) (call "xor" (v σ45 "SqnNext") (call "f5" (fr σ45 "k") (fr σ45 "RAND"))))) (pair (lit "EAPAKA") (pair (fr σ45 "supi") (lit "K_ausf")))) := binaryCong m "KDF" eq151 eq154
  have eq156 : m.cls (v σ2 "RSC") = m.cls (v σ45 "RSC") := (eq100.symm.trans (eq99.trans (eq97.trans (eq96.symm.trans eq94))))
  have eq157 : m.cls (pair (fr σ2 "supi") (v σ2 "RSC")) = m.cls (pair (fr σ45 "supi") (v σ45 "RSC")) := binaryCong m "pair" eq152 eq156
  have eq158 : m.cls (R[30].conclusions[0].args[14].inst σ2) = m.cls (R[30].conclusions[0].args[14].inst σ45) := binaryCong m "KDF" eq155 eq157
  have eq159 : m.cls (R[30].conclusions[0].args[14].inst σ2) = m.cls (v σ1 "CP_PRUK") := Option.some.inj (col args2 14)
  have eq160 : m.cls (R[24].conclusions[0].args[16].inst σ193) = m.cls (v σ1 "CP_PRUK") := (eq50.trans (eq49.symm.trans (eq158.symm.trans eq159)))
  have eq161 : m.cls (call "KDF" (call "KDF" (pair (call "f3" (fr σ45 "k") (fr σ45 "RAND")) (call "f4" (fr σ45 "k") (fr σ45 "RAND"))) (pair (pair (lit "5G") (v σ45 "idSN")) (call "xor" (v σ45 "SqnNext") (call "f5" (fr σ45 "k") (fr σ45 "RAND"))))) (pair (lit "EAPAKA") (pair (fr σ45 "supi") (lit "K_ausf")))) = m.cls (call "KDF" (call "KDF" (pair (call "f3" (fr σ193 "k") (v σ193 "RAND")) (call "f4" (fr σ193 "k") (v σ193 "RAND"))) (pair (pair (lit "5G") (v σ193 "idSN")) (call "xor" (call "union" (v σ193 "SqnUE") (v σ193 "dif")) (call "f5" (fr σ193 "k") (v σ193 "RAND"))))) (pair (lit "EAPAKA") (pair (fr σ193 "supi") (lit "K_ausf")))) := (binaryFields m (name := "KDF") (by decide) eq51).1
  have eq162 : m.cls (call "KDF" (call "KDF" (pair (call "f3" (fr σ2 "k") (fr σ2 "RAND")) (call "f4" (fr σ2 "k") (fr σ2 "RAND"))) (pair (pair (lit "5G") (v σ2 "idSN")) (call "xor" (v σ2 "SqnNext") (call "f5" (fr σ2 "k") (fr σ2 "RAND"))))) (pair (lit "EAPAKA") (pair (fr σ2 "supi") (lit "K_ausf")))) = m.cls (call "KDF" (call "KDF" (pair (call "f3" (fr σ193 "k") (v σ193 "RAND")) (call "f4" (fr σ193 "k") (v σ193 "RAND"))) (pair (pair (lit "5G") (v σ193 "idSN")) (call "xor" (call "union" (v σ193 "SqnUE") (v σ193 "dif")) (call "f5" (fr σ193 "k") (v σ193 "RAND"))))) (pair (lit "EAPAKA") (pair (fr σ193 "supi") (lit "K_ausf")))) := (eq155.trans eq161)
  have eq163 : m.cls (v σ2 "RSC") = m.cls (fr σ193 "RSC") := (eq100.symm.trans (eq99.trans (eq97.trans (eq96.symm.trans (eq94.trans eq93)))))
  have eq164 : m.cls (fr σ2 "supi") = m.cls (fr σ193 "supi") := (eq81.symm.trans (eq80.trans (eq74.trans (eq60.symm.trans (eq54.trans eq53)))))
  have eq165 : m.cls (pair (v σ2 "RSC") (fr σ2 "supi")) = m.cls (pair (fr σ193 "RSC") (fr σ193 "supi")) := binaryCong m "pair" eq163 eq164
  have eq166 : m.cls (pair (lit "CP_PRUKID") (pair (v σ2 "RSC") (fr σ2 "supi"))) = m.cls (pair (lit "CP_PRUKID") (pair (fr σ193 "RSC") (fr σ193 "supi"))) := binaryCong m "pair" rfl eq165
  have eq167 : m.cls (R[30].conclusions[0].args[13].inst σ2) = m.cls (R[24].conclusions[0].args[17].inst σ193) := binaryCong m "KDF" eq162 eq166
  have eq168 : m.cls (R[30].conclusions[0].args[13].inst σ2) = m.cls (v σ1 "CP_PRUKID") := Option.some.inj (col args2 13)
  have eq169 : m.cls (R[24].conclusions[0].args[17].inst σ193) = m.cls (v σ1 "CP_PRUKID") := (eq167.symm.trans eq168)
  obtain ⟨ep,he,σ69,i69,lt69,f69,args69⟩ := Path.sessionTransmission valid clean f45 R[30].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateRequest2" (RelaySession.content R[30].premises[1] σ45) rfl
  change ep ∈ [(R[28],R[28].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,σ100,i100,lt100,f100,args100⟩ := Path.sessionTransmission valid clean f69 R[28].premises[1] (List.getElem_mem ..) rfl
    "relayauthresponse" (RelaySession.content R[28].premises[1] σ69) rfl
  change ep ∈ [(R[26],R[26].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,σ132,i132,lt132,f132,fact132⟩ := f100.origin valid R[26].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[23],R[23].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args132 := congrArg (fun f : GFact FV PV E => f.args) fact132
  obtain ⟨ep,he,σ159,i159,lt159,f159,args159⟩ := Path.sessionTransmission valid clean f132 R[23].premises[1] (List.getElem_mem ..) rfl
    "relay_auth_request" (RelaySession.content R[23].premises[1] σ132) rfl
  change ep ∈ [(R[22],R[22].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,σ176,i176,lt176,f176,args176⟩ := Path.sessionTransmission valid clean f159 R[22].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateResponse" (RelaySession.content R[22].premises[1] σ159) rfl
  change ep ∈ [(R[21],R[21].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,σ185,i185,lt185,f185,fact185⟩ := f176.origin valid R[21].premises[2] (List.getElem_mem ..)
  change ep ∈ [(R[7],R[7].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args185 := congrArg (fun f : GFact FV PV E => f.args) fact185
  obtain ⟨ep,he,σ184,i184,lt184,f184,args184⟩ := Path.sessionTransmission valid clean f176 R[21].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateRequest" (RelaySession.content R[21].premises[1] σ176) rfl
  change ep ∈ [(R[20],R[20].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,σ175,i175,lt175,f175,fact175⟩ := f159.origin valid R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args175 := congrArg (fun f : GFact FV PV E => f.args) fact175
  obtain ⟨ep,he,σ99,i99,lt99,f99,fact99⟩ := f69.origin valid R[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[22],R[22].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args99 := congrArg (fun f : GFact FV PV E => f.args) fact99
  obtain ⟨ep,he,σ130,i130,lt130,f130,fact130⟩ := f99.origin valid R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args130 := congrArg (fun f : GFact FV PV E => f.args) fact130
  have eq170 : m.cls (fr σ69 "cid") = m.cls (fr σ45 "cid") := Option.some.inj (col args69 0)
  have eq171 : m.cls (fr σ99 "cid") = m.cls (fr σ69 "cid") := Option.some.inj (col args99 7)
  have eq172 : m.cls (fr σ130 "cid") = m.cls (fr σ99 "cid") := Option.some.inj (col args130 7)
  have eq173 : m.cls (fr σ8 "cid") = m.cls (fr σ130 "cid") := (eq66.trans (eq67.trans (eq68.trans (eq69.trans (eq70.symm.trans (eq170.symm.trans (eq171.symm.trans eq172.symm)))))))
  have joined8_130 := f8.sameAllocation f130 valid (by decide +kernel) eq173 (List.getElem_mem (n := 1) (by change 1 < 4; decide)) (List.getElem_mem (n := 1) (by change 1 < 4; decide))
  have projection174 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[3]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined8_130
  change some (m.cls (v σ8 "transactionid")) = some (m.cls (v σ130 "transactionid")) at projection174
  have eq174 : m.cls (v σ8 "transactionid") = m.cls (v σ130 "transactionid") := Option.some.inj projection174
  have eq175 : m.cls (v σ130 "transactionid") = m.cls (v σ99 "transactionid") := Option.some.inj (col args130 0)
  have eq176 : m.cls (v σ99 "transactionid") = m.cls (v σ69 "transactionid") := Option.some.inj (col args99 0)
  have eq177 : m.cls (fr σ100 "transactionid") = m.cls (v σ69 "transactionid") := Option.some.inj (col args100 0)
  have eq178 : m.cls (fr σ132 "transactionid") = m.cls (fr σ100 "transactionid") := Option.some.inj (col args132 0)
  have eq179 : m.cls (v σ159 "transactionid") = m.cls (fr σ132 "transactionid") := Option.some.inj (col args159 0)
  have eq180 : m.cls (v σ175 "transactionid") = m.cls (v σ159 "transactionid") := Option.some.inj (col args175 0)
  have eq181 : m.cls (v σ8 "transactionid") = m.cls (v σ175 "transactionid") := (eq174.trans (eq175.trans (eq176.trans (eq177.symm.trans (eq178.symm.trans (eq179.symm.trans eq180.symm))))))
  have joined8_175 := HomeRequest.serving valid clean f8 f175 eq181
  have projection182 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[1]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined8_175
  change some (m.cls (fr σ8 "cid")) = some (m.cls (fr σ175 "cid")) at projection182
  have eq182 : m.cls (fr σ8 "cid") = m.cls (fr σ175 "cid") := Option.some.inj projection182
  have eq183 : m.cls (fr σ175 "cid") = m.cls (fr σ159 "cid") := Option.some.inj (col args175 7)
  have eq184 : m.cls (fr σ176 "cid") = m.cls (fr σ159 "cid") := Option.some.inj (col args176 0)
  have eq185 : m.cls (fr σ184 "cid") = m.cls (fr σ176 "cid") := Option.some.inj (col args184 0)
  have eq186 : m.cls (fr σ8 "cid") = m.cls (fr σ184 "cid") := (eq182.trans (eq183.trans (eq184.symm.trans eq185.symm)))
  have joined8_184 := f8.sameAllocation f184 valid (by decide +kernel) eq186 (List.getElem_mem (n := 1) (by change 1 < 4; decide)) (List.getElem_mem (n := 1) (by change 1 < 4; decide))
  have projection187 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[2]?) joined8_184
  change some (m.cls (fr σ8 "supi")) = some (m.cls (fr σ184 "supi")) at projection187
  have eq187 : m.cls (fr σ8 "supi") = m.cls (fr σ184 "supi") := Option.some.inj projection187
  have eq188 : m.cls (R[20].conclusions[1].args[3].inst σ184) = m.cls (R[21].premises[1].args[3].inst σ176) := Option.some.inj (col args184 3)
  have eq189 : m.cls (pair (pair (call "aenc" (pair (fr σ176 "supi") (fr σ176 "R")) (.app "pk" [(fr σ176 "sk_HN")])) (fr σ176 "idHN")) (pair (fr σ176 "RSC") (pair (v σ176 "Nonce1") (pair (pair (lit "5G") (v σ176 "idSN")) (fr σ176 "supi_relay"))))) = m.cls (pair (pair (call "aenc" (pair (fr σ184 "supi") (fr σ184 "R")) (v σ184 "pk_HN")) (fr σ184 "idHN")) (pair (v σ184 "RSC") (pair (v σ184 "Nonce1") (pair (v σ184 "SNID") (v σ184 "supi_relay"))))) := (AgreementEvents.parts m eq188.symm).2
  have eq190 : m.cls (pair (call "aenc" (pair (fr σ176 "supi") (fr σ176 "R")) (.app "pk" [(fr σ176 "sk_HN")])) (fr σ176 "idHN")) = m.cls (pair (call "aenc" (pair (fr σ184 "supi") (fr σ184 "R")) (v σ184 "pk_HN")) (fr σ184 "idHN")) := (AgreementEvents.parts m eq189).1
  have eq191 : m.cls (call "aenc" (pair (fr σ176 "supi") (fr σ176 "R")) (.app "pk" [(fr σ176 "sk_HN")])) = m.cls (call "aenc" (pair (fr σ184 "supi") (fr σ184 "R")) (v σ184 "pk_HN")) := (AgreementEvents.parts m eq190).1
  have eq192 : m.cls (pair (fr σ176 "supi") (fr σ176 "R")) = m.cls (pair (fr σ184 "supi") (fr σ184 "R")) := TamarinDyLean.free_application_argument Path.sessionSig (f := "aenc") (xs := [(pair (fr σ176 "supi") (fr σ176 "R")),(.app "pk" [(fr σ176 "sk_HN")])]) (ys := [(pair (fr σ184 "supi") (fr σ184 "R")),(v σ184 "pk_HN")]) (by decide +kernel) (by decide : T.sig.hasSym "aenc" 2 = true) (by decide : T.sig.hasSym "aenc" 2 = true) eq191 0 rfl rfl (T.built_term (by intro h; contradiction) f176.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel)) (T.built_term (by intro h; contradiction) f184.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel))
  have eq193 : m.cls (fr σ176 "supi") = m.cls (fr σ184 "supi") := (AgreementEvents.parts m eq192).1
  have eq194 : m.cls (fr σ185 "supi") = m.cls (fr σ176 "supi") := Option.some.inj (col args185 0)
  have eq195 : m.cls (fr σ9 "supi") = m.cls (fr σ185 "supi") := (eq86.trans (eq80.trans (eq187.trans (eq193.symm.trans eq194.symm))))
  have joined9_185 := f9.sameAllocation f185 valid (by decide +kernel) eq195 (List.getElem_mem (n := 0) (by change 0 < 5; decide)) (List.getElem_mem (n := 0) (by change 0 < 5; decide))
  have projection196 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[1]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined9_185
  change some (m.cls (fr σ9 "k")) = some (m.cls (fr σ185 "k")) at projection196
  have eq196 : m.cls (fr σ9 "k") = m.cls (fr σ185 "k") := Option.some.inj projection196
  have eq197 : m.cls (fr σ185 "k") = m.cls (fr σ176 "k") := Option.some.inj (col args185 2)
  have eq198 : m.cls (fr σ2 "k") = m.cls (fr σ176 "k") := (eq103.symm.trans (eq104.symm.trans (eq196.trans eq197)))
  have eq199 : m.cls (fr σ19 "cid") = m.cls (fr σ176 "cid") := (eq130.trans (eq129.trans (eq128.trans (eq7.symm.trans (eq6.symm.trans (eq182.trans (eq183.trans eq184.symm)))))))
  have joined19_176 := HomeRequest.request valid clean f19 f176 eq199
  have projection200 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[5]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined19_176
  change some (m.cls (fr σ19 "RAND")) = some (m.cls (fr σ176 "RAND")) at projection200
  have eq200 : m.cls (fr σ19 "RAND") = m.cls (fr σ176 "RAND") := Option.some.inj projection200
  have eq201 : m.cls (fr σ2 "RAND") = m.cls (fr σ176 "RAND") := (eq138.symm.trans (eq139.trans eq200))
  have eq202 : m.cls (call "f3" (fr σ2 "k") (fr σ2 "RAND")) = m.cls (call "f3" (fr σ176 "k") (fr σ176 "RAND")) := binaryCong m "f3" eq198 eq201
  have eq203 : m.cls (call "f4" (fr σ2 "k") (fr σ2 "RAND")) = m.cls (call "f4" (fr σ176 "k") (fr σ176 "RAND")) := binaryCong m "f4" eq198 eq201
  have eq204 : m.cls (pair (call "f3" (fr σ2 "k") (fr σ2 "RAND")) (call "f4" (fr σ2 "k") (fr σ2 "RAND"))) = m.cls (pair (call "f3" (fr σ176 "k") (fr σ176 "RAND")) (call "f4" (fr σ176 "k") (fr σ176 "RAND"))) := binaryCong m "pair" eq202 eq203
  have eq205 : m.cls (fr σ69 "idSN") = m.cls (v σ45 "idSN") := Option.some.inj (col args69 1)
  have eq206 : m.cls (fr σ100 "idSN") = m.cls (fr σ69 "idSN") := Option.some.inj (col args100 2)
  have eq207 : m.cls (fr σ132 "idSN") = m.cls (fr σ100 "idSN") := Option.some.inj (col args132 4)
  have eq208 : m.cls (fr σ159 "idSN") = m.cls (fr σ132 "idSN") := Option.some.inj (col args159 1)
  have eq209 : m.cls (v σ176 "idSN") = m.cls (fr σ159 "idSN") := Option.some.inj (col args176 2)
  have eq210 : m.cls (v σ2 "idSN") = m.cls (v σ176 "idSN") := (eq120.trans (eq121.symm.trans (eq122.symm.trans (eq123.symm.trans (eq124.symm.trans (eq125.symm.trans (eq205.symm.trans (eq206.symm.trans (eq207.symm.trans (eq208.symm.trans eq209.symm))))))))))
  have eq211 : m.cls (pair (lit "5G") (v σ2 "idSN")) = m.cls (pair (lit "5G") (v σ176 "idSN")) := binaryCong m "pair" rfl eq210
  have projection212 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[4]?.bind fun (f : GFact FV PV E) => f.args[2]?) joined19_176
  change some (m.cls (v σ19 "SqnHN")) = some (m.cls (v σ176 "SqnHN")) at projection212
  have eq212 : m.cls (v σ19 "SqnHN") = m.cls (v σ176 "SqnHN") := Option.some.inj projection212
  have eq213 : m.cls (v σ4 "SqnHN") = m.cls (v σ176 "SqnHN") := (eq132.trans eq212)
  have eq214 : m.cls (call "union" (v σ4 "SqnHN") (lit "1")) = m.cls (call "union" (v σ176 "SqnHN") (lit "1")) := binaryCong m "union" eq213 rfl
  have eq215 : m.cls (call "union" (v σ19 "SqnHN") (lit "1")) = m.cls (call "union" (v σ176 "SqnHN") (lit "1")) := (eq133.symm.trans eq214)
  have eq216 : m.cls (call "f5" (fr σ2 "k") (fr σ2 "RAND")) = m.cls (call "f5" (fr σ176 "k") (fr σ176 "RAND")) := binaryCong m "f5" eq198 eq201
  have eq217 : m.cls (call "f5" (fr σ19 "k") (fr σ19 "RAND")) = m.cls (call "f5" (fr σ176 "k") (fr σ176 "RAND")) := (eq141.symm.trans eq216)
  have eq218 : m.cls (call "xor" (call "union" (v σ19 "SqnHN") (lit "1")) (call "f5" (fr σ19 "k") (fr σ19 "RAND"))) = m.cls (call "xor" (call "union" (v σ176 "SqnHN") (lit "1")) (call "f5" (fr σ176 "k") (fr σ176 "RAND"))) := binaryCong m "xor" eq215 eq217
  have eq219 : m.cls (call "xor" (v σ2 "SqnNext") (call "f5" (fr σ2 "k") (fr σ2 "RAND"))) = m.cls (call "xor" (call "union" (v σ176 "SqnHN") (lit "1")) (call "f5" (fr σ176 "k") (fr σ176 "RAND"))) := (eq142.symm.trans eq218)
  have eq220 : m.cls (pair (pair (lit "5G") (v σ2 "idSN")) (call "xor" (v σ2 "SqnNext") (call "f5" (fr σ2 "k") (fr σ2 "RAND")))) = m.cls (pair (pair (lit "5G") (v σ176 "idSN")) (call "xor" (call "union" (v σ176 "SqnHN") (lit "1")) (call "f5" (fr σ176 "k") (fr σ176 "RAND")))) := binaryCong m "pair" eq211 eq219
  have eq221 : m.cls (call "KDF" (pair (call "f3" (fr σ2 "k") (fr σ2 "RAND")) (call "f4" (fr σ2 "k") (fr σ2 "RAND"))) (pair (pair (lit "5G") (v σ2 "idSN")) (call "xor" (v σ2 "SqnNext") (call "f5" (fr σ2 "k") (fr σ2 "RAND"))))) = m.cls (call "KDF" (pair (call "f3" (fr σ176 "k") (fr σ176 "RAND")) (call "f4" (fr σ176 "k") (fr σ176 "RAND"))) (pair (pair (lit "5G") (v σ176 "idSN")) (call "xor" (call "union" (v σ176 "SqnHN") (lit "1")) (call "f5" (fr σ176 "k") (fr σ176 "RAND"))))) := binaryCong m "KDF" eq204 eq220
  have eq222 : m.cls (call "KDF" (pair (call "f3" (fr σ45 "k") (fr σ45 "RAND")) (call "f4" (fr σ45 "k") (fr σ45 "RAND"))) (pair (pair (lit "5G") (v σ45 "idSN")) (call "xor" (v σ45 "SqnNext") (call "f5" (fr σ45 "k") (fr σ45 "RAND"))))) = m.cls (call "KDF" (pair (call "f3" (fr σ193 "k") (v σ193 "RAND")) (call "f4" (fr σ193 "k") (v σ193 "RAND"))) (pair (pair (lit "5G") (v σ193 "idSN")) (call "xor" (call "union" (v σ193 "SqnUE") (v σ193 "dif")) (call "f5" (fr σ193 "k") (v σ193 "RAND"))))) := (binaryFields m (name := "KDF") (by decide) eq161).1
  have eq223 : m.cls (call "KDF" (pair (call "f3" (fr σ176 "k") (fr σ176 "RAND")) (call "f4" (fr σ176 "k") (fr σ176 "RAND"))) (pair (pair (lit "5G") (v σ176 "idSN")) (call "xor" (call "union" (v σ176 "SqnHN") (lit "1")) (call "f5" (fr σ176 "k") (fr σ176 "RAND"))))) = m.cls (call "KDF" (pair (call "f3" (fr σ193 "k") (v σ193 "RAND")) (call "f4" (fr σ193 "k") (v σ193 "RAND"))) (pair (pair (lit "5G") (v σ193 "idSN")) (call "xor" (call "union" (v σ193 "SqnUE") (v σ193 "dif")) (call "f5" (fr σ193 "k") (v σ193 "RAND"))))) := (eq221.symm.trans (eq151.trans eq222))
  have eq224 : m.cls (pair (pair (lit "5G") (v σ176 "idSN")) (call "xor" (call "union" (v σ176 "SqnHN") (lit "1")) (call "f5" (fr σ176 "k") (fr σ176 "RAND")))) = m.cls (pair (pair (lit "5G") (v σ193 "idSN")) (call "xor" (call "union" (v σ193 "SqnUE") (v σ193 "dif")) (call "f5" (fr σ193 "k") (v σ193 "RAND")))) := (binaryFields m (name := "KDF") (by decide) eq223).2
  have eq225 : m.cls (pair (lit "5G") (v σ176 "idSN")) = m.cls (pair (lit "5G") (v σ193 "idSN")) := (AgreementEvents.parts m eq224).1
  have eq226 : m.cls (v σ176 "idSN") = m.cls (v σ193 "idSN") := (AgreementEvents.parts m eq225).2
  have eq227 : m.cls (v σ193 "idSN") = m.cls (v σ1 "idSN") := (eq226.symm.trans (eq209.trans (eq208.trans (eq207.trans (eq206.trans (eq205.trans (eq125.trans (eq124.trans (eq123.trans (eq122.trans eq121))))))))))
  exact ⟨i193,σ193,by omega,f193,eq83,eq92,eq102,eq83,eq160,eq169,eq227⟩

end CP_5G_Prose_authentication_protocol.HomeHandsetLink
