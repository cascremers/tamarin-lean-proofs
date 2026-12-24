import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.RelayCompletion
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.CommandAuthentication
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.IdentifierAuthentication
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.AccessSuccess
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.HomeRequest

namespace UP_5G_Prose_authentication_protocol.HomeHandsetLink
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
  peer : m.cls (fr τ "idHN") = m.cls (fr σ "idHN")
  UP_PRUK : m.cls (R[24].conclusions[0].args[16].inst τ) = m.cls (v σ "UP_PRUK")
  UP_PRUKID : m.cls (v τ "UP_PRUKID") = m.cls (v σ "UP_PRUKID")
  PLMNID : m.cls (fr τ "PLMNID") = m.cls (fr σ "PLMNID")

/-- Recover the peer firing and its matching event data. -/
theorem origin {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i1 σ1} (f1 : Execution.Fired T ex i1 R[28] σ1) (clean : NoChannelLeak m ex)
    (hidden : QuietHome m ex (m.cls (fr σ1 "idHN"))) :
    ∃ j τ, j < i1 ∧ Execution.Fired T ex j R[24] τ ∧ Fields τ σ1 := by
  obtain ⟨i3,σ3,lt3,f3,args3⟩ := AccessSuccess.home valid clean f1
  obtain ⟨i8,σ8,lt8,f8,args8⟩ := AccessSuccess.serving valid clean f3
  obtain ⟨ep,he,σ13,i13,lt13,f13,fact13⟩ := f8.origin valid R[25].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[23],R[23].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args13 := congrArg (fun f : GFact FV PV E => f.args) fact13
  have eq1 : m.cls (v σ13 "idHN") = m.cls (v σ8 "idHN") := Option.some.inj (col args13 5)
  obtain ⟨ep,he,σ20,i20,lt20,f20,fact20⟩ := f13.origin valid R[23].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[19],R[19].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args20 := congrArg (fun f : GFact FV PV E => f.args) fact20
  have eq2 : m.cls (fr σ20 "idHN") = m.cls (v σ13 "idHN") := Option.some.inj (col args20 5)
  obtain ⟨ep,he,σ2,i2,lt2,f2,fact2⟩ := f1.origin valid R[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[21],R[21].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  obtain ⟨ep,he,σ4,i4,lt4,f4,args4⟩ := Path.sessionTransmission valid clean f2 R[21].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateRequest" (RelaySession.content R[21].premises[1] σ2) rfl
  change ep ∈ [(R[20],R[20].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,σ10,i10,lt10,f10,args10⟩ := Path.sessionTransmission valid clean f4 R[20].premises[3] (List.getElem_mem ..) rfl
    "relaykeyrequest" (RelaySession.content R[20].premises[3] σ4) rfl
  change ep ∈ [(R[19],R[19].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq3 : m.cls (fr σ10 "transactionid") = m.cls (v σ4 "transactionid") := Option.some.inj (col args10 0)
  obtain ⟨ep,he,σ7,i7,lt7,f7,fact7⟩ := f3.origin valid R[27].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[22],R[22].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args7 := congrArg (fun f : GFact FV PV E => f.args) fact7
  obtain ⟨ep,he,σ11,i11,lt11,f11,fact11⟩ := f7.origin valid R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args11 := congrArg (fun f : GFact FV PV E => f.args) fact11
  have eq4 : m.cls (fr σ4 "cid") = m.cls (fr σ2 "cid") := Option.some.inj (col args4 0)
  have eq5 : m.cls (fr σ2 "cid") = m.cls (fr σ1 "cid") := Option.some.inj (col args2 11)
  have eq6 : m.cls (fr σ3 "cid") = m.cls (fr σ1 "cid") := Option.some.inj (col args3 0)
  have eq7 : m.cls (fr σ7 "cid") = m.cls (fr σ3 "cid") := Option.some.inj (col args7 9)
  have eq8 : m.cls (fr σ11 "cid") = m.cls (fr σ7 "cid") := Option.some.inj (col args11 9)
  have eq9 : m.cls (fr σ4 "cid") = m.cls (fr σ11 "cid") := (eq4.trans (eq5.trans (eq6.symm.trans (eq7.symm.trans eq8.symm))))
  have joined4_11 := f4.sameAllocation f11 valid (by decide +kernel) eq9 (List.getElem_mem (n := 1) (by change 1 < 4; decide)) (List.getElem_mem (n := 1) (by change 1 < 4; decide))
  have projection10 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[3]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined4_11
  change some (m.cls (v σ4 "transactionid")) = some (m.cls (v σ11 "transactionid")) at projection10
  have eq10 : m.cls (v σ4 "transactionid") = m.cls (v σ11 "transactionid") := Option.some.inj projection10
  have eq11 : m.cls (v σ11 "transactionid") = m.cls (v σ7 "transactionid") := Option.some.inj (col args11 0)
  have eq12 : m.cls (v σ7 "transactionid") = m.cls (v σ3 "transactionid") := Option.some.inj (col args7 0)
  have eq13 : m.cls (fr σ8 "transactionid") = m.cls (v σ3 "transactionid") := Option.some.inj (col args8 0)
  have eq14 : m.cls (fr σ13 "transactionid") = m.cls (fr σ8 "transactionid") := Option.some.inj (col args13 0)
  have eq15 : m.cls (fr σ20 "transactionid") = m.cls (fr σ13 "transactionid") := Option.some.inj (col args20 0)
  have eq16 : m.cls (fr σ10 "transactionid") = m.cls (fr σ20 "transactionid") := (eq3.trans (eq10.trans (eq11.trans (eq12.trans (eq13.symm.trans (eq14.symm.trans eq15.symm))))))
  have joined10_20 := f10.sameAllocation f20 valid (by decide +kernel) eq16 (List.getElem_mem (n := 0) (by change 0 < 5; decide)) (List.getElem_mem (n := 0) (by change 0 < 5; decide))
  have projection17 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[5]?) joined10_20
  change some (m.cls (fr σ10 "idHN")) = some (m.cls (fr σ20 "idHN")) at projection17
  have eq17 : m.cls (fr σ10 "idHN") = m.cls (fr σ20 "idHN") := Option.some.inj projection17
  have eq18 : m.cls (R[19].conclusions[1].args[3].inst σ10) = m.cls (R[20].premises[3].args[3].inst σ4) := Option.some.inj (col args10 3)
  have eq19 : m.cls (pair (v σ4 "transactionid") (pair (pair (call "aenc" (pair (fr σ4 "supi") (fr σ4 "R")) (v σ4 "pk_HN")) (v σ4 "idHN")) (pair (v σ4 "RSC") (pair (v σ4 "Nonce1") (fr σ4 "PLMNID"))))) = m.cls (pair (fr σ10 "transactionid") (pair (pair (call "aenc" (pair (fr σ10 "supi") (fr σ10 "R")) (v σ10 "pk_HN")) (fr σ10 "idHN")) (pair (fr σ10 "RSC") (pair (v σ10 "Nonce1") (fr σ10 "PLMNID"))))) := (AgreementEvents.parts m eq18.symm).2
  have eq20 : m.cls (pair (pair (call "aenc" (pair (fr σ4 "supi") (fr σ4 "R")) (v σ4 "pk_HN")) (v σ4 "idHN")) (pair (v σ4 "RSC") (pair (v σ4 "Nonce1") (fr σ4 "PLMNID")))) = m.cls (pair (pair (call "aenc" (pair (fr σ10 "supi") (fr σ10 "R")) (v σ10 "pk_HN")) (fr σ10 "idHN")) (pair (fr σ10 "RSC") (pair (v σ10 "Nonce1") (fr σ10 "PLMNID")))) := (AgreementEvents.parts m eq19).2
  have eq21 : m.cls (pair (call "aenc" (pair (fr σ4 "supi") (fr σ4 "R")) (v σ4 "pk_HN")) (v σ4 "idHN")) = m.cls (pair (call "aenc" (pair (fr σ10 "supi") (fr σ10 "R")) (v σ10 "pk_HN")) (fr σ10 "idHN")) := (AgreementEvents.parts m eq20).1
  have eq22 : m.cls (v σ4 "idHN") = m.cls (fr σ10 "idHN") := (AgreementEvents.parts m eq21).2
  have eq23 : m.cls (v σ4 "idHN") = m.cls (fr σ2 "idHN") := Option.some.inj (col args4 2)
  have eq24 : m.cls (fr σ2 "idHN") = m.cls (fr σ1 "idHN") := Option.some.inj (col args2 0)
  have eq25 : m.cls (v σ8 "idHN") = m.cls (fr σ1 "idHN") := (eq1.symm.trans (eq2.symm.trans (eq17.symm.trans (eq22.symm.trans (eq23.trans eq24)))))
  have hidden38 : QuietHome m ex (m.cls (v σ8 "idHN")) := by rw [eq25]; exact hidden
  obtain ⟨i38,σ38,lt38,f38,args38⟩ := RelayCompletion.handset valid f8 clean hidden38
  obtain ⟨ep,he,σ21,i21,lt21,f21,args21⟩ := Path.sessionTransmission valid clean f13 R[23].premises[2] (List.getElem_mem ..) rfl
    "relay_auth_request" (RelaySession.content R[23].premises[2] σ13) rfl
  change ep ∈ [(R[22],R[22].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,σ27,i27,lt27,f27,args27⟩ := Path.sessionTransmission valid clean f21 R[22].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateResponse" (RelaySession.content R[22].premises[1] σ21) rfl
  change ep ∈ [(R[21],R[21].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq26 : m.cls (R[21].conclusions[2].args[3].inst σ27) = m.cls (R[22].premises[1].args[3].inst σ21) := Option.some.inj (col args27 3)
  have eq27 : m.cls (R[21].actions[1].args[0].inst σ27) = m.cls (R[22].actions[0].args[0].inst σ21) := (AgreementEvents.parts m eq26).2
  have eq28 : m.cls (R[22].conclusions[1].args[3].inst σ21) = m.cls (R[23].premises[2].args[3].inst σ13) := Option.some.inj (col args21 3)
  have eq29 : m.cls (pair (v σ13 "K_NRp") (pair (fr σ13 "Nonce2") (pair (v σ13 "UP_PRUKID") (pair (v σ13 "RAND") (pair (v σ13 "AUTN") (pair (v σ13 "P_TID") (v σ13 "GPI_MAC"))))))) = m.cls (R[22].actions[0].args[0].inst σ21) := (AgreementEvents.parts m eq28.symm).2
  have eq30 : m.cls (R[21].actions[1].args[0].inst σ27) = m.cls (pair (v σ13 "K_NRp") (pair (fr σ13 "Nonce2") (pair (v σ13 "UP_PRUKID") (pair (v σ13 "RAND") (pair (v σ13 "AUTN") (pair (v σ13 "P_TID") (v σ13 "GPI_MAC"))))))) := (eq27.trans eq29.symm)
  have eq31 : m.cls (R[21].actions[7].args[2].inst σ27) = m.cls (v σ13 "K_NRp") := (AgreementEvents.parts m eq30).1
  have eq32 : m.cls (R[24].conclusions[0].args[22].inst σ38) = m.cls (v σ8 "K_relay_int") := Option.some.inj (col args38 0)
  have eq33 : m.cls (R[23].conclusions[0].args[19].inst σ13) = m.cls (v σ8 "K_relay_int") := Option.some.inj (col args13 19)
  have eq34 : m.cls (R[24].conclusions[0].args[22].inst σ38) = m.cls (R[23].conclusions[0].args[19].inst σ13) := (eq32.trans eq33.symm)
  have eq35 : m.cls (R[24].conclusions[0].args[20].inst σ38) = m.cls (call "KDF" (v σ13 "K_NRp") (pair (v σ13 "Nonce1") (fr σ13 "Nonce2"))) := (binaryFields m (name := "KDF") (by decide) eq34).1
  have eq36 : m.cls (R[24].conclusions[0].args[18].inst σ38) = m.cls (v σ13 "K_NRp") := (binaryFields m (name := "KDF") (by decide) eq35).1
  have eq37 : m.cls (R[21].actions[7].args[2].inst σ27) = m.cls (R[24].conclusions[0].args[18].inst σ38) := (eq31.trans eq36.symm)
  have eq38 : m.cls (R[21].actions[3].args[2].inst σ27) = m.cls (R[24].conclusions[0].args[16].inst σ38) := (binaryFields m (name := "KDF") (by decide) eq37).1
  have eq39 : m.cls (pair (fr σ27 "RAND") (pair (fr σ27 "supi") (fr σ27 "idHN"))) = m.cls (pair (v σ38 "RAND") (pair (fr σ38 "supi") (fr σ38 "idHN"))) := (binaryFields m (name := "KDF") (by decide) eq38).2
  have eq40 : m.cls (pair (fr σ27 "supi") (fr σ27 "idHN")) = m.cls (pair (fr σ38 "supi") (fr σ38 "idHN")) := (AgreementEvents.parts m eq39).2
  have eq41 : m.cls (fr σ27 "supi") = m.cls (fr σ38 "supi") := (AgreementEvents.parts m eq40).1
  obtain ⟨ep,he,σ31,i31,lt31,f31,args31⟩ := Path.sessionTransmission valid clean f27 R[21].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateRequest" (RelaySession.content R[21].premises[1] σ27) rfl
  change ep ∈ [(R[20],R[20].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq42 : m.cls (R[20].conclusions[1].args[3].inst σ31) = m.cls (R[21].premises[1].args[3].inst σ27) := Option.some.inj (col args31 3)
  have eq43 : m.cls (pair (pair (call "aenc" (pair (fr σ27 "supi") (fr σ27 "R")) (.app "pk" [(fr σ27 "sk_HN")])) (fr σ27 "idHN")) (pair (fr σ27 "RSC") (pair (v σ27 "Nonce1") (pair (fr σ27 "supi_relay") (fr σ27 "PLMNID"))))) = m.cls (pair (pair (call "aenc" (pair (fr σ31 "supi") (fr σ31 "R")) (v σ31 "pk_HN")) (v σ31 "idHN")) (pair (v σ31 "RSC") (pair (v σ31 "Nonce1") (pair (v σ31 "supi_relay") (fr σ31 "PLMNID"))))) := (AgreementEvents.parts m eq42.symm).2
  have eq44 : m.cls (pair (call "aenc" (pair (fr σ27 "supi") (fr σ27 "R")) (.app "pk" [(fr σ27 "sk_HN")])) (fr σ27 "idHN")) = m.cls (pair (call "aenc" (pair (fr σ31 "supi") (fr σ31 "R")) (v σ31 "pk_HN")) (v σ31 "idHN")) := (AgreementEvents.parts m eq43).1
  have eq45 : m.cls (call "aenc" (pair (fr σ27 "supi") (fr σ27 "R")) (.app "pk" [(fr σ27 "sk_HN")])) = m.cls (call "aenc" (pair (fr σ31 "supi") (fr σ31 "R")) (v σ31 "pk_HN")) := (AgreementEvents.parts m eq44).1
  have eq46 : m.cls (pair (fr σ27 "supi") (fr σ27 "R")) = m.cls (pair (fr σ31 "supi") (fr σ31 "R")) := TamarinDyLean.free_application_argument Path.sessionSig (f := "aenc") (xs := [(pair (fr σ27 "supi") (fr σ27 "R")),(.app "pk" [(fr σ27 "sk_HN")])]) (ys := [(pair (fr σ31 "supi") (fr σ31 "R")),(v σ31 "pk_HN")]) (by decide +kernel) (by decide : T.sig.hasSym "aenc" 2 = true) (by decide : T.sig.hasSym "aenc" 2 = true) eq45 0 rfl rfl (T.built_term (by intro h; contradiction) f27.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel)) (T.built_term (by intro h; contradiction) f31.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel))
  have eq47 : m.cls (fr σ27 "supi") = m.cls (fr σ31 "supi") := (AgreementEvents.parts m eq46).1
  obtain ⟨ep,he,σ26,i26,lt26,f26,fact26⟩ := f21.origin valid R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args26 := congrArg (fun f : GFact FV PV E => f.args) fact26
  have eq48 : m.cls (v σ21 "transactionid") = m.cls (fr σ13 "transactionid") := Option.some.inj (col args21 0)
  have eq49 : m.cls (v σ26 "transactionid") = m.cls (v σ21 "transactionid") := Option.some.inj (col args26 0)
  have eq50 : m.cls (v σ4 "transactionid") = m.cls (v σ26 "transactionid") := (eq10.trans (eq11.trans (eq12.trans (eq13.symm.trans (eq14.symm.trans (eq48.symm.trans eq49.symm))))))
  have joined4_26 := HomeRequest.serving valid clean f4 f26 eq50
  have projection51 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[1]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined4_26
  change some (m.cls (fr σ4 "cid")) = some (m.cls (fr σ26 "cid")) at projection51
  have eq51 : m.cls (fr σ4 "cid") = m.cls (fr σ26 "cid") := Option.some.inj projection51
  have eq52 : m.cls (fr σ26 "cid") = m.cls (fr σ21 "cid") := Option.some.inj (col args26 9)
  have eq53 : m.cls (fr σ27 "cid") = m.cls (fr σ21 "cid") := Option.some.inj (col args27 0)
  have eq54 : m.cls (fr σ31 "cid") = m.cls (fr σ27 "cid") := Option.some.inj (col args31 0)
  have eq55 : m.cls (fr σ4 "cid") = m.cls (fr σ31 "cid") := (eq51.trans (eq52.trans (eq53.symm.trans eq54.symm)))
  have joined4_31 := f4.sameAllocation f31 valid (by decide +kernel) eq55 (List.getElem_mem (n := 1) (by change 1 < 4; decide)) (List.getElem_mem (n := 1) (by change 1 < 4; decide))
  have projection56 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[3]?) joined4_31
  change some (m.cls (fr σ4 "supi")) = some (m.cls (fr σ31 "supi")) at projection56
  have eq56 : m.cls (fr σ4 "supi") = m.cls (fr σ31 "supi") := Option.some.inj projection56
  have eq57 : m.cls (R[20].conclusions[1].args[3].inst σ4) = m.cls (R[21].premises[1].args[3].inst σ2) := Option.some.inj (col args4 3)
  have eq58 : m.cls (pair (pair (call "aenc" (pair (fr σ2 "supi") (fr σ2 "R")) (.app "pk" [(fr σ2 "sk_HN")])) (fr σ2 "idHN")) (pair (fr σ2 "RSC") (pair (v σ2 "Nonce1") (pair (fr σ2 "supi_relay") (fr σ2 "PLMNID"))))) = m.cls (pair (pair (call "aenc" (pair (fr σ4 "supi") (fr σ4 "R")) (v σ4 "pk_HN")) (v σ4 "idHN")) (pair (v σ4 "RSC") (pair (v σ4 "Nonce1") (pair (v σ4 "supi_relay") (fr σ4 "PLMNID"))))) := (AgreementEvents.parts m eq57.symm).2
  have eq59 : m.cls (pair (call "aenc" (pair (fr σ2 "supi") (fr σ2 "R")) (.app "pk" [(fr σ2 "sk_HN")])) (fr σ2 "idHN")) = m.cls (pair (call "aenc" (pair (fr σ4 "supi") (fr σ4 "R")) (v σ4 "pk_HN")) (v σ4 "idHN")) := (AgreementEvents.parts m eq58).1
  have eq60 : m.cls (call "aenc" (pair (fr σ2 "supi") (fr σ2 "R")) (.app "pk" [(fr σ2 "sk_HN")])) = m.cls (call "aenc" (pair (fr σ4 "supi") (fr σ4 "R")) (v σ4 "pk_HN")) := (AgreementEvents.parts m eq59).1
  have eq61 : m.cls (pair (fr σ2 "supi") (fr σ2 "R")) = m.cls (pair (fr σ4 "supi") (fr σ4 "R")) := TamarinDyLean.free_application_argument Path.sessionSig (f := "aenc") (xs := [(pair (fr σ2 "supi") (fr σ2 "R")),(.app "pk" [(fr σ2 "sk_HN")])]) (ys := [(pair (fr σ4 "supi") (fr σ4 "R")),(v σ4 "pk_HN")]) (by decide +kernel) (by decide : T.sig.hasSym "aenc" 2 = true) (by decide : T.sig.hasSym "aenc" 2 = true) eq60 0 rfl rfl (T.built_term (by intro h; contradiction) f2.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel)) (T.built_term (by intro h; contradiction) f4.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel))
  have eq62 : m.cls (fr σ2 "supi") = m.cls (fr σ4 "supi") := (AgreementEvents.parts m eq61).1
  have eq63 : m.cls (fr σ2 "supi") = m.cls (fr σ1 "supi") := Option.some.inj (col args2 2)
  have eq64 : m.cls (fr σ38 "supi") = m.cls (fr σ1 "supi") := (eq41.symm.trans (eq47.trans (eq56.symm.trans (eq62.symm.trans eq63))))
  have eq65 : m.cls (fr σ27 "idHN") = m.cls (fr σ38 "idHN") := (AgreementEvents.parts m eq40).2
  have eq66 : m.cls (fr σ27 "idHN") = m.cls (v σ21 "idHN") := Option.some.inj (col args27 1)
  have eq67 : m.cls (v σ26 "idHN") = m.cls (v σ21 "idHN") := Option.some.inj (col args26 6)
  have projection68 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[6]?) joined4_26
  change some (m.cls (v σ4 "idHN")) = some (m.cls (v σ26 "idHN")) at projection68
  have eq68 : m.cls (v σ4 "idHN") = m.cls (v σ26 "idHN") := Option.some.inj projection68
  have eq69 : m.cls (fr σ38 "idHN") = m.cls (fr σ1 "idHN") := (eq65.symm.trans (eq66.trans (eq67.symm.trans (eq68.symm.trans (eq23.trans eq24)))))
  obtain ⟨ep,he,σ5,i5,lt5,f5,fact5⟩ := f2.origin valid R[21].premises[2] (List.getElem_mem ..)
  change ep ∈ [(R[7],R[7].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args5 := congrArg (fun f : GFact FV PV E => f.args) fact5
  have eq70 : m.cls (fr σ5 "k") = m.cls (fr σ2 "k") := Option.some.inj (col args5 2)
  obtain ⟨ep,he,σ32,i32,lt32,f32,fact32⟩ := f27.origin valid R[21].premises[2] (List.getElem_mem ..)
  change ep ∈ [(R[7],R[7].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args32 := congrArg (fun f : GFact FV PV E => f.args) fact32
  have eq71 : m.cls (fr σ5 "supi") = m.cls (fr σ2 "supi") := Option.some.inj (col args5 0)
  have eq72 : m.cls (fr σ32 "supi") = m.cls (fr σ27 "supi") := Option.some.inj (col args32 0)
  have eq73 : m.cls (fr σ5 "supi") = m.cls (fr σ32 "supi") := (eq71.trans (eq62.trans (eq56.trans (eq47.symm.trans eq72.symm))))
  have joined5_32 := f5.sameAllocation f32 valid (by decide +kernel) eq73 (List.getElem_mem (n := 0) (by change 0 < 5; decide)) (List.getElem_mem (n := 0) (by change 0 < 5; decide))
  have projection74 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[1]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined5_32
  change some (m.cls (fr σ5 "k")) = some (m.cls (fr σ32 "k")) at projection74
  have eq74 : m.cls (fr σ5 "k") = m.cls (fr σ32 "k") := Option.some.inj projection74
  have eq75 : m.cls (fr σ32 "k") = m.cls (fr σ27 "k") := Option.some.inj (col args32 2)
  have eq76 : m.cls (fr σ2 "k") = m.cls (fr σ27 "k") := (eq70.symm.trans (eq74.trans eq75))
  obtain ⟨ep,he,σ12,i12,lt12,f12,args12⟩ := Path.sessionTransmission valid clean f7 R[22].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateResponse" (RelaySession.content R[22].premises[1] σ7) rfl
  change ep ∈ [(R[21],R[21].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq77 : m.cls (fr σ12 "cid") = m.cls (fr σ7 "cid") := Option.some.inj (col args12 0)
  have eq78 : m.cls (fr σ2 "cid") = m.cls (fr σ12 "cid") := (eq5.trans (eq6.symm.trans (eq7.symm.trans eq77.symm)))
  have joined2_12 := HomeRequest.request valid clean f2 f12 eq78
  have projection79 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[5]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined2_12
  change some (m.cls (fr σ2 "RAND")) = some (m.cls (fr σ12 "RAND")) at projection79
  have eq79 : m.cls (fr σ2 "RAND") = m.cls (fr σ12 "RAND") := Option.some.inj projection79
  have eq80 : m.cls (fr σ12 "cid") = m.cls (fr σ27 "cid") := (eq77.trans (eq7.trans (eq6.trans (eq5.symm.trans (eq4.symm.trans (eq51.trans (eq52.trans eq53.symm)))))))
  have joined12_27 := HomeRequest.request valid clean f12 f27 eq80
  have projection81 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[5]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined12_27
  change some (m.cls (fr σ12 "RAND")) = some (m.cls (fr σ27 "RAND")) at projection81
  have eq81 : m.cls (fr σ12 "RAND") = m.cls (fr σ27 "RAND") := Option.some.inj projection81
  have eq82 : m.cls (fr σ2 "RAND") = m.cls (fr σ27 "RAND") := (eq79.trans eq81)
  have eq83 : m.cls (call "f3" (fr σ2 "k") (fr σ2 "RAND")) = m.cls (call "f3" (fr σ27 "k") (fr σ27 "RAND")) := binaryCong m "f3" eq76 eq82
  have eq84 : m.cls (call "f4" (fr σ2 "k") (fr σ2 "RAND")) = m.cls (call "f4" (fr σ27 "k") (fr σ27 "RAND")) := binaryCong m "f4" eq76 eq82
  have eq85 : m.cls (pair (call "f3" (fr σ2 "k") (fr σ2 "RAND")) (call "f4" (fr σ2 "k") (fr σ2 "RAND"))) = m.cls (pair (call "f3" (fr σ27 "k") (fr σ27 "RAND")) (call "f4" (fr σ27 "k") (fr σ27 "RAND"))) := binaryCong m "pair" eq83 eq84
  have eq86 : m.cls (fr σ2 "supi") = m.cls (fr σ27 "supi") := (eq62.trans (eq56.trans eq47.symm))
  have eq87 : m.cls (fr σ2 "idHN") = m.cls (fr σ27 "idHN") := (eq23.symm.trans (eq68.trans (eq67.trans eq66.symm)))
  have eq88 : m.cls (pair (fr σ2 "supi") (fr σ2 "idHN")) = m.cls (pair (fr σ27 "supi") (fr σ27 "idHN")) := binaryCong m "pair" eq86 eq87
  have eq89 : m.cls (pair (fr σ2 "RAND") (pair (fr σ2 "supi") (fr σ2 "idHN"))) = m.cls (pair (fr σ27 "RAND") (pair (fr σ27 "supi") (fr σ27 "idHN"))) := binaryCong m "pair" eq82 eq88
  have eq90 : m.cls (R[21].actions[3].args[2].inst σ2) = m.cls (R[21].actions[3].args[2].inst σ27) := binaryCong m "KDF" eq85 eq89
  have eq91 : m.cls (R[21].actions[3].args[2].inst σ2) = m.cls (v σ1 "UP_PRUK") := Option.some.inj (col args2 14)
  have eq92 : m.cls (R[24].conclusions[0].args[16].inst σ38) = m.cls (v σ1 "UP_PRUK") := (eq38.symm.trans (eq90.symm.trans eq91))
  have hidden42 : QuietHome m ex (m.cls (fr σ38 "idHN")) := by rw [eq69]; exact hidden
  obtain ⟨i42,σ42,lt42,f42,args42⟩ := CommandAuthentication.sender valid f38 clean hidden42
  have eq93 : m.cls (pair (fr σ42 "CP_Se_Po") (pair (fr σ42 "User_info_relay") (pair (fr σ42 "PLMNID") (pair (fr σ42 "Nonce2") (pair (fr σ42 "SeCap") (pair (fr σ42 "LSB_KsessID") (pair (v σ42 "RAND") (pair (v σ42 "AUTN") (pair (v σ42 "P_TID") (v σ42 "GPI_MAC")))))))))) = m.cls (pair (fr σ38 "CP_Se_Po") (pair (fr σ38 "User_info_relay") (pair (fr σ38 "PLMNID") (pair (fr σ38 "Nonce2") (pair (fr σ38 "SeCap") (pair (fr σ38 "LSB_KsessID") (pair (v σ38 "RAND") (pair (pair (call "xor" (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (call "f5" (fr σ38 "k") (v σ38 "RAND"))) (call "f1" (fr σ38 "k") (pair (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (v σ38 "RAND")))) (pair (call "senc" (v σ38 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_integrity")))) (pair (v σ38 "RAND") (pair (pair (call "xor" (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (call "f5" (fr σ38 "k") (v σ38 "RAND"))) (call "f1" (fr σ38 "k") (pair (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (v σ38 "RAND")))) (call "senc" (v σ38 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_confidentiality"))))))))))))))))) := Option.some.inj (col args42 1)
  have eq94 : m.cls (pair (fr σ38 "User_info_relay") (pair (fr σ38 "PLMNID") (pair (fr σ38 "Nonce2") (pair (fr σ38 "SeCap") (pair (fr σ38 "LSB_KsessID") (pair (v σ38 "RAND") (pair (pair (call "xor" (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (call "f5" (fr σ38 "k") (v σ38 "RAND"))) (call "f1" (fr σ38 "k") (pair (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (v σ38 "RAND")))) (pair (call "senc" (v σ38 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_integrity")))) (pair (v σ38 "RAND") (pair (pair (call "xor" (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (call "f5" (fr σ38 "k") (v σ38 "RAND"))) (call "f1" (fr σ38 "k") (pair (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (v σ38 "RAND")))) (call "senc" (v σ38 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_confidentiality")))))))))))))))) = m.cls (pair (fr σ42 "User_info_relay") (pair (fr σ42 "PLMNID") (pair (fr σ42 "Nonce2") (pair (fr σ42 "SeCap") (pair (fr σ42 "LSB_KsessID") (pair (v σ42 "RAND") (pair (v σ42 "AUTN") (pair (v σ42 "P_TID") (v σ42 "GPI_MAC"))))))))) := (AgreementEvents.parts m eq93.symm).2
  have eq95 : m.cls (pair (fr σ38 "PLMNID") (pair (fr σ38 "Nonce2") (pair (fr σ38 "SeCap") (pair (fr σ38 "LSB_KsessID") (pair (v σ38 "RAND") (pair (pair (call "xor" (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (call "f5" (fr σ38 "k") (v σ38 "RAND"))) (call "f1" (fr σ38 "k") (pair (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (v σ38 "RAND")))) (pair (call "senc" (v σ38 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_integrity")))) (pair (v σ38 "RAND") (pair (pair (call "xor" (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (call "f5" (fr σ38 "k") (v σ38 "RAND"))) (call "f1" (fr σ38 "k") (pair (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (v σ38 "RAND")))) (call "senc" (v σ38 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_confidentiality"))))))))))))))) = m.cls (pair (fr σ42 "PLMNID") (pair (fr σ42 "Nonce2") (pair (fr σ42 "SeCap") (pair (fr σ42 "LSB_KsessID") (pair (v σ42 "RAND") (pair (v σ42 "AUTN") (pair (v σ42 "P_TID") (v σ42 "GPI_MAC")))))))) := (AgreementEvents.parts m eq94).2
  have eq96 : m.cls (pair (fr σ38 "Nonce2") (pair (fr σ38 "SeCap") (pair (fr σ38 "LSB_KsessID") (pair (v σ38 "RAND") (pair (pair (call "xor" (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (call "f5" (fr σ38 "k") (v σ38 "RAND"))) (call "f1" (fr σ38 "k") (pair (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (v σ38 "RAND")))) (pair (call "senc" (v σ38 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_integrity")))) (pair (v σ38 "RAND") (pair (pair (call "xor" (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (call "f5" (fr σ38 "k") (v σ38 "RAND"))) (call "f1" (fr σ38 "k") (pair (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (v σ38 "RAND")))) (call "senc" (v σ38 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_confidentiality")))))))))))))) = m.cls (pair (fr σ42 "Nonce2") (pair (fr σ42 "SeCap") (pair (fr σ42 "LSB_KsessID") (pair (v σ42 "RAND") (pair (v σ42 "AUTN") (pair (v σ42 "P_TID") (v σ42 "GPI_MAC"))))))) := (AgreementEvents.parts m eq95).2
  have eq97 : m.cls (pair (fr σ38 "SeCap") (pair (fr σ38 "LSB_KsessID") (pair (v σ38 "RAND") (pair (pair (call "xor" (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (call "f5" (fr σ38 "k") (v σ38 "RAND"))) (call "f1" (fr σ38 "k") (pair (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (v σ38 "RAND")))) (pair (call "senc" (v σ38 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_integrity")))) (pair (v σ38 "RAND") (pair (pair (call "xor" (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (call "f5" (fr σ38 "k") (v σ38 "RAND"))) (call "f1" (fr σ38 "k") (pair (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (v σ38 "RAND")))) (call "senc" (v σ38 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_confidentiality"))))))))))))) = m.cls (pair (fr σ42 "SeCap") (pair (fr σ42 "LSB_KsessID") (pair (v σ42 "RAND") (pair (v σ42 "AUTN") (pair (v σ42 "P_TID") (v σ42 "GPI_MAC")))))) := (AgreementEvents.parts m eq96).2
  have eq98 : m.cls (pair (fr σ38 "LSB_KsessID") (pair (v σ38 "RAND") (pair (pair (call "xor" (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (call "f5" (fr σ38 "k") (v σ38 "RAND"))) (call "f1" (fr σ38 "k") (pair (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (v σ38 "RAND")))) (pair (call "senc" (v σ38 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_integrity")))) (pair (v σ38 "RAND") (pair (pair (call "xor" (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (call "f5" (fr σ38 "k") (v σ38 "RAND"))) (call "f1" (fr σ38 "k") (pair (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (v σ38 "RAND")))) (call "senc" (v σ38 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_confidentiality")))))))))))) = m.cls (pair (fr σ42 "LSB_KsessID") (pair (v σ42 "RAND") (pair (v σ42 "AUTN") (pair (v σ42 "P_TID") (v σ42 "GPI_MAC"))))) := (AgreementEvents.parts m eq97).2
  have eq99 : m.cls (pair (v σ38 "RAND") (pair (pair (call "xor" (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (call "f5" (fr σ38 "k") (v σ38 "RAND"))) (call "f1" (fr σ38 "k") (pair (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (v σ38 "RAND")))) (pair (call "senc" (v σ38 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_integrity")))) (pair (v σ38 "RAND") (pair (pair (call "xor" (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (call "f5" (fr σ38 "k") (v σ38 "RAND"))) (call "f1" (fr σ38 "k") (pair (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (v σ38 "RAND")))) (call "senc" (v σ38 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_confidentiality"))))))))))) = m.cls (pair (v σ42 "RAND") (pair (v σ42 "AUTN") (pair (v σ42 "P_TID") (v σ42 "GPI_MAC")))) := (AgreementEvents.parts m eq98).2
  have eq100 : m.cls (pair (pair (call "xor" (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (call "f5" (fr σ38 "k") (v σ38 "RAND"))) (call "f1" (fr σ38 "k") (pair (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (v σ38 "RAND")))) (pair (call "senc" (v σ38 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_integrity")))) (pair (v σ38 "RAND") (pair (pair (call "xor" (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (call "f5" (fr σ38 "k") (v σ38 "RAND"))) (call "f1" (fr σ38 "k") (pair (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (v σ38 "RAND")))) (call "senc" (v σ38 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_confidentiality")))))))))) = m.cls (pair (v σ42 "AUTN") (pair (v σ42 "P_TID") (v σ42 "GPI_MAC"))) := (AgreementEvents.parts m eq99).2
  obtain ⟨ep,he,σ45,i45,lt45,f45,args45⟩ := Path.sessionTransmission valid clean f42 R[23].premises[2] (List.getElem_mem ..) rfl
    "relay_auth_request" (RelaySession.content R[23].premises[2] σ42) rfl
  change ep ∈ [(R[22],R[22].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq101 : m.cls (R[22].conclusions[1].args[3].inst σ45) = m.cls (R[23].premises[2].args[3].inst σ42) := Option.some.inj (col args45 3)
  have eq102 : m.cls (pair (v σ42 "K_NRp") (pair (fr σ42 "Nonce2") (pair (v σ42 "UP_PRUKID") (pair (v σ42 "RAND") (pair (v σ42 "AUTN") (pair (v σ42 "P_TID") (v σ42 "GPI_MAC"))))))) = m.cls (R[22].actions[0].args[0].inst σ45) := (AgreementEvents.parts m eq101.symm).2
  have eq103 : m.cls (pair (fr σ42 "Nonce2") (pair (v σ42 "UP_PRUKID") (pair (v σ42 "RAND") (pair (v σ42 "AUTN") (pair (v σ42 "P_TID") (v σ42 "GPI_MAC")))))) = m.cls (pair (fr σ45 "Nonce2") (pair (v σ45 "UP_PRUKID") (pair (v σ45 "RAND") (pair (v σ45 "AUTN") (pair (v σ45 "P_TID") (v σ45 "GPI_MAC")))))) := (AgreementEvents.parts m eq102).2
  have eq104 : m.cls (pair (v σ42 "UP_PRUKID") (pair (v σ42 "RAND") (pair (v σ42 "AUTN") (pair (v σ42 "P_TID") (v σ42 "GPI_MAC"))))) = m.cls (pair (v σ45 "UP_PRUKID") (pair (v σ45 "RAND") (pair (v σ45 "AUTN") (pair (v σ45 "P_TID") (v σ45 "GPI_MAC"))))) := (AgreementEvents.parts m eq103).2
  have eq105 : m.cls (pair (v σ42 "RAND") (pair (v σ42 "AUTN") (pair (v σ42 "P_TID") (v σ42 "GPI_MAC")))) = m.cls (pair (v σ45 "RAND") (pair (v σ45 "AUTN") (pair (v σ45 "P_TID") (v σ45 "GPI_MAC")))) := (AgreementEvents.parts m eq104).2
  have eq106 : m.cls (pair (v σ42 "AUTN") (pair (v σ42 "P_TID") (v σ42 "GPI_MAC"))) = m.cls (pair (v σ45 "AUTN") (pair (v σ45 "P_TID") (v σ45 "GPI_MAC"))) := (AgreementEvents.parts m eq105).2
  obtain ⟨ep,he,σ51,i51,lt51,f51,args51⟩ := Path.sessionTransmission valid clean f45 R[22].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateResponse" (RelaySession.content R[22].premises[1] σ45) rfl
  change ep ∈ [(R[21],R[21].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq107 : m.cls (R[21].conclusions[2].args[3].inst σ51) = m.cls (R[22].premises[1].args[3].inst σ45) := Option.some.inj (col args51 3)
  have eq108 : m.cls (R[21].actions[1].args[0].inst σ51) = m.cls (R[22].actions[0].args[0].inst σ45) := (AgreementEvents.parts m eq107).2
  have eq109 : m.cls (R[21].actions[1].args[0].inst σ51) = m.cls (pair (v σ42 "K_NRp") (pair (fr σ42 "Nonce2") (pair (v σ42 "UP_PRUKID") (pair (v σ42 "RAND") (pair (v σ42 "AUTN") (pair (v σ42 "P_TID") (v σ42 "GPI_MAC"))))))) := (eq108.trans eq102.symm)
  have eq110 : m.cls (pair (fr σ51 "Nonce2") (pair (v σ51 "UP_PRUKID") (pair (fr σ51 "RAND") (pair (pair (call "xor" (call "union" (v σ51 "SqnHN") (lit "1")) (call "f5" (fr σ51 "k") (fr σ51 "RAND"))) (call "f1" (fr σ51 "k") (pair (call "union" (v σ51 "SqnHN") (lit "1")) (fr σ51 "RAND")))) (pair (call "senc" (v σ51 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ51 "k") (fr σ51 "RAND")) (call "f4" (fr σ51 "k") (fr σ51 "RAND"))) (pair (fr σ51 "RAND") (pair (fr σ51 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ51 "k") (fr σ51 "RAND")) (call "f4" (fr σ51 "k") (fr σ51 "RAND"))) (pair (fr σ51 "RAND") (pair (fr σ51 "supi") (lit "GPI_integrity")))) (pair (fr σ51 "RAND") (pair (pair (call "xor" (call "union" (v σ51 "SqnHN") (lit "1")) (call "f5" (fr σ51 "k") (fr σ51 "RAND"))) (call "f1" (fr σ51 "k") (pair (call "union" (v σ51 "SqnHN") (lit "1")) (fr σ51 "RAND")))) (call "senc" (v σ51 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ51 "k") (fr σ51 "RAND")) (call "f4" (fr σ51 "k") (fr σ51 "RAND"))) (pair (fr σ51 "RAND") (pair (fr σ51 "supi") (lit "GPI_confidentiality"))))))))))))) = m.cls (pair (fr σ42 "Nonce2") (pair (v σ42 "UP_PRUKID") (pair (v σ42 "RAND") (pair (v σ42 "AUTN") (pair (v σ42 "P_TID") (v σ42 "GPI_MAC")))))) := (AgreementEvents.parts m eq109).2
  have eq111 : m.cls (pair (fr σ45 "Nonce2") (pair (v σ45 "UP_PRUKID") (pair (v σ45 "RAND") (pair (v σ45 "AUTN") (pair (v σ45 "P_TID") (v σ45 "GPI_MAC")))))) = m.cls (pair (fr σ51 "Nonce2") (pair (v σ51 "UP_PRUKID") (pair (fr σ51 "RAND") (pair (pair (call "xor" (call "union" (v σ51 "SqnHN") (lit "1")) (call "f5" (fr σ51 "k") (fr σ51 "RAND"))) (call "f1" (fr σ51 "k") (pair (call "union" (v σ51 "SqnHN") (lit "1")) (fr σ51 "RAND")))) (pair (call "senc" (v σ51 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ51 "k") (fr σ51 "RAND")) (call "f4" (fr σ51 "k") (fr σ51 "RAND"))) (pair (fr σ51 "RAND") (pair (fr σ51 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ51 "k") (fr σ51 "RAND")) (call "f4" (fr σ51 "k") (fr σ51 "RAND"))) (pair (fr σ51 "RAND") (pair (fr σ51 "supi") (lit "GPI_integrity")))) (pair (fr σ51 "RAND") (pair (pair (call "xor" (call "union" (v σ51 "SqnHN") (lit "1")) (call "f5" (fr σ51 "k") (fr σ51 "RAND"))) (call "f1" (fr σ51 "k") (pair (call "union" (v σ51 "SqnHN") (lit "1")) (fr σ51 "RAND")))) (call "senc" (v σ51 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ51 "k") (fr σ51 "RAND")) (call "f4" (fr σ51 "k") (fr σ51 "RAND"))) (pair (fr σ51 "RAND") (pair (fr σ51 "supi") (lit "GPI_confidentiality"))))))))))))) := (eq103.symm.trans eq110.symm)
  have eq112 : m.cls (pair (v σ45 "UP_PRUKID") (pair (v σ45 "RAND") (pair (v σ45 "AUTN") (pair (v σ45 "P_TID") (v σ45 "GPI_MAC"))))) = m.cls (pair (v σ51 "UP_PRUKID") (pair (fr σ51 "RAND") (pair (pair (call "xor" (call "union" (v σ51 "SqnHN") (lit "1")) (call "f5" (fr σ51 "k") (fr σ51 "RAND"))) (call "f1" (fr σ51 "k") (pair (call "union" (v σ51 "SqnHN") (lit "1")) (fr σ51 "RAND")))) (pair (call "senc" (v σ51 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ51 "k") (fr σ51 "RAND")) (call "f4" (fr σ51 "k") (fr σ51 "RAND"))) (pair (fr σ51 "RAND") (pair (fr σ51 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ51 "k") (fr σ51 "RAND")) (call "f4" (fr σ51 "k") (fr σ51 "RAND"))) (pair (fr σ51 "RAND") (pair (fr σ51 "supi") (lit "GPI_integrity")))) (pair (fr σ51 "RAND") (pair (pair (call "xor" (call "union" (v σ51 "SqnHN") (lit "1")) (call "f5" (fr σ51 "k") (fr σ51 "RAND"))) (call "f1" (fr σ51 "k") (pair (call "union" (v σ51 "SqnHN") (lit "1")) (fr σ51 "RAND")))) (call "senc" (v σ51 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ51 "k") (fr σ51 "RAND")) (call "f4" (fr σ51 "k") (fr σ51 "RAND"))) (pair (fr σ51 "RAND") (pair (fr σ51 "supi") (lit "GPI_confidentiality")))))))))))) := (AgreementEvents.parts m eq111).2
  have eq113 : m.cls (pair (v σ45 "RAND") (pair (v σ45 "AUTN") (pair (v σ45 "P_TID") (v σ45 "GPI_MAC")))) = m.cls (pair (fr σ51 "RAND") (pair (pair (call "xor" (call "union" (v σ51 "SqnHN") (lit "1")) (call "f5" (fr σ51 "k") (fr σ51 "RAND"))) (call "f1" (fr σ51 "k") (pair (call "union" (v σ51 "SqnHN") (lit "1")) (fr σ51 "RAND")))) (pair (call "senc" (v σ51 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ51 "k") (fr σ51 "RAND")) (call "f4" (fr σ51 "k") (fr σ51 "RAND"))) (pair (fr σ51 "RAND") (pair (fr σ51 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ51 "k") (fr σ51 "RAND")) (call "f4" (fr σ51 "k") (fr σ51 "RAND"))) (pair (fr σ51 "RAND") (pair (fr σ51 "supi") (lit "GPI_integrity")))) (pair (fr σ51 "RAND") (pair (pair (call "xor" (call "union" (v σ51 "SqnHN") (lit "1")) (call "f5" (fr σ51 "k") (fr σ51 "RAND"))) (call "f1" (fr σ51 "k") (pair (call "union" (v σ51 "SqnHN") (lit "1")) (fr σ51 "RAND")))) (call "senc" (v σ51 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ51 "k") (fr σ51 "RAND")) (call "f4" (fr σ51 "k") (fr σ51 "RAND"))) (pair (fr σ51 "RAND") (pair (fr σ51 "supi") (lit "GPI_confidentiality"))))))))))) := (AgreementEvents.parts m eq112).2
  have eq114 : m.cls (pair (v σ45 "AUTN") (pair (v σ45 "P_TID") (v σ45 "GPI_MAC"))) = m.cls (pair (pair (call "xor" (call "union" (v σ51 "SqnHN") (lit "1")) (call "f5" (fr σ51 "k") (fr σ51 "RAND"))) (call "f1" (fr σ51 "k") (pair (call "union" (v σ51 "SqnHN") (lit "1")) (fr σ51 "RAND")))) (pair (call "senc" (v σ51 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ51 "k") (fr σ51 "RAND")) (call "f4" (fr σ51 "k") (fr σ51 "RAND"))) (pair (fr σ51 "RAND") (pair (fr σ51 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ51 "k") (fr σ51 "RAND")) (call "f4" (fr σ51 "k") (fr σ51 "RAND"))) (pair (fr σ51 "RAND") (pair (fr σ51 "supi") (lit "GPI_integrity")))) (pair (fr σ51 "RAND") (pair (pair (call "xor" (call "union" (v σ51 "SqnHN") (lit "1")) (call "f5" (fr σ51 "k") (fr σ51 "RAND"))) (call "f1" (fr σ51 "k") (pair (call "union" (v σ51 "SqnHN") (lit "1")) (fr σ51 "RAND")))) (call "senc" (v σ51 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ51 "k") (fr σ51 "RAND")) (call "f4" (fr σ51 "k") (fr σ51 "RAND"))) (pair (fr σ51 "RAND") (pair (fr σ51 "supi") (lit "GPI_confidentiality")))))))))) := (AgreementEvents.parts m eq113).2
  have eq115 : m.cls (pair (pair (call "xor" (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (call "f5" (fr σ38 "k") (v σ38 "RAND"))) (call "f1" (fr σ38 "k") (pair (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (v σ38 "RAND")))) (pair (call "senc" (v σ38 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_integrity")))) (pair (v σ38 "RAND") (pair (pair (call "xor" (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (call "f5" (fr σ38 "k") (v σ38 "RAND"))) (call "f1" (fr σ38 "k") (pair (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (v σ38 "RAND")))) (call "senc" (v σ38 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_confidentiality")))))))))) = m.cls (pair (pair (call "xor" (call "union" (v σ51 "SqnHN") (lit "1")) (call "f5" (fr σ51 "k") (fr σ51 "RAND"))) (call "f1" (fr σ51 "k") (pair (call "union" (v σ51 "SqnHN") (lit "1")) (fr σ51 "RAND")))) (pair (call "senc" (v σ51 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ51 "k") (fr σ51 "RAND")) (call "f4" (fr σ51 "k") (fr σ51 "RAND"))) (pair (fr σ51 "RAND") (pair (fr σ51 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ51 "k") (fr σ51 "RAND")) (call "f4" (fr σ51 "k") (fr σ51 "RAND"))) (pair (fr σ51 "RAND") (pair (fr σ51 "supi") (lit "GPI_integrity")))) (pair (fr σ51 "RAND") (pair (pair (call "xor" (call "union" (v σ51 "SqnHN") (lit "1")) (call "f5" (fr σ51 "k") (fr σ51 "RAND"))) (call "f1" (fr σ51 "k") (pair (call "union" (v σ51 "SqnHN") (lit "1")) (fr σ51 "RAND")))) (call "senc" (v σ51 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ51 "k") (fr σ51 "RAND")) (call "f4" (fr σ51 "k") (fr σ51 "RAND"))) (pair (fr σ51 "RAND") (pair (fr σ51 "supi") (lit "GPI_confidentiality")))))))))) := (eq100.trans (eq106.trans eq114))
  have eq116 : m.cls (pair (call "senc" (v σ38 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_integrity")))) (pair (v σ38 "RAND") (pair (pair (call "xor" (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (call "f5" (fr σ38 "k") (v σ38 "RAND"))) (call "f1" (fr σ38 "k") (pair (call "union" (v σ38 "SqnUE") (v σ38 "dif")) (v σ38 "RAND")))) (call "senc" (v σ38 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_confidentiality"))))))))) = m.cls (pair (call "senc" (v σ51 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ51 "k") (fr σ51 "RAND")) (call "f4" (fr σ51 "k") (fr σ51 "RAND"))) (pair (fr σ51 "RAND") (pair (fr σ51 "supi") (lit "GPI_confidentiality"))))) (call "Int" (call "KDF" (pair (call "f3" (fr σ51 "k") (fr σ51 "RAND")) (call "f4" (fr σ51 "k") (fr σ51 "RAND"))) (pair (fr σ51 "RAND") (pair (fr σ51 "supi") (lit "GPI_integrity")))) (pair (fr σ51 "RAND") (pair (pair (call "xor" (call "union" (v σ51 "SqnHN") (lit "1")) (call "f5" (fr σ51 "k") (fr σ51 "RAND"))) (call "f1" (fr σ51 "k") (pair (call "union" (v σ51 "SqnHN") (lit "1")) (fr σ51 "RAND")))) (call "senc" (v σ51 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ51 "k") (fr σ51 "RAND")) (call "f4" (fr σ51 "k") (fr σ51 "RAND"))) (pair (fr σ51 "RAND") (pair (fr σ51 "supi") (lit "GPI_confidentiality"))))))))) := (AgreementEvents.parts m eq115).2
  have eq117 : m.cls (call "senc" (v σ38 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_confidentiality"))))) = m.cls (call "senc" (v σ51 "UP_PRUKID") (call "KDF" (pair (call "f3" (fr σ51 "k") (fr σ51 "RAND")) (call "f4" (fr σ51 "k") (fr σ51 "RAND"))) (pair (fr σ51 "RAND") (pair (fr σ51 "supi") (lit "GPI_confidentiality"))))) := (AgreementEvents.parts m eq116).1
  have eq118 : m.cls (v σ38 "UP_PRUKID") = m.cls (v σ51 "UP_PRUKID") := TamarinDyLean.free_application_argument Path.sessionSig (f := "senc") (xs := [(v σ38 "UP_PRUKID"),(call "KDF" (pair (call "f3" (fr σ38 "k") (v σ38 "RAND")) (call "f4" (fr σ38 "k") (v σ38 "RAND"))) (pair (v σ38 "RAND") (pair (fr σ38 "supi") (lit "GPI_confidentiality"))))]) (ys := [(v σ51 "UP_PRUKID"),(call "KDF" (pair (call "f3" (fr σ51 "k") (fr σ51 "RAND")) (call "f4" (fr σ51 "k") (fr σ51 "RAND"))) (pair (fr σ51 "RAND") (pair (fr σ51 "supi") (lit "GPI_confidentiality"))))]) (by decide +kernel) (by decide : T.sig.hasSym "senc" 2 = true) (by decide : T.sig.hasSym "senc" 2 = true) eq117 0 rfl rfl (T.built_term (by intro h; contradiction) f38.sorted (.var ⟨"UP_PRUKID",.msg⟩) (by decide +kernel)) (T.built_term (by intro h; contradiction) f51.sorted (.var ⟨"UP_PRUKID",.msg⟩) (by decide +kernel))
  have eq119 : m.cls (fr σ27 "RAND") = m.cls (v σ38 "RAND") := (AgreementEvents.parts m eq39).1
  have eq120 : m.cls (R[23].conclusions[0].args[19].inst σ42) = m.cls (R[24].conclusions[0].args[22].inst σ38) := Option.some.inj (col args42 0)
  have eq121 : m.cls (R[23].conclusions[0].args[19].inst σ13) = m.cls (R[23].conclusions[0].args[19].inst σ42) := (eq33.trans (eq32.symm.trans eq120.symm))
  have eq122 : m.cls (call "KDF" (v σ13 "K_NRp") (pair (v σ13 "Nonce1") (fr σ13 "Nonce2"))) = m.cls (call "KDF" (v σ42 "K_NRp") (pair (v σ42 "Nonce1") (fr σ42 "Nonce2"))) := (binaryFields m (name := "KDF") (by decide) eq121).1
  have eq123 : m.cls (v σ13 "K_NRp") = m.cls (v σ42 "K_NRp") := (binaryFields m (name := "KDF") (by decide) eq122).1
  have eq124 : m.cls (R[21].actions[7].args[2].inst σ51) = m.cls (v σ42 "K_NRp") := (AgreementEvents.parts m eq109).1
  have eq125 : m.cls (R[24].conclusions[0].args[18].inst σ38) = m.cls (R[21].actions[7].args[2].inst σ51) := (eq36.trans (eq123.trans eq124.symm))
  have eq126 : m.cls (R[24].conclusions[0].args[16].inst σ38) = m.cls (R[21].actions[3].args[2].inst σ51) := (binaryFields m (name := "KDF") (by decide) eq125).1
  have eq127 : m.cls (pair (v σ38 "RAND") (pair (fr σ38 "supi") (fr σ38 "idHN"))) = m.cls (pair (fr σ51 "RAND") (pair (fr σ51 "supi") (fr σ51 "idHN"))) := (binaryFields m (name := "KDF") (by decide) eq126).2
  have eq128 : m.cls (v σ38 "RAND") = m.cls (fr σ51 "RAND") := (AgreementEvents.parts m eq127).1
  have eq129 : m.cls (fr σ2 "RAND") = m.cls (fr σ51 "RAND") := (eq79.trans (eq81.trans (eq119.trans eq128)))
  have joined2_51 := f2.sameAllocation f51 valid (by decide +kernel) eq129 (List.getElem_mem (n := 5) (by change 5 < 9; decide)) (List.getElem_mem (n := 5) (by change 5 < 9; decide))
  have projection130 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[6]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined2_51
  change some (m.cls (v σ2 "UP_PRUKID")) = some (m.cls (v σ51 "UP_PRUKID")) at projection130
  have eq130 : m.cls (v σ2 "UP_PRUKID") = m.cls (v σ51 "UP_PRUKID") := Option.some.inj projection130
  have eq131 : m.cls (v σ2 "UP_PRUKID") = m.cls (v σ1 "UP_PRUKID") := Option.some.inj (col args2 15)
  have eq132 : m.cls (v σ38 "UP_PRUKID") = m.cls (v σ1 "UP_PRUKID") := (eq118.trans (eq130.symm.trans eq131))
  have eq133 : m.cls (fr σ38 "PLMNID") = m.cls (fr σ42 "PLMNID") := (AgreementEvents.parts m eq95).1
  obtain ⟨ep,he,σ44,i44,lt44,f44,fact44⟩ := f42.origin valid R[23].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[19],R[19].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args44 := congrArg (fun f : GFact FV PV E => f.args) fact44
  have eq134 : m.cls (fr σ44 "PLMNID") = m.cls (fr σ42 "PLMNID") := Option.some.inj (col args44 12)
  obtain ⟨ep,he,σ50,i50,lt50,f50,fact50⟩ := f45.origin valid R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args50 := congrArg (fun f : GFact FV PV E => f.args) fact50
  have projection135 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[1]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined2_51
  change some (m.cls (fr σ2 "cid")) = some (m.cls (fr σ51 "cid")) at projection135
  have eq135 : m.cls (fr σ2 "cid") = m.cls (fr σ51 "cid") := Option.some.inj projection135
  have eq136 : m.cls (fr σ51 "cid") = m.cls (fr σ45 "cid") := Option.some.inj (col args51 0)
  have eq137 : m.cls (fr σ50 "cid") = m.cls (fr σ45 "cid") := Option.some.inj (col args50 9)
  have eq138 : m.cls (fr σ4 "cid") = m.cls (fr σ50 "cid") := (eq4.trans (eq135.trans (eq136.trans eq137.symm)))
  have joined4_50 := f4.sameAllocation f50 valid (by decide +kernel) eq138 (List.getElem_mem (n := 1) (by change 1 < 4; decide)) (List.getElem_mem (n := 1) (by change 1 < 4; decide))
  have projection139 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[3]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined4_50
  change some (m.cls (v σ4 "transactionid")) = some (m.cls (v σ50 "transactionid")) at projection139
  have eq139 : m.cls (v σ4 "transactionid") = m.cls (v σ50 "transactionid") := Option.some.inj projection139
  have eq140 : m.cls (v σ50 "transactionid") = m.cls (v σ45 "transactionid") := Option.some.inj (col args50 0)
  have eq141 : m.cls (v σ45 "transactionid") = m.cls (fr σ42 "transactionid") := Option.some.inj (col args45 0)
  have eq142 : m.cls (fr σ44 "transactionid") = m.cls (fr σ42 "transactionid") := Option.some.inj (col args44 0)
  have eq143 : m.cls (fr σ10 "transactionid") = m.cls (fr σ44 "transactionid") := (eq3.trans (eq139.trans (eq140.trans (eq141.trans eq142.symm))))
  have joined10_44 := f10.sameAllocation f44 valid (by decide +kernel) eq143 (List.getElem_mem (n := 0) (by change 0 < 5; decide)) (List.getElem_mem (n := 0) (by change 0 < 5; decide))
  have projection144 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[1]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined10_44
  change some (m.cls (fr σ10 "PLMNID")) = some (m.cls (fr σ44 "PLMNID")) at projection144
  have eq144 : m.cls (fr σ10 "PLMNID") = m.cls (fr σ44 "PLMNID") := Option.some.inj projection144
  have eq145 : m.cls (pair (v σ4 "RSC") (pair (v σ4 "Nonce1") (fr σ4 "PLMNID"))) = m.cls (pair (fr σ10 "RSC") (pair (v σ10 "Nonce1") (fr σ10 "PLMNID"))) := (AgreementEvents.parts m eq20).2
  have eq146 : m.cls (pair (v σ4 "Nonce1") (fr σ4 "PLMNID")) = m.cls (pair (v σ10 "Nonce1") (fr σ10 "PLMNID")) := (AgreementEvents.parts m eq145).2
  have eq147 : m.cls (fr σ4 "PLMNID") = m.cls (fr σ10 "PLMNID") := (AgreementEvents.parts m eq146).2
  have eq148 : m.cls (pair (fr σ2 "RSC") (pair (v σ2 "Nonce1") (pair (fr σ2 "supi_relay") (fr σ2 "PLMNID")))) = m.cls (pair (v σ4 "RSC") (pair (v σ4 "Nonce1") (pair (v σ4 "supi_relay") (fr σ4 "PLMNID")))) := (AgreementEvents.parts m eq58).2
  have eq149 : m.cls (pair (v σ2 "Nonce1") (pair (fr σ2 "supi_relay") (fr σ2 "PLMNID"))) = m.cls (pair (v σ4 "Nonce1") (pair (v σ4 "supi_relay") (fr σ4 "PLMNID"))) := (AgreementEvents.parts m eq148).2
  have eq150 : m.cls (pair (fr σ2 "supi_relay") (fr σ2 "PLMNID")) = m.cls (pair (v σ4 "supi_relay") (fr σ4 "PLMNID")) := (AgreementEvents.parts m eq149).2
  have eq151 : m.cls (fr σ2 "PLMNID") = m.cls (fr σ4 "PLMNID") := (AgreementEvents.parts m eq150).2
  have eq152 : m.cls (fr σ2 "PLMNID") = m.cls (fr σ1 "PLMNID") := Option.some.inj (col args2 16)
  have eq153 : m.cls (fr σ38 "PLMNID") = m.cls (fr σ1 "PLMNID") := (eq133.trans (eq134.symm.trans (eq144.symm.trans (eq147.symm.trans (eq151.symm.trans eq152)))))
  exact ⟨i38,σ38,by omega,f38,eq64,eq69,eq92,eq132,eq153⟩

end UP_5G_Prose_authentication_protocol.HomeHandsetLink
