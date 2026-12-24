import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.RelayCompletion
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.CommandAuthentication
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.IdentifierAuthentication
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.AccessSuccess
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.HomeRequest

namespace UP_5G_Prose_authentication_protocol.HomeStartLink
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
  RSC : m.cls (fr τ "RSC") = m.cls (fr σ "RSC")
  supi : m.cls (fr τ "supi") = m.cls (fr σ "supi")

/-- Recover the peer firing and its matching event data. -/
theorem origin {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i1 σ1} (f1 : Execution.Fired T ex i1 R[28] σ1) (clean : NoChannelLeak m ex)
    (hidden : QuietHome m ex (m.cls (fr σ1 "idHN"))) :
    ∃ j τ, j < i1 ∧ Execution.Fired T ex j R[18] τ ∧ Fields τ σ1 := by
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
  obtain ⟨ep,he,σ39,i39,lt39,f39,fact39⟩ := f38.origin valid R[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[18],R[18].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args39 := congrArg (fun f : GFact FV PV E => f.args) fact39
  have eq26 : m.cls (fr σ39 "supi") = m.cls (fr σ38 "supi") := Option.some.inj (col args39 1)
  obtain ⟨ep,he,σ21,i21,lt21,f21,args21⟩ := Path.sessionTransmission valid clean f13 R[23].premises[2] (List.getElem_mem ..) rfl
    "relay_auth_request" (RelaySession.content R[23].premises[2] σ13) rfl
  change ep ∈ [(R[22],R[22].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,σ27,i27,lt27,f27,args27⟩ := Path.sessionTransmission valid clean f21 R[22].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateResponse" (RelaySession.content R[22].premises[1] σ21) rfl
  change ep ∈ [(R[21],R[21].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq27 : m.cls (R[21].conclusions[2].args[3].inst σ27) = m.cls (R[22].premises[1].args[3].inst σ21) := Option.some.inj (col args27 3)
  have eq28 : m.cls (R[21].actions[1].args[0].inst σ27) = m.cls (R[22].actions[0].args[0].inst σ21) := (AgreementEvents.parts m eq27).2
  have eq29 : m.cls (R[22].conclusions[1].args[3].inst σ21) = m.cls (R[23].premises[2].args[3].inst σ13) := Option.some.inj (col args21 3)
  have eq30 : m.cls (pair (v σ13 "K_NRp") (pair (fr σ13 "Nonce2") (pair (v σ13 "UP_PRUKID") (pair (v σ13 "RAND") (pair (v σ13 "AUTN") (pair (v σ13 "P_TID") (v σ13 "GPI_MAC"))))))) = m.cls (R[22].actions[0].args[0].inst σ21) := (AgreementEvents.parts m eq29.symm).2
  have eq31 : m.cls (R[21].actions[1].args[0].inst σ27) = m.cls (pair (v σ13 "K_NRp") (pair (fr σ13 "Nonce2") (pair (v σ13 "UP_PRUKID") (pair (v σ13 "RAND") (pair (v σ13 "AUTN") (pair (v σ13 "P_TID") (v σ13 "GPI_MAC"))))))) := (eq28.trans eq30.symm)
  have eq32 : m.cls (R[21].actions[7].args[2].inst σ27) = m.cls (v σ13 "K_NRp") := (AgreementEvents.parts m eq31).1
  have eq33 : m.cls (R[24].conclusions[0].args[22].inst σ38) = m.cls (v σ8 "K_relay_int") := Option.some.inj (col args38 0)
  have eq34 : m.cls (R[23].conclusions[0].args[19].inst σ13) = m.cls (v σ8 "K_relay_int") := Option.some.inj (col args13 19)
  have eq35 : m.cls (R[24].conclusions[0].args[22].inst σ38) = m.cls (R[23].conclusions[0].args[19].inst σ13) := (eq33.trans eq34.symm)
  have eq36 : m.cls (R[24].conclusions[0].args[20].inst σ38) = m.cls (call "KDF" (v σ13 "K_NRp") (pair (v σ13 "Nonce1") (fr σ13 "Nonce2"))) := (binaryFields m (name := "KDF") (by decide) eq35).1
  have eq37 : m.cls (R[24].conclusions[0].args[18].inst σ38) = m.cls (v σ13 "K_NRp") := (binaryFields m (name := "KDF") (by decide) eq36).1
  have eq38 : m.cls (R[21].actions[7].args[2].inst σ27) = m.cls (R[24].conclusions[0].args[18].inst σ38) := (eq32.trans eq37.symm)
  have eq39 : m.cls (R[21].actions[3].args[2].inst σ27) = m.cls (R[24].conclusions[0].args[16].inst σ38) := (binaryFields m (name := "KDF") (by decide) eq38).1
  have eq40 : m.cls (pair (fr σ27 "RAND") (pair (fr σ27 "supi") (fr σ27 "idHN"))) = m.cls (pair (v σ38 "RAND") (pair (fr σ38 "supi") (fr σ38 "idHN"))) := (binaryFields m (name := "KDF") (by decide) eq39).2
  have eq41 : m.cls (pair (fr σ27 "supi") (fr σ27 "idHN")) = m.cls (pair (fr σ38 "supi") (fr σ38 "idHN")) := (AgreementEvents.parts m eq40).2
  have eq42 : m.cls (fr σ27 "supi") = m.cls (fr σ38 "supi") := (AgreementEvents.parts m eq41).1
  obtain ⟨ep,he,σ31,i31,lt31,f31,args31⟩ := Path.sessionTransmission valid clean f27 R[21].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateRequest" (RelaySession.content R[21].premises[1] σ27) rfl
  change ep ∈ [(R[20],R[20].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq43 : m.cls (R[20].conclusions[1].args[3].inst σ31) = m.cls (R[21].premises[1].args[3].inst σ27) := Option.some.inj (col args31 3)
  have eq44 : m.cls (pair (pair (call "aenc" (pair (fr σ27 "supi") (fr σ27 "R")) (.app "pk" [(fr σ27 "sk_HN")])) (fr σ27 "idHN")) (pair (fr σ27 "RSC") (pair (v σ27 "Nonce1") (pair (fr σ27 "supi_relay") (fr σ27 "PLMNID"))))) = m.cls (pair (pair (call "aenc" (pair (fr σ31 "supi") (fr σ31 "R")) (v σ31 "pk_HN")) (v σ31 "idHN")) (pair (v σ31 "RSC") (pair (v σ31 "Nonce1") (pair (v σ31 "supi_relay") (fr σ31 "PLMNID"))))) := (AgreementEvents.parts m eq43.symm).2
  have eq45 : m.cls (pair (call "aenc" (pair (fr σ27 "supi") (fr σ27 "R")) (.app "pk" [(fr σ27 "sk_HN")])) (fr σ27 "idHN")) = m.cls (pair (call "aenc" (pair (fr σ31 "supi") (fr σ31 "R")) (v σ31 "pk_HN")) (v σ31 "idHN")) := (AgreementEvents.parts m eq44).1
  have eq46 : m.cls (call "aenc" (pair (fr σ27 "supi") (fr σ27 "R")) (.app "pk" [(fr σ27 "sk_HN")])) = m.cls (call "aenc" (pair (fr σ31 "supi") (fr σ31 "R")) (v σ31 "pk_HN")) := (AgreementEvents.parts m eq45).1
  have eq47 : m.cls (pair (fr σ27 "supi") (fr σ27 "R")) = m.cls (pair (fr σ31 "supi") (fr σ31 "R")) := TamarinDyLean.free_application_argument Path.sessionSig (f := "aenc") (xs := [(pair (fr σ27 "supi") (fr σ27 "R")),(.app "pk" [(fr σ27 "sk_HN")])]) (ys := [(pair (fr σ31 "supi") (fr σ31 "R")),(v σ31 "pk_HN")]) (by decide +kernel) (by decide : T.sig.hasSym "aenc" 2 = true) (by decide : T.sig.hasSym "aenc" 2 = true) eq46 0 rfl rfl (T.built_term (by intro h; contradiction) f27.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel)) (T.built_term (by intro h; contradiction) f31.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel))
  have eq48 : m.cls (fr σ27 "supi") = m.cls (fr σ31 "supi") := (AgreementEvents.parts m eq47).1
  obtain ⟨ep,he,σ26,i26,lt26,f26,fact26⟩ := f21.origin valid R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args26 := congrArg (fun f : GFact FV PV E => f.args) fact26
  have eq49 : m.cls (v σ21 "transactionid") = m.cls (fr σ13 "transactionid") := Option.some.inj (col args21 0)
  have eq50 : m.cls (v σ26 "transactionid") = m.cls (v σ21 "transactionid") := Option.some.inj (col args26 0)
  have eq51 : m.cls (v σ4 "transactionid") = m.cls (v σ26 "transactionid") := (eq10.trans (eq11.trans (eq12.trans (eq13.symm.trans (eq14.symm.trans (eq49.symm.trans eq50.symm))))))
  have joined4_26 := HomeRequest.serving valid clean f4 f26 eq51
  have projection52 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[1]?.bind fun (f : GFact FV PV E) => f.args[0]?) joined4_26
  change some (m.cls (fr σ4 "cid")) = some (m.cls (fr σ26 "cid")) at projection52
  have eq52 : m.cls (fr σ4 "cid") = m.cls (fr σ26 "cid") := Option.some.inj projection52
  have eq53 : m.cls (fr σ26 "cid") = m.cls (fr σ21 "cid") := Option.some.inj (col args26 9)
  have eq54 : m.cls (fr σ27 "cid") = m.cls (fr σ21 "cid") := Option.some.inj (col args27 0)
  have eq55 : m.cls (fr σ31 "cid") = m.cls (fr σ27 "cid") := Option.some.inj (col args31 0)
  have eq56 : m.cls (fr σ4 "cid") = m.cls (fr σ31 "cid") := (eq52.trans (eq53.trans (eq54.symm.trans eq55.symm)))
  have joined4_31 := f4.sameAllocation f31 valid (by decide +kernel) eq56 (List.getElem_mem (n := 1) (by change 1 < 4; decide)) (List.getElem_mem (n := 1) (by change 1 < 4; decide))
  have projection57 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[3]?) joined4_31
  change some (m.cls (fr σ4 "supi")) = some (m.cls (fr σ31 "supi")) at projection57
  have eq57 : m.cls (fr σ4 "supi") = m.cls (fr σ31 "supi") := Option.some.inj projection57
  have eq58 : m.cls (R[20].conclusions[1].args[3].inst σ4) = m.cls (R[21].premises[1].args[3].inst σ2) := Option.some.inj (col args4 3)
  have eq59 : m.cls (pair (pair (call "aenc" (pair (fr σ2 "supi") (fr σ2 "R")) (.app "pk" [(fr σ2 "sk_HN")])) (fr σ2 "idHN")) (pair (fr σ2 "RSC") (pair (v σ2 "Nonce1") (pair (fr σ2 "supi_relay") (fr σ2 "PLMNID"))))) = m.cls (pair (pair (call "aenc" (pair (fr σ4 "supi") (fr σ4 "R")) (v σ4 "pk_HN")) (v σ4 "idHN")) (pair (v σ4 "RSC") (pair (v σ4 "Nonce1") (pair (v σ4 "supi_relay") (fr σ4 "PLMNID"))))) := (AgreementEvents.parts m eq58.symm).2
  have eq60 : m.cls (pair (call "aenc" (pair (fr σ2 "supi") (fr σ2 "R")) (.app "pk" [(fr σ2 "sk_HN")])) (fr σ2 "idHN")) = m.cls (pair (call "aenc" (pair (fr σ4 "supi") (fr σ4 "R")) (v σ4 "pk_HN")) (v σ4 "idHN")) := (AgreementEvents.parts m eq59).1
  have eq61 : m.cls (call "aenc" (pair (fr σ2 "supi") (fr σ2 "R")) (.app "pk" [(fr σ2 "sk_HN")])) = m.cls (call "aenc" (pair (fr σ4 "supi") (fr σ4 "R")) (v σ4 "pk_HN")) := (AgreementEvents.parts m eq60).1
  have eq62 : m.cls (pair (fr σ2 "supi") (fr σ2 "R")) = m.cls (pair (fr σ4 "supi") (fr σ4 "R")) := TamarinDyLean.free_application_argument Path.sessionSig (f := "aenc") (xs := [(pair (fr σ2 "supi") (fr σ2 "R")),(.app "pk" [(fr σ2 "sk_HN")])]) (ys := [(pair (fr σ4 "supi") (fr σ4 "R")),(v σ4 "pk_HN")]) (by decide +kernel) (by decide : T.sig.hasSym "aenc" 2 = true) (by decide : T.sig.hasSym "aenc" 2 = true) eq61 0 rfl rfl (T.built_term (by intro h; contradiction) f2.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel)) (T.built_term (by intro h; contradiction) f4.sorted (.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]) (by decide +kernel))
  have eq63 : m.cls (fr σ2 "supi") = m.cls (fr σ4 "supi") := (AgreementEvents.parts m eq62).1
  have eq64 : m.cls (fr σ2 "supi") = m.cls (fr σ1 "supi") := Option.some.inj (col args2 2)
  have eq65 : m.cls (fr σ39 "supi") = m.cls (fr σ1 "supi") := (eq26.trans (eq42.symm.trans (eq48.trans (eq57.symm.trans (eq63.symm.trans eq64)))))
  have eq66 : m.cls (fr σ39 "idHN") = m.cls (fr σ38 "idHN") := Option.some.inj (col args39 4)
  have eq67 : m.cls (fr σ27 "idHN") = m.cls (fr σ38 "idHN") := (AgreementEvents.parts m eq41).2
  have eq68 : m.cls (fr σ27 "idHN") = m.cls (v σ21 "idHN") := Option.some.inj (col args27 1)
  have eq69 : m.cls (v σ26 "idHN") = m.cls (v σ21 "idHN") := Option.some.inj (col args26 6)
  have projection70 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[6]?) joined4_26
  change some (m.cls (v σ4 "idHN")) = some (m.cls (v σ26 "idHN")) at projection70
  have eq70 : m.cls (v σ4 "idHN") = m.cls (v σ26 "idHN") := Option.some.inj projection70
  have eq71 : m.cls (fr σ39 "idHN") = m.cls (fr σ1 "idHN") := (eq66.trans (eq67.symm.trans (eq68.trans (eq69.symm.trans (eq70.symm.trans (eq23.trans eq24))))))
  have eq72 : m.cls (fr σ39 "RSC") = m.cls (fr σ38 "RSC") := Option.some.inj (col args39 7)
  have eq73 : m.cls (pair (fr σ27 "RSC") (pair (v σ27 "Nonce1") (fr σ27 "Nonce2"))) = m.cls (pair (fr σ38 "RSC") (pair (v σ38 "Nonce1") (fr σ38 "Nonce2"))) := (binaryFields m (name := "KDF") (by decide) eq38).2
  have eq74 : m.cls (fr σ27 "RSC") = m.cls (fr σ38 "RSC") := (AgreementEvents.parts m eq73).1
  have eq75 : m.cls (pair (fr σ27 "RSC") (pair (v σ27 "Nonce1") (pair (fr σ27 "supi_relay") (fr σ27 "PLMNID")))) = m.cls (pair (v σ31 "RSC") (pair (v σ31 "Nonce1") (pair (v σ31 "supi_relay") (fr σ31 "PLMNID")))) := (AgreementEvents.parts m eq44).2
  have eq76 : m.cls (fr σ27 "RSC") = m.cls (v σ31 "RSC") := (AgreementEvents.parts m eq75).1
  have projection77 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[7]?) joined4_31
  change some (m.cls (v σ4 "RSC")) = some (m.cls (v σ31 "RSC")) at projection77
  have eq77 : m.cls (v σ4 "RSC") = m.cls (v σ31 "RSC") := Option.some.inj projection77
  have eq78 : m.cls (pair (fr σ2 "RSC") (pair (v σ2 "Nonce1") (pair (fr σ2 "supi_relay") (fr σ2 "PLMNID")))) = m.cls (pair (v σ4 "RSC") (pair (v σ4 "Nonce1") (pair (v σ4 "supi_relay") (fr σ4 "PLMNID")))) := (AgreementEvents.parts m eq59).2
  have eq79 : m.cls (fr σ2 "RSC") = m.cls (v σ4 "RSC") := (AgreementEvents.parts m eq78).1
  have eq80 : m.cls (fr σ2 "RSC") = m.cls (fr σ1 "RSC") := Option.some.inj (col args2 12)
  have eq81 : m.cls (fr σ39 "RSC") = m.cls (fr σ1 "RSC") := (eq72.trans (eq74.symm.trans (eq76.trans (eq77.symm.trans (eq79.symm.trans eq80)))))
  exact ⟨i39,σ39,by omega,f39,eq65,eq71,eq81,eq65⟩

end UP_5G_Prose_authentication_protocol.HomeStartLink
