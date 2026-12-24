import TamarinDyLean.ProtocolProofs.GroundSingle
import External.emv_relay_mobile_visa.Mobile_Visa.Trace
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace Mobile_Visa_EMV_with_MagicBytes.correctness_general
open Tamarin.Semantics GroundExecution
open Mobile_Visa_EMV_with_MagicBytes

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private abbrev sourceTheory := Mobile_Visa_EMV_with_MagicBytes.deep

private def m0 : Value sourceTheory.sig := .pub "nontransport"
private def m1 : Value sourceTheory.sig := .pub "NoMagicBytes"
private def m2 : Value sourceTheory.sig := .pub "a"
private def m3 : Value sourceTheory.sig := .pub "b"
private def m4 : Value sourceTheory.sig := .app "country" [m2] (by decide)
private def m5 : Value sourceTheory.sig := .app "currency" [m3] (by decide)
private def m6 : Value sourceTheory.sig := .pub "High"
private def m7 : Value sourceTheory.sig := .pub "GET_PROCESSING_OPTIONS"
private def m8 : Value sourceTheory.sig := .pub "ARQC"
private def m9 : Value sourceTheory.sig := .pub "$amount"
private def m10 : Value sourceTheory.sig := .pub "YYMMDD"
private def m11 : Value sourceTheory.sig := .pub "Purchase"
private def m12 : Value sourceTheory.sig := .fresh 14
private def m13 : Value sourceTheory.sig := .app "pair" [m11, m12] (by decide)
private def m14 : Value sourceTheory.sig := .app "pair" [m10, m13] (by decide)
private def m15 : Value sourceTheory.sig := .app "pair" [m5, m14] (by decide)
private def m16 : Value sourceTheory.sig := .app "pair" [m4, m15] (by decide)
private def m17 : Value sourceTheory.sig := .app "pair" [m6, m16] (by decide)
private def m18 : Value sourceTheory.sig := .app "pair" [m9, m17] (by decide)
private def m19 : Value sourceTheory.sig := .app "pair" [m8, m18] (by decide)
private def m20 : Value sourceTheory.sig := .app "pair" [m7, m19] (by decide)
private def m21 : Value sourceTheory.sig := .app "pair" [m1, m20] (by decide)
private def m22 : Value sourceTheory.sig := .pub "02"
private def m23 : Value sourceTheory.sig := .pub "$Bank"
private def m24 : Value sourceTheory.sig := .fresh 29
private def m25 : Value sourceTheory.sig := .app "pk" [m24] (by decide)
private def m26 : Value sourceTheory.sig := .pub "$CA"
private def m27 : Value sourceTheory.sig := .app "pair" [m25, m26] (by decide)
private def m28 : Value sourceTheory.sig := .app "pair" [m23, m27] (by decide)
private def m29 : Value sourceTheory.sig := .app "pair" [m22, m28] (by decide)
private def m30 : Value sourceTheory.sig := .fresh 24
private def m31 : Value sourceTheory.sig := .app "sign" [m29, m30] (by decide)
private def m32 : Value sourceTheory.sig := .app "pair" [m29, m31] (by decide)
private def m33 : Value sourceTheory.sig := .fresh 48
private def m34 : Value sourceTheory.sig := .pub "Auth"
private def m35 : Value sourceTheory.sig := .pub "EMV"
private def m36 : Value sourceTheory.sig := .pub "?furtherData.1"
private def m37 : Value sourceTheory.sig := .pub "EMVDDA"
private def m38 : Value sourceTheory.sig := .pub "$furtherData"
private def m39 : Value sourceTheory.sig := .app "pair" [m37, m38] (by decide)
private def m40 : Value sourceTheory.sig := .pub "AFL"
private def m41 : Value sourceTheory.sig := .fresh 35
private def m42 : Value sourceTheory.sig := .fresh 36
private def m43 : Value sourceTheory.sig := .app "pair" [m41, m42] (by decide)
private def m44 : Value sourceTheory.sig := .pub "IADmobile"
private def m45 : Value sourceTheory.sig := .app "pair" [m34, m6] (by decide)
private def m46 : Value sourceTheory.sig := .app "pair" [m45, m0] (by decide)
private def m47 : Value sourceTheory.sig := .app "pair" [m8, m46] (by decide)
private def m48 : Value sourceTheory.sig := .app "pair" [m44, m47] (by decide)
private def m49 : Value sourceTheory.sig := .fresh 38
private def m50 : Value sourceTheory.sig := .app "f" [m49, m33] (by decide)
private def m51 : Value sourceTheory.sig := .app "pair" [m33, m48] (by decide)
private def m52 : Value sourceTheory.sig := .app "pair" [m39, m51] (by decide)
private def m53 : Value sourceTheory.sig := .app "pair" [m19, m52] (by decide)
private def m54 : Value sourceTheory.sig := .app "MAC" [m50, m53] (by decide)
private def m55 : Value sourceTheory.sig := .app "pair" [m33, m34] (by decide)
private def m56 : Value sourceTheory.sig := .app "pair" [m8, m55] (by decide)
private def m57 : Value sourceTheory.sig := .app "pair" [m54, m56] (by decide)
private def m58 : Value sourceTheory.sig := .app "pair" [m48, m57] (by decide)
private def m59 : Value sourceTheory.sig := .app "pair" [m43, m58] (by decide)
private def m60 : Value sourceTheory.sig := .app "pair" [m40, m59] (by decide)
private def m61 : Value sourceTheory.sig := .app "pair" [m39, m60] (by decide)
private def m62 : Value sourceTheory.sig := .pub "?expDate.1"
private def m63 : Value sourceTheory.sig := .pub "?cardValue"
private def m64 : Value sourceTheory.sig := .app "pair" [m34, m63] (by decide)
private def m65 : Value sourceTheory.sig := .pub "?CID"
private def m66 : Value sourceTheory.sig := .app "pair" [m64, m0] (by decide)
private def m67 : Value sourceTheory.sig := .app "pair" [m65, m66] (by decide)
private def m68 : Value sourceTheory.sig := .pub "?ATC.1"
private def m69 : Value sourceTheory.sig := .app "pair" [m44, m67] (by decide)
private def m70 : Value sourceTheory.sig := .app "pair" [m35, m36] (by decide)
private def m71 : Value sourceTheory.sig := .app "pair" [m68, m69] (by decide)
private def m72 : Value sourceTheory.sig := .app "pair" [m70, m71] (by decide)
private def m73 : Value sourceTheory.sig := .app "f" [m49, m68] (by decide)
private def m74 : Value sourceTheory.sig := .app "pair" [m19, m72] (by decide)
private def m75 : Value sourceTheory.sig := .app "pair" [m68, m34] (by decide)
private def m76 : Value sourceTheory.sig := .app "MAC" [m73, m74] (by decide)
private def m77 : Value sourceTheory.sig := .app "pair" [m65, m75] (by decide)
private def m78 : Value sourceTheory.sig := .app "pair" [m76, m77] (by decide)
private def m79 : Value sourceTheory.sig := .app "pair" [m41, m62] (by decide)
private def m80 : Value sourceTheory.sig := .app "pair" [m69, m78] (by decide)
private def m81 : Value sourceTheory.sig := .app "pair" [m79, m80] (by decide)
private def m82 : Value sourceTheory.sig := .app "pair" [m40, m81] (by decide)
private def m83 : Value sourceTheory.sig := .app "pair" [m70, m82] (by decide)
private def m84 : Value sourceTheory.sig := .pub "$Terminal.2"
private def m85 : Value sourceTheory.sig := .fresh 59
private def m86 : Value sourceTheory.sig := .pub "Visa"
private def m87 : Value sourceTheory.sig := .pub "1"
private def m88 : Value sourceTheory.sig := .app "pair" [m86, m87] (by decide)
private def m89 : Value sourceTheory.sig := .app "pair" [m85, m88] (by decide)
private def m90 : Value sourceTheory.sig := .app "pair" [m69, m0] (by decide)
private def m91 : Value sourceTheory.sig := .app "pair" [m76, m90] (by decide)
private def m92 : Value sourceTheory.sig := .app "pair" [m68, m91] (by decide)
private def m93 : Value sourceTheory.sig := .app "pair" [m19, m92] (by decide)
private def m94 : Value sourceTheory.sig := .app "pair" [m64, m93] (by decide)
private def m95 : Value sourceTheory.sig := .app "pair" [m70, m94] (by decide)
private def m96 : Value sourceTheory.sig := .app "pair" [m41, m95] (by decide)
private def m97 : Value sourceTheory.sig := .pub "Amount"
private def m98 : Value sourceTheory.sig := .app "pair" [m9, m97] (by decide)
private def m99 : Value sourceTheory.sig := .pub "Card"
private def m100 : Value sourceTheory.sig := .app "pair" [m33, m99] (by decide)
private def m101 : Value sourceTheory.sig := .app "pair" [m41, m100] (by decide)
private def m102 : Value sourceTheory.sig := .pub "Bank"
private def m103 : Value sourceTheory.sig := .app "pair" [m68, m102] (by decide)
private def m104 : Value sourceTheory.sig := .app "pair" [m41, m103] (by decide)
private def m105 : Value sourceTheory.sig := .pub "Create_Terminal"
private def m106 : Value sourceTheory.sig := .pub "Terminal_Sends_GPO_AnyValue_AnyMode_Visa"
private def m107 : Value sourceTheory.sig := .pub "computeCVR"
private def m108 : Value sourceTheory.sig := .pub "Create_Card_Visa"
private def m109 : Value sourceTheory.sig := .pub "Card_Responds_To_GPO_EMV_Visa_NoCheck"
private def m110 : Value sourceTheory.sig := .pub "Terminal_Receives_Records_EMV_Visa"
private def m111 : Value sourceTheory.sig := .pub "$Terminal.1"
private def m112 : Value sourceTheory.sig := .pub "Terminal"
private def m113 : Value sourceTheory.sig := .pub "CA"
private def m114 : Value sourceTheory.sig := .pub "Zero"

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ -- ValueSelector
    GroundBindings.protocolStep sourceTheory 16 (by decide) {},
    -- ValueSelector
    GroundBindings.protocolStep sourceTheory 16 (by decide) {},
    -- ModeSelector
    GroundBindings.protocolStep sourceTheory 17 (by decide) {},
    -- Create_Terminal
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        messages := [("mode", m0), ("optBytes", m1), ("val1", m2), ("val2", m3)],
        publicNames := [("Terminal", "$Terminal")] },
    -- Generate_Amount_High
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        publicNames := [("amount", "$amount")] },
    fresh sourceTheory 14,
    -- Terminal_Sends_GPO_AnyValue_AnyMode_Visa
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
        fresh := [("UN", 14)],
        messages := [("cty", m4), ("curr", m5), ("mode", m0), ("optBytes", m1), ("value", m6)],
        publicNames := [("Terminal", "$Terminal.1"), ("amount", "$amount")] },
    publicName sourceTheory "NoMagicBytes",
    publicName sourceTheory "GET_PROCESSING_OPTIONS",
    publicName sourceTheory "ARQC",
    publicName sourceTheory "$amount",
    publicName sourceTheory "High",
    publicName sourceTheory "a",
    construct sourceTheory "country" [m2] (by decide +kernel),
    publicName sourceTheory "b",
    construct sourceTheory "currency" [m3] (by decide +kernel),
    publicName sourceTheory "YYMMDD",
    publicName sourceTheory "Purchase",
    observe sourceTheory m21,
    construct sourceTheory "snd" [m21] (by decide +kernel),
    construct sourceTheory "snd" [m20] (by decide +kernel),
    construct sourceTheory "snd" [m19] (by decide +kernel),
    construct sourceTheory "snd" [m18] (by decide +kernel),
    construct sourceTheory "snd" [m17] (by decide +kernel),
    construct sourceTheory "snd" [m16] (by decide +kernel),
    construct sourceTheory "snd" [m15] (by decide +kernel),
    construct sourceTheory "snd" [m14] (by decide +kernel),
    construct sourceTheory "snd" [m13] (by decide +kernel),
    send sourceTheory m21,
    -- computeCVR_NonTransport_High
    GroundBindings.protocolStep sourceTheory 21 (by decide) {
        messages := [("TTQ", m8), ("UN", m12), ("country", m4), ("currency", m5), ("date", m10), ("typeP", m11)],
        publicNames := [("amount", "$amount")] },
    fresh sourceTheory 24,
    -- Create_CA
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("privkCA", 24)],
        publicNames := [("CA", "$CA")] },
    fresh sourceTheory 29,
    -- Create_Bank
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("privkBank", 29), ("privkCA", 24)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA")] },
    fresh sourceTheory 35,
    fresh sourceTheory 36,
    fresh sourceTheory 37,
    fresh sourceTheory 38,
    -- Create_Card_Visa
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
        fresh := [("MK", 38), ("PAN", 35), ("expDate", 36), ("privkBank", 29), ("privkCard", 37)],
        messages := [("certBank", m32)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA")] },
    fresh sourceTheory 48,
    -- Generate_ATC
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("ATC", 48)] },
    -- Card_Responds_To_GPO_EMV_Visa_Apple
    GroundBindings.protocolStep sourceTheory 23 (by decide) {
        fresh := [("MK", 38), ("PAN", 35), ("expDate", 36), ("privkCard", 37)],
        messages := [("ATC", m33), ("CDCVM_noCDCVM", m34), ("TTQ", m8), ("UN", m12), ("country", m4), ("currency", m5), ("date", m10), ("perceivedAppMode", m0), ("typeP", m11), ("value", m6), ("valueType", m6)],
        publicNames := [("Bank", "$Bank"), ("amount", "$amount"), ("furtherData", "$furtherData")] },
    -- Compromise_Bank_Card_ShK
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("MK", 38), ("PAN", 35)],
        publicNames := [("Bank", "$Bank")] },
    publicName sourceTheory "EMV",
    publicName sourceTheory "?furtherData.1",
    construct sourceTheory "pair" [m35, m36] (by decide +kernel),
    publicName sourceTheory "AFL",
    observe sourceTheory m61,
    construct sourceTheory "snd" [m61] (by decide +kernel),
    construct sourceTheory "snd" [m60] (by decide +kernel),
    construct sourceTheory "fst" [m59] (by decide +kernel),
    construct sourceTheory "fst" [m43] (by decide +kernel),
    publicName sourceTheory "?expDate.1",
    construct sourceTheory "pair" [m41, m62] (by decide +kernel),
    publicName sourceTheory "IADmobile",
    publicName sourceTheory "?CID",
    publicName sourceTheory "Auth",
    publicName sourceTheory "?cardValue",
    construct sourceTheory "pair" [m34, m63] (by decide +kernel),
    publicName sourceTheory "nontransport",
    construct sourceTheory "pair" [m64, m0] (by decide +kernel),
    construct sourceTheory "pair" [m65, m66] (by decide +kernel),
    construct sourceTheory "pair" [m44, m67] (by decide +kernel),
    observe sourceTheory m49,
    publicName sourceTheory "?ATC.1",
    construct sourceTheory "f" [m49, m68] (by decide +kernel),
    construct sourceTheory "pair" [m68, m69] (by decide +kernel),
    construct sourceTheory "pair" [m70, m71] (by decide +kernel),
    construct sourceTheory "pair" [m19, m72] (by decide +kernel),
    construct sourceTheory "MAC" [m73, m74] (by decide +kernel),
    construct sourceTheory "pair" [m68, m34] (by decide +kernel),
    construct sourceTheory "pair" [m65, m75] (by decide +kernel),
    construct sourceTheory "pair" [m76, m77] (by decide +kernel),
    construct sourceTheory "pair" [m69, m78] (by decide +kernel),
    construct sourceTheory "pair" [m79, m80] (by decide +kernel),
    construct sourceTheory "pair" [m40, m81] (by decide +kernel),
    construct sourceTheory "pair" [m70, m82] (by decide +kernel),
    send sourceTheory m83,
    fresh sourceTheory 59,
    -- NonTransportTerminal_Receives_Records_EMV_Visa
    GroundBindings.protocolStep sourceTheory 25 (by decide) {
        fresh := [("UN", 14), ("channelID", 59)],
        messages := [("AC", m76), ("ATC", m68), ("CDCVM_noCDCVM", m34), ("CID", m65), ("CTQ", m34), ("PAN", m41), ("TTQ", m8), ("amount", m9), ("cty", m4), ("curr", m5), ("date", m10), ("expDate", m62), ("furtherData", m36), ("mode", m0), ("perceivedAppMode", m0), ("pubkBank", m25), ("sign2", m31), ("typeP", m11), ("value", m6), ("valueType", m63)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA"), ("Terminal", "$Terminal.2")] },
    -- Terminal_Bank_Network
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("R", m23), ("S", m84), ("channelID", m89), ("msg", m96)] },
    -- Bank_ChecksMCC_noCheckCVR
    GroundBindings.protocolStep sourceTheory 31 (by decide) {
        fresh := [("MK", 38), ("PAN", 35)],
        messages := [("AC", m76), ("AIP", m70), ("ATC", m68), ("CID", m65), ("CVM", m64), ("MCC", m0), ("UN", m12), ("amount", m9), ("cardValidation", m34), ("cardValue", m63), ("channelID", m85), ("cty", m4), ("curr", m5), ("date", m10), ("format", m0), ("typeP", m11), ("value", m6)],
        publicNames := [("Bank", "$Bank"), ("Terminal", "$Terminal.2")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Bank_Got_AC_Simple {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Bank_Got_AC_Simple" xs q) :
    (q = 82 ∧ xs = [cls m41.term, cls m19.term, cls m0.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(82, [m41.term, m19.term, m0.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Card_PostGPO {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Card_PostGPO" xs q) :
    (q = 42 ∧ xs = [cls m41.term, cls m19.term, cls m6.term, cls m0.term, cls m34.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(42, [m41.term, m19.term, m6.term, m0.term, m34.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ComputeCVR {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ComputeCVR" xs q) :
    (q = 30 ∧ xs = [cls m6.term, cls m0.term, cls m34.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(30, [m6.term, m0.term, m34.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Once {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Once" xs q) :
    (q = 5 ∧ xs = [cls m98.term]) ∨
    (q = 32 ∧ xs = [cls m26.term]) ∨
    (q = 34 ∧ xs = [cls m23.term]) ∨
    (q = 42 ∧ xs = [cls m101.term]) ∨
    (q = 82 ∧ xs = [cls m104.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(5, [m98.term]), (32, [m26.term]), (34, [m23.term]), (42, [m101.term]), (82, [m104.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))

private theorem possibilities_OnlyOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyOnce" xs q) :
    (q = 4 ∧ xs = [cls m105.term]) ∨
    (q = 7 ∧ xs = [cls m106.term]) ∨
    (q = 30 ∧ xs = [cls m107.term]) ∨
    (q = 39 ∧ xs = [cls m108.term]) ∨
    (q = 42 ∧ xs = [cls m109.term]) ∨
    (q = 80 ∧ xs = [cls m110.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(4, [m105.term]), (7, [m106.term]), (30, [m107.term]), (39, [m108.term]), (42, [m109.term]), (80, [m110.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))

private theorem possibilities_Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1 {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1" xs q) :
    (q = 7 ∧ xs = [cls m0.term, cls m6.term, cls m0.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(7, [m0.term, m6.term, m0.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Role {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Role" xs q) :
    (q = 7 ∧ xs = [cls m111.term, cls m112.term]) ∨
    (q = 32 ∧ xs = [cls m26.term, cls m113.term]) ∨
    (q = 34 ∧ xs = [cls m23.term, cls m102.term]) ∨
    (q = 39 ∧ xs = [cls m41.term, cls m99.term]) ∨
    (q = 42 ∧ xs = [cls m41.term, cls m99.term]) ∨
    (q = 80 ∧ xs = [cls m84.term, cls m112.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(7, [m111.term, m112.term]), (32, [m26.term, m113.term]), (34, [m23.term, m102.term]), (39, [m41.term, m99.term]), (42, [m41.term, m99.term]), (80, [m84.term, m112.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))

private theorem possibilities_Terminal_AC_in {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Terminal_AC_in" xs q) :
    (q = 80 ∧ xs = [cls m19.term, cls m0.term, cls m6.term, cls m34.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(80, [m19.term, m0.term, m6.term, m34.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Terminal_Created {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Terminal_Created" xs q) :
    (q = 4 ∧ xs = [cls m4.term, cls m5.term, cls m0.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(4, [m4.term, m5.term, m0.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Terminal_TTQ_out {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Terminal_TTQ_out" xs q) :
    (q = 7 ∧ xs = [cls m19.term, cls m0.term, cls m6.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(7, [m19.term, m0.term, m6.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem rowsA_Once {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Once" [a0] q) :
    (q = 5 ∧ a0 = cls m98.term) ∨
    (q = 32 ∧ a0 = cls m26.term) ∨
    (q = 34 ∧ a0 = cls m23.term) ∨
    (q = 42 ∧ a0 = cls m101.term) ∨
    (q = 82 ∧ a0 = cls m104.term) := by
  rcases possibilities_Once h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; exact Or.inl ⟨hq, e0⟩
  · injection hx with e0 hx; exact Or.inr (Or.inl ⟨hq, e0⟩)
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0⟩))))

private theorem rowsA_OnlyOnce {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "OnlyOnce" [a0] q) :
    (q = 4 ∧ a0 = cls m105.term) ∨
    (q = 7 ∧ a0 = cls m106.term) ∨
    (q = 30 ∧ a0 = cls m107.term) ∨
    (q = 39 ∧ a0 = cls m108.term) ∨
    (q = 42 ∧ a0 = cls m109.term) ∨
    (q = 80 ∧ a0 = cls m110.term) := by
  rcases possibilities_OnlyOnce h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; exact Or.inl ⟨hq, e0⟩
  · injection hx with e0 hx; exact Or.inr (Or.inl ⟨hq, e0⟩)
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0⟩)))))

private theorem rowsA_Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1 {q : Rat} {a0 a1 a2 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1" [a0, a1, a2] q) :
    (q = 7 ∧ a0 = cls m0.term ∧ a1 = cls m6.term ∧ a2 = cls m0.term) := by
  rcases possibilities_Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1 h with ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact ⟨hq, e0, e1, e2⟩

private theorem rowsA_Role {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Role" [a0, a1] q) :
    (q = 7 ∧ a0 = cls m111.term ∧ a1 = cls m112.term) ∨
    (q = 32 ∧ a0 = cls m26.term ∧ a1 = cls m113.term) ∨
    (q = 34 ∧ a0 = cls m23.term ∧ a1 = cls m102.term) ∨
    (q = 39 ∧ a0 = cls m41.term ∧ a1 = cls m99.term) ∨
    (q = 42 ∧ a0 = cls m41.term ∧ a1 = cls m99.term) ∨
    (q = 80 ∧ a0 = cls m84.term ∧ a1 = cls m112.term) := by
  rcases possibilities_Role h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inl ⟨hq, e0, e1⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inl ⟨hq, e0, e1⟩)
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0, e1⟩)))))

private theorem law_Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1 : Models sourceTheory.sig (actionsTrace witness) Mobile_Visa_EMV_with_MagicBytes.Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1.deep := by
  intro θ _
  change (∀ (msg_x_1 : Message), InDomain sourceTheory.sig .msg msg_x_1 → (∀ (msg_x_2 : Message), InDomain sourceTheory.sig .msg msg_x_2 → (∀ (msg_x_3 : Message), InDomain sourceTheory.sig .msg msg_x_3 → (∀ (time_NOW : Rat), ((observed "Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1" [cls msg_x_1, cls msg_x_2, cls msg_x_3] time_NOW) → (((EqE sourceTheory.sig.equations msg_x_1 (.pub "nontransport".toUTF8)) ∧ (¬ (EqE sourceTheory.sig.equations msg_x_2 (.pub "Zero".toUTF8)))) ∨ (EqE sourceTheory.sig.equations msg_x_3 (.pub "transport".toUTF8))))))))
  intro x_0 _ x_1 _ x_2 _ t_3
  rintro h_4
  rcases rowsA_Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1 h_4 with ⟨rfl, e_5, e_6, e_7⟩
  refine Or.inl ?_
  refine ⟨?_, ?_⟩
  · exact Msg.cls_eq_iff.mp (e_5.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m0.term = rep.repr (.pub "nontransport".toUTF8))).trans (rep.sound _))))
  · intro h_8
    exact absurd (e_6.symm.trans (Msg.cls_eq_iff.mpr h_8)) (distinctFreeMessages m6.term m114.term (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem law_Restr_Card_Responds_To_GPO_EMV_Visa_Samsung_1 : Models sourceTheory.sig (actionsTrace witness) Mobile_Visa_EMV_with_MagicBytes.Restr_Card_Responds_To_GPO_EMV_Visa_Samsung_1.deep := by
  intro θ _
  change (∀ (msg_x_1 : Message), InDomain sourceTheory.sig .msg msg_x_1 → (∀ (msg_x_2 : Message), InDomain sourceTheory.sig .msg msg_x_2 → (∀ (msg_x_3 : Message), InDomain sourceTheory.sig .msg msg_x_3 → (∀ (msg_x_4 : Message), InDomain sourceTheory.sig .msg msg_x_4 → (∀ (msg_x_5 : Message), InDomain sourceTheory.sig .msg msg_x_5 → (∀ (msg_x_6 : Message), InDomain sourceTheory.sig .msg msg_x_6 → (∀ (msg_x_7 : Message), InDomain sourceTheory.sig .msg msg_x_7 → (∀ (msg_x_8 : Message), InDomain sourceTheory.sig .msg msg_x_8 → (∀ (msg_x_9 : Message), InDomain sourceTheory.sig .msg msg_x_9 → (∀ (time_NOW : Rat), ((observed "Restr_Card_Responds_To_GPO_EMV_Visa_Samsung_1" [cls msg_x_1, cls msg_x_2, cls msg_x_3, cls msg_x_4, cls msg_x_5, cls msg_x_6, cls msg_x_7, cls msg_x_8, cls msg_x_9] time_NOW) → (((EqE sourceTheory.sig.equations msg_x_1 (.pub "noAuth".toUTF8)) ∧ ((EqE sourceTheory.sig.equations msg_x_2 (.pub "transport".toUTF8)) ∧ (EqE sourceTheory.sig.equations msg_x_3 (.pub "Zero".toUTF8)))) ∨ (((EqE sourceTheory.sig.equations msg_x_4 (.pub "noAuth".toUTF8)) ∧ ((EqE sourceTheory.sig.equations msg_x_5 (.pub "nontransport".toUTF8)) ∧ (EqE sourceTheory.sig.equations msg_x_6 (.pub "Low".toUTF8)))) ∨ ((EqE sourceTheory.sig.equations msg_x_7 (.pub "Auth".toUTF8)) ∧ ((EqE sourceTheory.sig.equations msg_x_8 (.pub "nontransport".toUTF8)) ∧ (EqE sourceTheory.sig.equations msg_x_9 (.pub "High".toUTF8)))))))))))))))))
  intro x_9 _ x_10 _ x_11 _ x_12 _ x_13 _ x_14 _ x_15 _ x_16 _ x_17 _ t_18
  rintro h_19
  exact (absent (steps := witness) (f := _) (by rfl) h_19).elim

private theorem law_Restr_Bank_checkCVR_noCheckMCC_1 : Models sourceTheory.sig (actionsTrace witness) Mobile_Visa_EMV_with_MagicBytes.Restr_Bank_checkCVR_noCheckMCC_1.deep := by
  intro θ _
  change (∀ (msg_x_1 : Message), InDomain sourceTheory.sig .msg msg_x_1 → (∀ (msg_x_2 : Message), InDomain sourceTheory.sig .msg msg_x_2 → (∀ (msg_x_3 : Message), InDomain sourceTheory.sig .msg msg_x_3 → (∀ (msg_x_4 : Message), InDomain sourceTheory.sig .msg msg_x_4 → (∀ (time_NOW : Rat), ((observed "Restr_Bank_checkCVR_noCheckMCC_1" [cls msg_x_1, cls msg_x_2, cls msg_x_3, cls msg_x_4] time_NOW) → (((EqE sourceTheory.sig.equations msg_x_1 (.pub "transport".toUTF8)) ∧ (EqE sourceTheory.sig.equations msg_x_2 (.pub "noAuth".toUTF8))) ∨ ((EqE sourceTheory.sig.equations msg_x_3 (.pub "nontransport".toUTF8)) ∧ (EqE sourceTheory.sig.equations msg_x_4 (.pub "Auth".toUTF8))))))))))
  intro x_20 _ x_21 _ x_22 _ x_23 _ t_24
  rintro h_25
  exact (absent (steps := witness) (f := _) (by rfl) h_25).elim

private theorem law_equal : Models sourceTheory.sig (actionsTrace witness) Mobile_Visa_EMV_with_MagicBytes.equal.deep := by
  intro θ _
  change (∀ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a → (∀ (msg_b : Message), InDomain sourceTheory.sig .msg msg_b → (∀ (time_i : Rat), ((observed "Eq" [cls msg_a, cls msg_b] time_i) → (EqE sourceTheory.sig.equations msg_a msg_b)))))
  intro x _ y _ t seen
  exact equality_of_rows rep witness "Eq" (by decide +kernel) x y t seen

private theorem law_not_equal : Models sourceTheory.sig (actionsTrace witness) Mobile_Visa_EMV_with_MagicBytes.not_equal.deep := by
  intro θ _
  change (∀ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a → (∀ (time_i : Rat), ((observed "NEq" [cls msg_a, cls msg_a] time_i) → False)))
  intro x_26 _ t_27
  rintro h_28
  exact (absent (steps := witness) (f := _) (by rfl) h_28).elim

private theorem law_once : Models sourceTheory.sig (actionsTrace witness) Mobile_Visa_EMV_with_MagicBytes.once.deep := by
  intro θ _
  change (∀ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Once" [cls msg_a] time_i) ∧ (observed "Once" [cls msg_a] time_j)) → (time_i = time_j)))))
  intro x_29 _ t_30 t_31
  rintro ⟨h_32, h_33⟩
  rcases rowsA_Once h_32 with ⟨rfl, e_34⟩ | ⟨rfl, e_40⟩ | ⟨rfl, e_46⟩ | ⟨rfl, e_52⟩ | ⟨rfl, e_58⟩
  · rcases rowsA_Once h_33 with ⟨rfl, e_35⟩ | ⟨rfl, e_36⟩ | ⟨rfl, e_37⟩ | ⟨rfl, e_38⟩ | ⟨rfl, e_39⟩
    · decide
    · exact absurd (e_34.symm.trans e_36) (distinctFreeMessages m98.term m26.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_34.symm.trans e_37) (distinctFreeMessages m98.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_34.symm.trans e_38) (distinctFreeMessages m98.term m101.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_34.symm.trans e_39) (distinctFreeMessages m98.term m104.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Once h_33 with ⟨rfl, e_41⟩ | ⟨rfl, e_42⟩ | ⟨rfl, e_43⟩ | ⟨rfl, e_44⟩ | ⟨rfl, e_45⟩
    · exact absurd (e_40.symm.trans e_41) (distinctFreeMessages m26.term m98.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide
    · exact absurd (e_40.symm.trans e_43) (distinctFreeMessages m26.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_40.symm.trans e_44) (distinctFreeMessages m26.term m101.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_40.symm.trans e_45) (distinctFreeMessages m26.term m104.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Once h_33 with ⟨rfl, e_47⟩ | ⟨rfl, e_48⟩ | ⟨rfl, e_49⟩ | ⟨rfl, e_50⟩ | ⟨rfl, e_51⟩
    · exact absurd (e_46.symm.trans e_47) (distinctFreeMessages m23.term m98.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_46.symm.trans e_48) (distinctFreeMessages m23.term m26.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide
    · exact absurd (e_46.symm.trans e_50) (distinctFreeMessages m23.term m101.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_46.symm.trans e_51) (distinctFreeMessages m23.term m104.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Once h_33 with ⟨rfl, e_53⟩ | ⟨rfl, e_54⟩ | ⟨rfl, e_55⟩ | ⟨rfl, e_56⟩ | ⟨rfl, e_57⟩
    · exact absurd (e_52.symm.trans e_53) (distinctFreeMessages m101.term m98.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_52.symm.trans e_54) (distinctFreeMessages m101.term m26.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_52.symm.trans e_55) (distinctFreeMessages m101.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide
    · exact absurd (e_52.symm.trans e_57) (distinctFreeMessages m101.term m104.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Once h_33 with ⟨rfl, e_59⟩ | ⟨rfl, e_60⟩ | ⟨rfl, e_61⟩ | ⟨rfl, e_62⟩ | ⟨rfl, e_63⟩
    · exact absurd (e_58.symm.trans e_59) (distinctFreeMessages m104.term m98.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_58.symm.trans e_60) (distinctFreeMessages m104.term m26.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_58.symm.trans e_61) (distinctFreeMessages m104.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_58.symm.trans e_62) (distinctFreeMessages m104.term m101.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide

private theorem law_unique_role : Models sourceTheory.sig (actionsTrace witness) Mobile_Visa_EMV_with_MagicBytes.unique_role.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (msg_r1 : Message), InDomain sourceTheory.sig .msg msg_r1 → (∀ (msg_r2 : Message), InDomain sourceTheory.sig .msg msg_r2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Role" [cls msg_A, cls msg_r1] time_i) ∧ (observed "Role" [cls msg_A, cls msg_r2] time_j)) → (EqE sourceTheory.sig.equations msg_r1 msg_r2)))))))
  intro x_64 _ x_65 _ x_66 _ t_67 t_68
  rintro ⟨h_69, h_70⟩
  rcases rowsA_Role h_69 with ⟨rfl, e_71, e_72⟩ | ⟨rfl, e_85, e_86⟩ | ⟨rfl, e_99, e_100⟩ | ⟨rfl, e_113, e_114⟩ | ⟨rfl, e_127, e_128⟩ | ⟨rfl, e_141, e_142⟩
  · rcases rowsA_Role h_70 with ⟨rfl, e_73, e_74⟩ | ⟨rfl, e_75, e_76⟩ | ⟨rfl, e_77, e_78⟩ | ⟨rfl, e_79, e_80⟩ | ⟨rfl, e_81, e_82⟩ | ⟨rfl, e_83, e_84⟩
    · exact Msg.cls_eq_iff.mp (e_72.trans e_74.symm)
    · exact absurd (e_71.symm.trans e_75) (distinctFreeMessages m111.term m26.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_71.symm.trans e_77) (distinctFreeMessages m111.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_71.symm.trans e_79) (distinctFreeMessages m111.term m41.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_71.symm.trans e_81) (distinctFreeMessages m111.term m41.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_71.symm.trans e_83) (distinctFreeMessages m111.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_70 with ⟨rfl, e_87, e_88⟩ | ⟨rfl, e_89, e_90⟩ | ⟨rfl, e_91, e_92⟩ | ⟨rfl, e_93, e_94⟩ | ⟨rfl, e_95, e_96⟩ | ⟨rfl, e_97, e_98⟩
    · exact absurd (e_85.symm.trans e_87) (distinctFreeMessages m26.term m111.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_86.trans e_90.symm)
    · exact absurd (e_85.symm.trans e_91) (distinctFreeMessages m26.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_85.symm.trans e_93) (distinctFreeMessages m26.term m41.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_85.symm.trans e_95) (distinctFreeMessages m26.term m41.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_85.symm.trans e_97) (distinctFreeMessages m26.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_70 with ⟨rfl, e_101, e_102⟩ | ⟨rfl, e_103, e_104⟩ | ⟨rfl, e_105, e_106⟩ | ⟨rfl, e_107, e_108⟩ | ⟨rfl, e_109, e_110⟩ | ⟨rfl, e_111, e_112⟩
    · exact absurd (e_99.symm.trans e_101) (distinctFreeMessages m23.term m111.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_99.symm.trans e_103) (distinctFreeMessages m23.term m26.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_100.trans e_106.symm)
    · exact absurd (e_99.symm.trans e_107) (distinctFreeMessages m23.term m41.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_99.symm.trans e_109) (distinctFreeMessages m23.term m41.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_99.symm.trans e_111) (distinctFreeMessages m23.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_70 with ⟨rfl, e_115, e_116⟩ | ⟨rfl, e_117, e_118⟩ | ⟨rfl, e_119, e_120⟩ | ⟨rfl, e_121, e_122⟩ | ⟨rfl, e_123, e_124⟩ | ⟨rfl, e_125, e_126⟩
    · exact absurd (e_113.symm.trans e_115) (distinctFreeMessages m41.term m111.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_113.symm.trans e_117) (distinctFreeMessages m41.term m26.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_113.symm.trans e_119) (distinctFreeMessages m41.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_114.trans e_122.symm)
    · exact Msg.cls_eq_iff.mp (e_114.trans e_124.symm)
    · exact absurd (e_113.symm.trans e_125) (distinctFreeMessages m41.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_70 with ⟨rfl, e_129, e_130⟩ | ⟨rfl, e_131, e_132⟩ | ⟨rfl, e_133, e_134⟩ | ⟨rfl, e_135, e_136⟩ | ⟨rfl, e_137, e_138⟩ | ⟨rfl, e_139, e_140⟩
    · exact absurd (e_127.symm.trans e_129) (distinctFreeMessages m41.term m111.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_127.symm.trans e_131) (distinctFreeMessages m41.term m26.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_127.symm.trans e_133) (distinctFreeMessages m41.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_128.trans e_136.symm)
    · exact Msg.cls_eq_iff.mp (e_128.trans e_138.symm)
    · exact absurd (e_127.symm.trans e_139) (distinctFreeMessages m41.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_70 with ⟨rfl, e_143, e_144⟩ | ⟨rfl, e_145, e_146⟩ | ⟨rfl, e_147, e_148⟩ | ⟨rfl, e_149, e_150⟩ | ⟨rfl, e_151, e_152⟩ | ⟨rfl, e_153, e_154⟩
    · exact absurd (e_141.symm.trans e_143) (distinctFreeMessages m84.term m111.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_141.symm.trans e_145) (distinctFreeMessages m84.term m26.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_141.symm.trans e_147) (distinctFreeMessages m84.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_141.symm.trans e_149) (distinctFreeMessages m84.term m41.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_141.symm.trans e_151) (distinctFreeMessages m84.term m41.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_142.trans e_154.symm)

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [Mobile_Visa_EMV_with_MagicBytes.Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1.deep, Mobile_Visa_EMV_with_MagicBytes.Restr_Card_Responds_To_GPO_EMV_Visa_Samsung_1.deep, Mobile_Visa_EMV_with_MagicBytes.Restr_Bank_checkCVR_noCheckMCC_1.deep, Mobile_Visa_EMV_with_MagicBytes.equal.deep, Mobile_Visa_EMV_with_MagicBytes.not_equal.deep, Mobile_Visa_EMV_with_MagicBytes.once.deep, Mobile_Visa_EMV_with_MagicBytes.unique_role.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact law_Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1
  · exact law_Restr_Card_Responds_To_GPO_EMV_Visa_Samsung_1
  · exact law_Restr_Bank_checkCVR_noCheckMCC_1
  · exact law_equal
  · exact law_not_equal
  · exact law_once
  · exact law_unique_role

theorem proof : Mobile_Visa_EMV_with_MagicBytes.correctness_general := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  change (∃ (msg_cty : Message), InDomain sourceTheory.sig .msg msg_cty ∧ (∃ (msg_curr : Message), InDomain sourceTheory.sig .msg msg_curr ∧ (∃ (msg_mode : Message), InDomain sourceTheory.sig .msg msg_mode ∧ (∃ (msg_appMode : Message), InDomain sourceTheory.sig .msg msg_appMode ∧ (∃ (msg_PAN : Message), InDomain sourceTheory.sig .msg msg_PAN ∧ (∃ (msg_PDOL : Message), InDomain sourceTheory.sig .msg msg_PDOL ∧ (∃ (msg_value : Message), InDomain sourceTheory.sig .msg msg_value ∧ (∃ (msg_CDCVM_noCDCVM : Message), InDomain sourceTheory.sig .msg msg_CDCVM_noCDCVM ∧ (∃ (msg_mcc : Message), InDomain sourceTheory.sig .msg msg_mcc ∧ (∃ (time_t01 : Rat), (∃ (time_t02 : Rat), (∃ (time_t03 : Rat), (∃ (time_t04 : Rat), (∃ (time_t05 : Rat), (∃ (time_t06 : Rat), ((observed "Terminal_Created" [cls msg_cty, cls msg_curr, cls msg_mode] time_t01) ∧ ((observed "Terminal_TTQ_out" [cls msg_PDOL, cls msg_mode, cls msg_value] time_t02) ∧ ((observed "ComputeCVR" [cls msg_value, cls msg_appMode, cls msg_CDCVM_noCDCVM] time_t03) ∧ ((observed "Card_PostGPO" [cls msg_PAN, cls msg_PDOL, cls msg_value, cls msg_appMode, cls msg_CDCVM_noCDCVM] time_t04) ∧ ((observed "Terminal_AC_in" [cls msg_PDOL, cls msg_mode, cls msg_value, cls msg_CDCVM_noCDCVM] time_t05) ∧ ((observed "Bank_Got_AC_Simple" [cls msg_PAN, cls msg_PDOL, cls msg_mcc] time_t06) ∧ ((time_t01 < time_t02) ∧ ((time_t02 < time_t03) ∧ ((time_t03 < time_t04) ∧ ((time_t04 < time_t05) ∧ ((time_t05 < time_t06) ∧ ((EqE sourceTheory.sig.equations msg_mode msg_appMode) ∧ ((EqE sourceTheory.sig.equations msg_mode msg_mcc) ∧ (∀ (msg_event : Message), InDomain sourceTheory.sig .msg msg_event → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyOnce" [cls msg_event] time_i) ∧ (observed "OnlyOnce" [cls msg_event] time_j)) → (time_i = time_j)))))))))))))))))))))))))))))))))
  refine ⟨m4.term, m4.built, m5.term, m5.built, m0.term, m0.built, m0.term, m0.built, m41.term, m41.built, m19.term, m19.built, m6.term, m6.built, m34.term, m34.built, m0.term, m0.built, 4, 7, 30, 42, 80, 82, ?_⟩
  refine ⟨?_, ?_⟩
  · exact (hasAction_sound (i := 3) (rep := rep) («as» := witness) (name := "Terminal_Created") (args := [m4.term, m5.term, m0.term]) (by decide +kernel))
  · refine ⟨?_, ?_⟩
    · exact (hasAction_sound (i := 6) (rep := rep) («as» := witness) (name := "Terminal_TTQ_out") (args := [m19.term, m0.term, m6.term]) (by decide +kernel))
    · refine ⟨?_, ?_⟩
      · exact (hasAction_sound (i := 29) (rep := rep) («as» := witness) (name := "ComputeCVR") (args := [m6.term, m0.term, m34.term]) (by decide +kernel))
      · refine ⟨?_, ?_⟩
        · exact (hasAction_sound (i := 41) (rep := rep) («as» := witness) (name := "Card_PostGPO") (args := [m41.term, m19.term, m6.term, m0.term, m34.term]) (by decide +kernel))
        · refine ⟨?_, ?_⟩
          · exact (hasAction_sound (i := 79) (rep := rep) («as» := witness) (name := "Terminal_AC_in") (args := [m19.term, m0.term, m6.term, m34.term]) (by decide +kernel))
          · refine ⟨?_, ?_⟩
            · exact (hasAction_sound (i := 81) (rep := rep) («as» := witness) (name := "Bank_Got_AC_Simple") (args := [m41.term, m19.term, m0.term]) (by decide +kernel))
            · refine ⟨?_, ?_⟩
              · decide
              · refine ⟨?_, ?_⟩
                · decide
                · refine ⟨?_, ?_⟩
                  · decide
                  · refine ⟨?_, ?_⟩
                    · decide
                    · refine ⟨?_, ?_⟩
                      · decide
                      · refine ⟨?_, ?_⟩
                        · exact EqE.refl _
                        · refine ⟨?_, ?_⟩
                          · exact EqE.refl _
                          · intro x_155 _ t_156 t_157
                            rintro ⟨h_158, h_159⟩
                            rcases rowsA_OnlyOnce h_158 with ⟨rfl, e_160⟩ | ⟨rfl, e_167⟩ | ⟨rfl, e_174⟩ | ⟨rfl, e_181⟩ | ⟨rfl, e_188⟩ | ⟨rfl, e_195⟩
                            · rcases rowsA_OnlyOnce h_159 with ⟨rfl, e_161⟩ | ⟨rfl, e_162⟩ | ⟨rfl, e_163⟩ | ⟨rfl, e_164⟩ | ⟨rfl, e_165⟩ | ⟨rfl, e_166⟩
                              · decide
                              · exact absurd (e_160.symm.trans e_162) (distinctFreeMessages m105.term m106.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                              · exact absurd (e_160.symm.trans e_163) (distinctFreeMessages m105.term m107.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                              · exact absurd (e_160.symm.trans e_164) (distinctFreeMessages m105.term m108.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                              · exact absurd (e_160.symm.trans e_165) (distinctFreeMessages m105.term m109.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                              · exact absurd (e_160.symm.trans e_166) (distinctFreeMessages m105.term m110.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                            · rcases rowsA_OnlyOnce h_159 with ⟨rfl, e_168⟩ | ⟨rfl, e_169⟩ | ⟨rfl, e_170⟩ | ⟨rfl, e_171⟩ | ⟨rfl, e_172⟩ | ⟨rfl, e_173⟩
                              · exact absurd (e_167.symm.trans e_168) (distinctFreeMessages m106.term m105.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                              · decide
                              · exact absurd (e_167.symm.trans e_170) (distinctFreeMessages m106.term m107.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                              · exact absurd (e_167.symm.trans e_171) (distinctFreeMessages m106.term m108.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                              · exact absurd (e_167.symm.trans e_172) (distinctFreeMessages m106.term m109.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                              · exact absurd (e_167.symm.trans e_173) (distinctFreeMessages m106.term m110.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                            · rcases rowsA_OnlyOnce h_159 with ⟨rfl, e_175⟩ | ⟨rfl, e_176⟩ | ⟨rfl, e_177⟩ | ⟨rfl, e_178⟩ | ⟨rfl, e_179⟩ | ⟨rfl, e_180⟩
                              · exact absurd (e_174.symm.trans e_175) (distinctFreeMessages m107.term m105.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                              · exact absurd (e_174.symm.trans e_176) (distinctFreeMessages m107.term m106.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                              · decide
                              · exact absurd (e_174.symm.trans e_178) (distinctFreeMessages m107.term m108.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                              · exact absurd (e_174.symm.trans e_179) (distinctFreeMessages m107.term m109.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                              · exact absurd (e_174.symm.trans e_180) (distinctFreeMessages m107.term m110.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                            · rcases rowsA_OnlyOnce h_159 with ⟨rfl, e_182⟩ | ⟨rfl, e_183⟩ | ⟨rfl, e_184⟩ | ⟨rfl, e_185⟩ | ⟨rfl, e_186⟩ | ⟨rfl, e_187⟩
                              · exact absurd (e_181.symm.trans e_182) (distinctFreeMessages m108.term m105.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                              · exact absurd (e_181.symm.trans e_183) (distinctFreeMessages m108.term m106.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                              · exact absurd (e_181.symm.trans e_184) (distinctFreeMessages m108.term m107.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                              · decide
                              · exact absurd (e_181.symm.trans e_186) (distinctFreeMessages m108.term m109.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                              · exact absurd (e_181.symm.trans e_187) (distinctFreeMessages m108.term m110.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                            · rcases rowsA_OnlyOnce h_159 with ⟨rfl, e_189⟩ | ⟨rfl, e_190⟩ | ⟨rfl, e_191⟩ | ⟨rfl, e_192⟩ | ⟨rfl, e_193⟩ | ⟨rfl, e_194⟩
                              · exact absurd (e_188.symm.trans e_189) (distinctFreeMessages m109.term m105.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                              · exact absurd (e_188.symm.trans e_190) (distinctFreeMessages m109.term m106.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                              · exact absurd (e_188.symm.trans e_191) (distinctFreeMessages m109.term m107.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                              · exact absurd (e_188.symm.trans e_192) (distinctFreeMessages m109.term m108.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                              · decide
                              · exact absurd (e_188.symm.trans e_194) (distinctFreeMessages m109.term m110.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                            · rcases rowsA_OnlyOnce h_159 with ⟨rfl, e_196⟩ | ⟨rfl, e_197⟩ | ⟨rfl, e_198⟩ | ⟨rfl, e_199⟩ | ⟨rfl, e_200⟩ | ⟨rfl, e_201⟩
                              · exact absurd (e_195.symm.trans e_196) (distinctFreeMessages m110.term m105.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                              · exact absurd (e_195.symm.trans e_197) (distinctFreeMessages m110.term m106.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                              · exact absurd (e_195.symm.trans e_198) (distinctFreeMessages m110.term m107.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                              · exact absurd (e_195.symm.trans e_199) (distinctFreeMessages m110.term m108.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                              · exact absurd (e_195.symm.trans e_200) (distinctFreeMessages m110.term m109.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                              · decide

#tamarin_check_axioms proof

end Mobile_Visa_EMV_with_MagicBytes.correctness_general
