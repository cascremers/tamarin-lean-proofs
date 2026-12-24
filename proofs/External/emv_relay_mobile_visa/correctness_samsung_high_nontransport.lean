import TamarinDyLean.ProtocolProofs.GroundSingle
import External.emv_relay_mobile_visa.Mobile_Visa.Trace
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace Mobile_Visa_EMV_with_MagicBytes.correctness_samsung_high_nontransport
open Tamarin.Semantics GroundExecution
open Mobile_Visa_EMV_with_MagicBytes

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := Mobile_Visa_EMV_with_MagicBytes.deep

private def m0 : Value sourceTheory.sig := .pub "?typeP"
private def m1 : Value sourceTheory.sig := .pub "?UN"
private def m2 : Value sourceTheory.sig := .pub "?date"
private def m3 : Value sourceTheory.sig := .app "pair" [m0, m1] (by decide)
private def m4 : Value sourceTheory.sig := .pub "?currency"
private def m5 : Value sourceTheory.sig := .app "pair" [m2, m3] (by decide)
private def m6 : Value sourceTheory.sig := .pub "?country"
private def m7 : Value sourceTheory.sig := .app "pair" [m4, m5] (by decide)
private def m8 : Value sourceTheory.sig := .pub "High"
private def m9 : Value sourceTheory.sig := .app "pair" [m6, m7] (by decide)
private def m10 : Value sourceTheory.sig := .pub "$amount"
private def m11 : Value sourceTheory.sig := .app "pair" [m8, m9] (by decide)
private def m12 : Value sourceTheory.sig := .pub "?TTQ"
private def m13 : Value sourceTheory.sig := .app "pair" [m10, m11] (by decide)
private def m14 : Value sourceTheory.sig := .pub "GET_PROCESSING_OPTIONS"
private def m15 : Value sourceTheory.sig := .app "pair" [m12, m13] (by decide)
private def m16 : Value sourceTheory.sig := .pub "NoMagicBytes"
private def m17 : Value sourceTheory.sig := .app "pair" [m14, m15] (by decide)
private def m18 : Value sourceTheory.sig := .app "pair" [m16, m17] (by decide)
private def m19 : Value sourceTheory.sig := .pub "02"
private def m20 : Value sourceTheory.sig := .pub "$Bank"
private def m21 : Value sourceTheory.sig := .fresh 19
private def m22 : Value sourceTheory.sig := .app "pk" [m21] (by decide)
private def m23 : Value sourceTheory.sig := .pub "$CA"
private def m24 : Value sourceTheory.sig := .app "pair" [m22, m23] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m20, m24] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m19, m25] (by decide)
private def m27 : Value sourceTheory.sig := .fresh 14
private def m28 : Value sourceTheory.sig := .app "sign" [m26, m27] (by decide)
private def m29 : Value sourceTheory.sig := .app "pair" [m26, m28] (by decide)
private def m30 : Value sourceTheory.sig := .fresh 8
private def m31 : Value sourceTheory.sig := .pub "Auth"
private def m32 : Value sourceTheory.sig := .pub "nontransport"
private def m33 : Value sourceTheory.sig := .pub "EMV"
private def m34 : Value sourceTheory.sig := .pub "?furtherData.1"
private def m35 : Value sourceTheory.sig := .pub "EMVDDA"
private def m36 : Value sourceTheory.sig := .pub "$furtherData"
private def m37 : Value sourceTheory.sig := .app "pair" [m35, m36] (by decide)
private def m38 : Value sourceTheory.sig := .pub "AFL"
private def m39 : Value sourceTheory.sig := .fresh 25
private def m40 : Value sourceTheory.sig := .fresh 26
private def m41 : Value sourceTheory.sig := .app "pair" [m39, m40] (by decide)
private def m42 : Value sourceTheory.sig := .pub "IADmobile"
private def m43 : Value sourceTheory.sig := .pub "ARQC"
private def m44 : Value sourceTheory.sig := .app "pair" [m31, m8] (by decide)
private def m45 : Value sourceTheory.sig := .app "pair" [m44, m32] (by decide)
private def m46 : Value sourceTheory.sig := .app "pair" [m43, m45] (by decide)
private def m47 : Value sourceTheory.sig := .app "pair" [m42, m46] (by decide)
private def m48 : Value sourceTheory.sig := .fresh 28
private def m49 : Value sourceTheory.sig := .app "f" [m48, m30] (by decide)
private def m50 : Value sourceTheory.sig := .app "pair" [m30, m47] (by decide)
private def m51 : Value sourceTheory.sig := .app "pair" [m37, m50] (by decide)
private def m52 : Value sourceTheory.sig := .app "pair" [m15, m51] (by decide)
private def m53 : Value sourceTheory.sig := .app "MAC" [m49, m52] (by decide)
private def m54 : Value sourceTheory.sig := .app "pair" [m30, m31] (by decide)
private def m55 : Value sourceTheory.sig := .app "pair" [m43, m54] (by decide)
private def m56 : Value sourceTheory.sig := .app "pair" [m53, m55] (by decide)
private def m57 : Value sourceTheory.sig := .app "pair" [m47, m56] (by decide)
private def m58 : Value sourceTheory.sig := .app "pair" [m41, m57] (by decide)
private def m59 : Value sourceTheory.sig := .app "pair" [m38, m58] (by decide)
private def m60 : Value sourceTheory.sig := .app "pair" [m37, m59] (by decide)
private def m61 : Value sourceTheory.sig := .pub "?expDate.1"
private def m62 : Value sourceTheory.sig := .pub "?cardValue"
private def m63 : Value sourceTheory.sig := .app "pair" [m31, m62] (by decide)
private def m64 : Value sourceTheory.sig := .pub "?format"
private def m65 : Value sourceTheory.sig := .pub "?CID"
private def m66 : Value sourceTheory.sig := .app "pair" [m63, m64] (by decide)
private def m67 : Value sourceTheory.sig := .app "pair" [m65, m66] (by decide)
private def m68 : Value sourceTheory.sig := .pub "?ATC.1"
private def m69 : Value sourceTheory.sig := .app "pair" [m68, m31] (by decide)
private def m70 : Value sourceTheory.sig := .pub "?AC"
private def m71 : Value sourceTheory.sig := .app "pair" [m65, m69] (by decide)
private def m72 : Value sourceTheory.sig := .app "pair" [m42, m67] (by decide)
private def m73 : Value sourceTheory.sig := .app "pair" [m70, m71] (by decide)
private def m74 : Value sourceTheory.sig := .app "pair" [m39, m61] (by decide)
private def m75 : Value sourceTheory.sig := .app "pair" [m72, m73] (by decide)
private def m76 : Value sourceTheory.sig := .app "pair" [m74, m75] (by decide)
private def m77 : Value sourceTheory.sig := .app "pair" [m33, m34] (by decide)
private def m78 : Value sourceTheory.sig := .app "pair" [m38, m76] (by decide)
private def m79 : Value sourceTheory.sig := .app "pair" [m77, m78] (by decide)
private def m80 : Value sourceTheory.sig := .pub "a"
private def m81 : Value sourceTheory.sig := .pub "b"
private def m82 : Value sourceTheory.sig := .app "country" [m80] (by decide)
private def m83 : Value sourceTheory.sig := .app "currency" [m81] (by decide)
private def m84 : Value sourceTheory.sig := .pub "$amount.1"
private def m85 : Value sourceTheory.sig := .pub "YYMMDD"
private def m86 : Value sourceTheory.sig := .pub "Purchase"
private def m87 : Value sourceTheory.sig := .pub "$Terminal"
private def m88 : Value sourceTheory.sig := .fresh 57
private def m89 : Value sourceTheory.sig := .pub "Visa"
private def m90 : Value sourceTheory.sig := .pub "1"
private def m91 : Value sourceTheory.sig := .app "pair" [m89, m90] (by decide)
private def m92 : Value sourceTheory.sig := .app "pair" [m88, m91] (by decide)
private def m93 : Value sourceTheory.sig := .fresh 52
private def m94 : Value sourceTheory.sig := .app "pair" [m86, m93] (by decide)
private def m95 : Value sourceTheory.sig := .app "pair" [m85, m94] (by decide)
private def m96 : Value sourceTheory.sig := .app "pair" [m83, m95] (by decide)
private def m97 : Value sourceTheory.sig := .app "pair" [m82, m96] (by decide)
private def m98 : Value sourceTheory.sig := .app "pair" [m8, m97] (by decide)
private def m99 : Value sourceTheory.sig := .app "pair" [m84, m98] (by decide)
private def m100 : Value sourceTheory.sig := .app "pair" [m43, m99] (by decide)
private def m101 : Value sourceTheory.sig := .app "pair" [m72, m32] (by decide)
private def m102 : Value sourceTheory.sig := .app "pair" [m70, m101] (by decide)
private def m103 : Value sourceTheory.sig := .app "pair" [m68, m102] (by decide)
private def m104 : Value sourceTheory.sig := .app "pair" [m100, m103] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m63, m104] (by decide)
private def m106 : Value sourceTheory.sig := .app "pair" [m77, m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "pair" [m39, m106] (by decide)
private def m108 : Value sourceTheory.sig := .pub "samsung"
private def m109 : Value sourceTheory.sig := .pub "Amount"
private def m110 : Value sourceTheory.sig := .app "pair" [m84, m109] (by decide)
private def m111 : Value sourceTheory.sig := .pub "Card"
private def m112 : Value sourceTheory.sig := .app "pair" [m30, m111] (by decide)
private def m113 : Value sourceTheory.sig := .app "pair" [m39, m112] (by decide)
private def m114 : Value sourceTheory.sig := .pub "Bank"
private def m115 : Value sourceTheory.sig := .app "pair" [m68, m114] (by decide)
private def m116 : Value sourceTheory.sig := .app "pair" [m39, m115] (by decide)
private def m117 : Value sourceTheory.sig := .pub "computeCVR"
private def m118 : Value sourceTheory.sig := .pub "Create_Card_Visa"
private def m119 : Value sourceTheory.sig := .pub "Card_Responds_To_GPO_EMV_Visa_NoCheck"
private def m120 : Value sourceTheory.sig := .pub "Create_Terminal"
private def m121 : Value sourceTheory.sig := .pub "Terminal_Sends_GPO_AnyValue_AnyMode_Visa"
private def m122 : Value sourceTheory.sig := .pub "Terminal_Receives_Records_EMV_Visa"
private def m123 : Value sourceTheory.sig := .pub "CA"
private def m124 : Value sourceTheory.sig := .pub "$Terminal.1"
private def m125 : Value sourceTheory.sig := .pub "Terminal"

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "NoMagicBytes",
    publicName sourceTheory "GET_PROCESSING_OPTIONS",
    publicName sourceTheory "?TTQ",
    publicName sourceTheory "$amount",
    publicName sourceTheory "High",
    publicName sourceTheory "?country",
    publicName sourceTheory "?currency",
    publicName sourceTheory "?date",
    publicName sourceTheory "?typeP",
    publicName sourceTheory "?UN",
    construct sourceTheory "pair" [m0, m1] (by decide +kernel),
    construct sourceTheory "pair" [m2, m3] (by decide +kernel),
    construct sourceTheory "pair" [m4, m5] (by decide +kernel),
    construct sourceTheory "pair" [m6, m7] (by decide +kernel),
    construct sourceTheory "pair" [m8, m9] (by decide +kernel),
    construct sourceTheory "pair" [m10, m11] (by decide +kernel),
    construct sourceTheory "pair" [m12, m13] (by decide +kernel),
    construct sourceTheory "pair" [m14, m15] (by decide +kernel),
    construct sourceTheory "pair" [m16, m17] (by decide +kernel),
    send sourceTheory m18,
    -- ModeSelector
    GroundBindings.protocolStep sourceTheory 17 (by decide) {},
    -- computeCVR_NonTransport_High
    GroundBindings.protocolStep sourceTheory 21 (by decide) {
        messages := [("TTQ", m12), ("UN", m1), ("country", m6), ("currency", m4), ("date", m2), ("typeP", m0)],
        publicNames := [("amount", "$amount")] },
    fresh sourceTheory 8,
    -- Generate_ATC
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("ATC", 8)] },
    -- Generate_Amount_High
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        publicNames := [("amount", "$amount.1")] },
    fresh sourceTheory 14,
    -- Create_CA
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("privkCA", 14)],
        publicNames := [("CA", "$CA")] },
    fresh sourceTheory 19,
    -- Create_Bank
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("privkBank", 19), ("privkCA", 14)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA")] },
    fresh sourceTheory 25,
    fresh sourceTheory 26,
    fresh sourceTheory 27,
    fresh sourceTheory 28,
    -- Create_Card_Visa
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
        fresh := [("MK", 28), ("PAN", 25), ("expDate", 26), ("privkBank", 19), ("privkCard", 27)],
        messages := [("certBank", m29)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA")] },
    -- Card_Responds_To_GPO_EMV_Visa_Samsung
    GroundBindings.protocolStep sourceTheory 24 (by decide) {
        fresh := [("MK", 28), ("PAN", 25), ("expDate", 26), ("privkCard", 27)],
        messages := [("ATC", m30), ("CDCVM_noCDCVM", m31), ("TTQ", m12), ("UN", m1), ("country", m6), ("currency", m4), ("date", m2), ("perceivedAppMode", m32), ("typeP", m0), ("value", m8), ("valueType", m8)],
        publicNames := [("Bank", "$Bank"), ("amount", "$amount"), ("furtherData", "$furtherData")] },
    publicName sourceTheory "EMV",
    publicName sourceTheory "?furtherData.1",
    construct sourceTheory "pair" [m33, m34] (by decide +kernel),
    publicName sourceTheory "AFL",
    observe sourceTheory m60,
    construct sourceTheory "snd" [m60] (by decide +kernel),
    construct sourceTheory "snd" [m59] (by decide +kernel),
    construct sourceTheory "fst" [m58] (by decide +kernel),
    construct sourceTheory "fst" [m41] (by decide +kernel),
    publicName sourceTheory "?expDate.1",
    construct sourceTheory "pair" [m39, m61] (by decide +kernel),
    publicName sourceTheory "IADmobile",
    publicName sourceTheory "?CID",
    publicName sourceTheory "Auth",
    publicName sourceTheory "?cardValue",
    construct sourceTheory "pair" [m31, m62] (by decide +kernel),
    publicName sourceTheory "?format",
    construct sourceTheory "pair" [m63, m64] (by decide +kernel),
    construct sourceTheory "pair" [m65, m66] (by decide +kernel),
    construct sourceTheory "pair" [m42, m67] (by decide +kernel),
    publicName sourceTheory "?AC",
    publicName sourceTheory "?ATC.1",
    construct sourceTheory "pair" [m68, m31] (by decide +kernel),
    construct sourceTheory "pair" [m65, m69] (by decide +kernel),
    construct sourceTheory "pair" [m70, m71] (by decide +kernel),
    construct sourceTheory "pair" [m72, m73] (by decide +kernel),
    construct sourceTheory "pair" [m74, m75] (by decide +kernel),
    construct sourceTheory "pair" [m38, m76] (by decide +kernel),
    construct sourceTheory "pair" [m77, m78] (by decide +kernel),
    send sourceTheory m79,
    -- ValueSelector
    GroundBindings.protocolStep sourceTheory 16 (by decide) {},
    -- ValueSelector
    GroundBindings.protocolStep sourceTheory 16 (by decide) {},
    -- Create_Terminal
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        messages := [("mode", m32), ("optBytes", m16), ("val1", m80), ("val2", m81)],
        publicNames := [("Terminal", "$Terminal.2")] },
    fresh sourceTheory 52,
    -- Terminal_Sends_GPO_AnyValue_AnyMode_Visa
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
        fresh := [("UN", 52)],
        messages := [("cty", m82), ("curr", m83), ("mode", m32), ("optBytes", m16), ("value", m8)],
        publicNames := [("Terminal", "$Terminal.1"), ("amount", "$amount.1")] },
    fresh sourceTheory 57,
    -- NonTransportTerminal_Receives_Records_EMV_Visa
    GroundBindings.protocolStep sourceTheory 25 (by decide) {
        fresh := [("UN", 52), ("channelID", 57)],
        messages := [("AC", m70), ("ATC", m68), ("CDCVM_noCDCVM", m31), ("CID", m65), ("CTQ", m31), ("PAN", m39), ("TTQ", m43), ("amount", m84), ("cty", m82), ("curr", m83), ("date", m85), ("expDate", m61), ("furtherData", m34), ("mode", m32), ("perceivedAppMode", m64), ("pubkBank", m22), ("sign2", m28), ("typeP", m86), ("value", m8), ("valueType", m62)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA"), ("Terminal", "$Terminal")] },
    -- Terminal_Bank_Network
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("R", m20), ("S", m87), ("channelID", m92), ("msg", m107)] },
    -- Bank_Receives_AC_Visa_noIAD_check
    GroundBindings.protocolStep sourceTheory 29 (by decide) {
        fresh := [("MK", 28), ("PAN", 25)],
        messages := [("AC", m70), ("AIP", m77), ("ATC", m68), ("CID", m65), ("CVM", m63), ("MCC", m32), ("UN", m93), ("amount", m84), ("cardValidation", m31), ("cardValue", m62), ("channelID", m88), ("cty", m82), ("curr", m83), ("date", m85), ("format", m64), ("typeP", m86), ("value", m8)],
        publicNames := [("Bank", "$Bank"), ("Terminal", "$Terminal")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Bank_Got_AC {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Bank_Got_AC" xs q) :
    (q = 74 ∧ xs = [cls m39.term, cls m8.term, cls m31.term, cls m62.term, cls m32.term, cls m32.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(74, [m39.term, m8.term, m31.term, m62.term, m32.term, m32.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Card_PostGPO {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Card_PostGPO" xs q) :
    (q = 35 ∧ xs = [cls m39.term, cls m15.term, cls m8.term, cls m32.term, cls m31.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(35, [m39.term, m15.term, m8.term, m32.term, m31.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Handset {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Handset" xs q) :
    (q = 35 ∧ xs = [cls m108.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(35, [m108.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Once {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Once" xs q) :
    (q = 25 ∧ xs = [cls m110.term]) ∨
    (q = 27 ∧ xs = [cls m23.term]) ∨
    (q = 29 ∧ xs = [cls m20.term]) ∨
    (q = 35 ∧ xs = [cls m113.term]) ∨
    (q = 74 ∧ xs = [cls m116.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(25, [m110.term]), (27, [m23.term]), (29, [m20.term]), (35, [m113.term]), (74, [m116.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))

private theorem possibilities_OnlyOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyOnce" xs q) :
    (q = 22 ∧ xs = [cls m117.term]) ∨
    (q = 34 ∧ xs = [cls m118.term]) ∨
    (q = 35 ∧ xs = [cls m119.term]) ∨
    (q = 68 ∧ xs = [cls m120.term]) ∨
    (q = 70 ∧ xs = [cls m121.term]) ∨
    (q = 72 ∧ xs = [cls m122.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(22, [m117.term]), (34, [m118.term]), (35, [m119.term]), (68, [m120.term]), (70, [m121.term]), (72, [m122.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))

private theorem possibilities_Restr_Card_Responds_To_GPO_EMV_Visa_Samsung_1 {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Restr_Card_Responds_To_GPO_EMV_Visa_Samsung_1" xs q) :
    (q = 35 ∧ xs = [cls m31.term, cls m32.term, cls m8.term, cls m31.term, cls m32.term, cls m8.term, cls m31.term, cls m32.term, cls m8.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(35, [m31.term, m32.term, m8.term, m31.term, m32.term, m8.term, m31.term, m32.term, m8.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1 {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1" xs q) :
    (q = 70 ∧ xs = [cls m32.term, cls m8.term, cls m32.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(70, [m32.term, m8.term, m32.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Role {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Role" xs q) :
    (q = 27 ∧ xs = [cls m23.term, cls m123.term]) ∨
    (q = 29 ∧ xs = [cls m20.term, cls m114.term]) ∨
    (q = 34 ∧ xs = [cls m39.term, cls m111.term]) ∨
    (q = 35 ∧ xs = [cls m39.term, cls m111.term]) ∨
    (q = 70 ∧ xs = [cls m124.term, cls m125.term]) ∨
    (q = 72 ∧ xs = [cls m87.term, cls m125.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(27, [m23.term, m123.term]), (29, [m20.term, m114.term]), (34, [m39.term, m111.term]), (35, [m39.term, m111.term]), (70, [m124.term, m125.term]), (72, [m87.term, m125.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))

private theorem law_Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1 : Models sourceTheory.sig (actionsTrace witness) Mobile_Visa_EMV_with_MagicBytes.Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1.deep := by
  intro θ _
  change (∀ (msg_x_1 : Message), InDomain sourceTheory.sig .msg msg_x_1 → (∀ (msg_x_2 : Message), InDomain sourceTheory.sig .msg msg_x_2 → (∀ (msg_x_3 : Message), InDomain sourceTheory.sig .msg msg_x_3 → (∀ (time_NOW : Rat), ((observed "Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1" [cls msg_x_1, cls msg_x_2, cls msg_x_3] time_NOW) → (((EqE sourceTheory.sig.equations msg_x_1 (.pub "nontransport".toUTF8)) ∧ (¬ (EqE sourceTheory.sig.equations msg_x_2 (.pub "Zero".toUTF8)))) ∨ (EqE sourceTheory.sig.equations msg_x_3 (.pub "transport".toUTF8))))))))
  intro msg_x_1 _ msg_x_2 _ msg_x_3 _ time_NOW
  rintro h0
  have rows_h0 := possibilities_Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1 h0
  simp only [List.cons.injEq, and_true] at rows_h0
  try simp only [← Msg.cls_eq_iff] at *
  rcases rows_h0 with ⟨_, mode, amount, _⟩
  left
  exact ⟨mode, fun zero => distinctFreeMessages (.pub "High".toUTF8) (.pub "Zero".toUTF8) (by decide) (by decide) (by decide) (amount.symm.trans zero)⟩

private theorem law_Restr_Card_Responds_To_GPO_EMV_Visa_Samsung_1 : Models sourceTheory.sig (actionsTrace witness) Mobile_Visa_EMV_with_MagicBytes.Restr_Card_Responds_To_GPO_EMV_Visa_Samsung_1.deep := by
  intro θ _
  change (∀ (msg_x_1 : Message), InDomain sourceTheory.sig .msg msg_x_1 → (∀ (msg_x_2 : Message), InDomain sourceTheory.sig .msg msg_x_2 → (∀ (msg_x_3 : Message), InDomain sourceTheory.sig .msg msg_x_3 → (∀ (msg_x_4 : Message), InDomain sourceTheory.sig .msg msg_x_4 → (∀ (msg_x_5 : Message), InDomain sourceTheory.sig .msg msg_x_5 → (∀ (msg_x_6 : Message), InDomain sourceTheory.sig .msg msg_x_6 → (∀ (msg_x_7 : Message), InDomain sourceTheory.sig .msg msg_x_7 → (∀ (msg_x_8 : Message), InDomain sourceTheory.sig .msg msg_x_8 → (∀ (msg_x_9 : Message), InDomain sourceTheory.sig .msg msg_x_9 → (∀ (time_NOW : Rat), ((observed "Restr_Card_Responds_To_GPO_EMV_Visa_Samsung_1" [cls msg_x_1, cls msg_x_2, cls msg_x_3, cls msg_x_4, cls msg_x_5, cls msg_x_6, cls msg_x_7, cls msg_x_8, cls msg_x_9] time_NOW) → (((EqE sourceTheory.sig.equations msg_x_1 (.pub "noAuth".toUTF8)) ∧ ((EqE sourceTheory.sig.equations msg_x_2 (.pub "transport".toUTF8)) ∧ (EqE sourceTheory.sig.equations msg_x_3 (.pub "Zero".toUTF8)))) ∨ (((EqE sourceTheory.sig.equations msg_x_4 (.pub "noAuth".toUTF8)) ∧ ((EqE sourceTheory.sig.equations msg_x_5 (.pub "nontransport".toUTF8)) ∧ (EqE sourceTheory.sig.equations msg_x_6 (.pub "Low".toUTF8)))) ∨ ((EqE sourceTheory.sig.equations msg_x_7 (.pub "Auth".toUTF8)) ∧ ((EqE sourceTheory.sig.equations msg_x_8 (.pub "nontransport".toUTF8)) ∧ (EqE sourceTheory.sig.equations msg_x_9 (.pub "High".toUTF8)))))))))))))))))
  intro msg_x_1 _ msg_x_2 _ msg_x_3 _ msg_x_4 _ msg_x_5 _ msg_x_6 _ msg_x_7 _ msg_x_8 _ msg_x_9 _ time_NOW
  rintro h0
  have rows_h0 := possibilities_Restr_Card_Responds_To_GPO_EMV_Visa_Samsung_1 h0
  simp only [List.cons.injEq, and_true] at rows_h0
  try simp only [← Msg.cls_eq_iff] at *
  rcases rows_h0 with ⟨_, _, _, _, _, _, _, auth, mode, amount⟩
  exact Or.inr (Or.inr ⟨auth,mode,amount⟩)

private theorem law_Restr_Bank_checkCVR_noCheckMCC_1 : Models sourceTheory.sig (actionsTrace witness) Mobile_Visa_EMV_with_MagicBytes.Restr_Bank_checkCVR_noCheckMCC_1.deep := by
  intro θ _
  change (∀ (msg_x_1 : Message), InDomain sourceTheory.sig .msg msg_x_1 → (∀ (msg_x_2 : Message), InDomain sourceTheory.sig .msg msg_x_2 → (∀ (msg_x_3 : Message), InDomain sourceTheory.sig .msg msg_x_3 → (∀ (msg_x_4 : Message), InDomain sourceTheory.sig .msg msg_x_4 → (∀ (time_NOW : Rat), ((observed "Restr_Bank_checkCVR_noCheckMCC_1" [cls msg_x_1, cls msg_x_2, cls msg_x_3, cls msg_x_4] time_NOW) → (((EqE sourceTheory.sig.equations msg_x_1 (.pub "transport".toUTF8)) ∧ (EqE sourceTheory.sig.equations msg_x_2 (.pub "noAuth".toUTF8))) ∨ ((EqE sourceTheory.sig.equations msg_x_3 (.pub "nontransport".toUTF8)) ∧ (EqE sourceTheory.sig.equations msg_x_4 (.pub "Auth".toUTF8))))))))))
  intro msg_x_1 _ msg_x_2 _ msg_x_3 _ msg_x_4 _ time_NOW
  rintro h0
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_equal : Models sourceTheory.sig (actionsTrace witness) Mobile_Visa_EMV_with_MagicBytes.equal.deep := by
  intro θ _
  change (∀ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a → (∀ (msg_b : Message), InDomain sourceTheory.sig .msg msg_b → (∀ (time_i : Rat), ((observed "Eq" [cls msg_a, cls msg_b] time_i) → (EqE sourceTheory.sig.equations msg_a msg_b)))))
  intro x _ y _ t seen
  exact equality_of_rows rep witness "Eq" (by decide +kernel) x y t seen

private theorem law_not_equal : Models sourceTheory.sig (actionsTrace witness) Mobile_Visa_EMV_with_MagicBytes.not_equal.deep := by
  intro θ _
  change (∀ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a → (∀ (time_i : Rat), ((observed "NEq" [cls msg_a, cls msg_a] time_i) → False)))
  intro msg_a _ time_i
  rintro h0
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_once : Models sourceTheory.sig (actionsTrace witness) Mobile_Visa_EMV_with_MagicBytes.once.deep := by
  intro θ _
  change (∀ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Once" [cls msg_a] time_i) ∧ (observed "Once" [cls msg_a] time_j)) → (time_i = time_j)))))
  intro msg_a _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_Once h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Once h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m113.term ≠ cls m116.term :=
    distinctFreeMessages m113.term m116.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls m113.term ≠ cls m110.term :=
    distinctFreeMessages m113.term m110.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart2 : cls m113.term ≠ cls m20.term :=
    distinctFreeMessages m113.term m20.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart3 : cls m113.term ≠ cls m23.term :=
    distinctFreeMessages m113.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart4 : cls m116.term ≠ cls m110.term :=
    distinctFreeMessages m116.term m110.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart5 : cls m116.term ≠ cls m20.term :=
    distinctFreeMessages m116.term m20.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart6 : cls m116.term ≠ cls m23.term :=
    distinctFreeMessages m116.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart7 : cls m110.term ≠ cls m20.term :=
    distinctFreeMessages m110.term m20.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart8 : cls m110.term ≠ cls m23.term :=
    distinctFreeMessages m110.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart9 : cls m20.term ≠ cls m23.term :=
    distinctFreeMessages m20.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_unique_role : Models sourceTheory.sig (actionsTrace witness) Mobile_Visa_EMV_with_MagicBytes.unique_role.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (msg_r1 : Message), InDomain sourceTheory.sig .msg msg_r1 → (∀ (msg_r2 : Message), InDomain sourceTheory.sig .msg msg_r2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Role" [cls msg_A, cls msg_r1] time_i) ∧ (observed "Role" [cls msg_A, cls msg_r2] time_j)) → (EqE sourceTheory.sig.equations msg_r1 msg_r2)))))))
  intro msg_A _ msg_r1 _ msg_r2 _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_Role h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Role h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m39.term ≠ cls m20.term :=
    distinctFreeMessages m39.term m20.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls m39.term ≠ cls m23.term :=
    distinctFreeMessages m39.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart2 : cls m39.term ≠ cls m87.term :=
    distinctFreeMessages m39.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart3 : cls m39.term ≠ cls m124.term :=
    distinctFreeMessages m39.term m124.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart4 : cls m114.term ≠ cls m123.term :=
    distinctFreeMessages m114.term m123.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart5 : cls m114.term ≠ cls m111.term :=
    distinctFreeMessages m114.term m111.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart6 : cls m114.term ≠ cls m125.term :=
    distinctFreeMessages m114.term m125.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart7 : cls m123.term ≠ cls m111.term :=
    distinctFreeMessages m123.term m111.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart8 : cls m123.term ≠ cls m125.term :=
    distinctFreeMessages m123.term m125.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart9 : cls m111.term ≠ cls m125.term :=
    distinctFreeMessages m111.term m125.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart10 : cls m20.term ≠ cls m23.term :=
    distinctFreeMessages m20.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart11 : cls m20.term ≠ cls m87.term :=
    distinctFreeMessages m20.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart12 : cls m20.term ≠ cls m124.term :=
    distinctFreeMessages m20.term m124.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart13 : cls m23.term ≠ cls m87.term :=
    distinctFreeMessages m23.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart14 : cls m23.term ≠ cls m124.term :=
    distinctFreeMessages m23.term m124.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart15 : cls m87.term ≠ cls m124.term :=
    distinctFreeMessages m87.term m124.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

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

theorem proof : Mobile_Visa_EMV_with_MagicBytes.correctness_samsung_high_nontransport := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m39.term, m39.built, m15.term, m15.built, m62.term, m62.built, m32.term, m32.built, 35, 74,
    ⟨⟨35, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩, ⟨⟨35, rfl, ⟨by decide, by decide⟩, (.tail _ (.head _))⟩, ⟨⟨74, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩, ⟨(by decide : (35 : Rat) < 74), (by
      change (∀ (msg_event : Message), InDomain sourceTheory.sig .msg msg_event → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyOnce" [cls msg_event] time_i) ∧ (observed "OnlyOnce" [cls msg_event] time_j)) → (time_i = time_j)))))
      intro msg_event _ time_i time_j
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_OnlyOnce h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_OnlyOnce h1
      simp only [List.cons.injEq, and_true] at rows_h1
      have apart0 : cls m119.term ≠ cls m118.term :=
        distinctFreeMessages m119.term m118.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart1 : cls m119.term ≠ cls m120.term :=
        distinctFreeMessages m119.term m120.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart2 : cls m119.term ≠ cls m122.term :=
        distinctFreeMessages m119.term m122.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart3 : cls m119.term ≠ cls m121.term :=
        distinctFreeMessages m119.term m121.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart4 : cls m119.term ≠ cls m117.term :=
        distinctFreeMessages m119.term m117.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart5 : cls m118.term ≠ cls m120.term :=
        distinctFreeMessages m118.term m120.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart6 : cls m118.term ≠ cls m122.term :=
        distinctFreeMessages m118.term m122.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart7 : cls m118.term ≠ cls m121.term :=
        distinctFreeMessages m118.term m121.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart8 : cls m118.term ≠ cls m117.term :=
        distinctFreeMessages m118.term m117.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart9 : cls m120.term ≠ cls m122.term :=
        distinctFreeMessages m120.term m122.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart10 : cls m120.term ≠ cls m121.term :=
        distinctFreeMessages m120.term m121.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart11 : cls m120.term ≠ cls m117.term :=
        distinctFreeMessages m120.term m117.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart12 : cls m122.term ≠ cls m121.term :=
        distinctFreeMessages m122.term m121.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart13 : cls m122.term ≠ cls m117.term :=
        distinctFreeMessages m122.term m117.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart14 : cls m121.term ≠ cls m117.term :=
        distinctFreeMessages m121.term m117.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      try simp only [← Msg.cls_eq_iff] at *
      grind)⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end Mobile_Visa_EMV_with_MagicBytes.correctness_samsung_high_nontransport
