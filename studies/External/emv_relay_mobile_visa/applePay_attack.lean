import TamarinDyLean.ProtocolProofs.GroundSingle
import External.emv_relay_mobile_visa.Mobile_Visa.Trace
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace Mobile_Visa_EMV_with_MagicBytes.applePay_attack
open Tamarin.Semantics GroundExecution
open Mobile_Visa_EMV_with_MagicBytes

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private abbrev sourceTheory := Mobile_Visa_EMV_with_MagicBytes.deep

private def m0 : Value sourceTheory.sig := .pub "?typeP"
private def m1 : Value sourceTheory.sig := .pub "?UN.1"
private def m2 : Value sourceTheory.sig := .pub "?date"
private def m3 : Value sourceTheory.sig := .app "pair" [m0, m1] (by decide)
private def m4 : Value sourceTheory.sig := .pub "?currency"
private def m5 : Value sourceTheory.sig := .app "pair" [m2, m3] (by decide)
private def m6 : Value sourceTheory.sig := .pub "?country"
private def m7 : Value sourceTheory.sig := .app "pair" [m4, m5] (by decide)
private def m8 : Value sourceTheory.sig := .pub "Low"
private def m9 : Value sourceTheory.sig := .app "pair" [m6, m7] (by decide)
private def m10 : Value sourceTheory.sig := .pub "$amount.1"
private def m11 : Value sourceTheory.sig := .app "pair" [m8, m9] (by decide)
private def m12 : Value sourceTheory.sig := .pub "?TTQ"
private def m13 : Value sourceTheory.sig := .app "pair" [m10, m11] (by decide)
private def m14 : Value sourceTheory.sig := .pub "GET_PROCESSING_OPTIONS"
private def m15 : Value sourceTheory.sig := .app "pair" [m12, m13] (by decide)
private def m16 : Value sourceTheory.sig := .pub "MagicBytes"
private def m17 : Value sourceTheory.sig := .app "pair" [m14, m15] (by decide)
private def m18 : Value sourceTheory.sig := .app "pair" [m16, m17] (by decide)
private def m19 : Value sourceTheory.sig := .pub "nontransport"
private def m20 : Value sourceTheory.sig := .pub "NoMagicBytes"
private def m21 : Value sourceTheory.sig := .pub "a"
private def m22 : Value sourceTheory.sig := .pub "b"
private def m23 : Value sourceTheory.sig := .app "country" [m21] (by decide)
private def m24 : Value sourceTheory.sig := .app "currency" [m22] (by decide)
private def m25 : Value sourceTheory.sig := .pub "02"
private def m26 : Value sourceTheory.sig := .pub "$Bank"
private def m27 : Value sourceTheory.sig := .fresh 29
private def m28 : Value sourceTheory.sig := .app "pk" [m27] (by decide)
private def m29 : Value sourceTheory.sig := .pub "$CA"
private def m30 : Value sourceTheory.sig := .app "pair" [m28, m29] (by decide)
private def m31 : Value sourceTheory.sig := .app "pair" [m26, m30] (by decide)
private def m32 : Value sourceTheory.sig := .app "pair" [m25, m31] (by decide)
private def m33 : Value sourceTheory.sig := .fresh 24
private def m34 : Value sourceTheory.sig := .app "sign" [m32, m33] (by decide)
private def m35 : Value sourceTheory.sig := .app "pair" [m32, m34] (by decide)
private def m36 : Value sourceTheory.sig := .fresh 48
private def m37 : Value sourceTheory.sig := .pub "noAuth"
private def m38 : Value sourceTheory.sig := .pub "transport"
private def m39 : Value sourceTheory.sig := .pub "EMV"
private def m40 : Value sourceTheory.sig := .pub "?furtherData.1"
private def m41 : Value sourceTheory.sig := .pub "EMVDDA"
private def m42 : Value sourceTheory.sig := .pub "$furtherData"
private def m43 : Value sourceTheory.sig := .app "pair" [m41, m42] (by decide)
private def m44 : Value sourceTheory.sig := .pub "AFL"
private def m45 : Value sourceTheory.sig := .fresh 35
private def m46 : Value sourceTheory.sig := .fresh 36
private def m47 : Value sourceTheory.sig := .app "pair" [m45, m46] (by decide)
private def m48 : Value sourceTheory.sig := .pub "IADmobile"
private def m49 : Value sourceTheory.sig := .pub "ARQC"
private def m50 : Value sourceTheory.sig := .app "pair" [m37, m8] (by decide)
private def m51 : Value sourceTheory.sig := .app "pair" [m50, m38] (by decide)
private def m52 : Value sourceTheory.sig := .app "pair" [m49, m51] (by decide)
private def m53 : Value sourceTheory.sig := .app "pair" [m48, m52] (by decide)
private def m54 : Value sourceTheory.sig := .fresh 38
private def m55 : Value sourceTheory.sig := .app "f" [m54, m36] (by decide)
private def m56 : Value sourceTheory.sig := .app "pair" [m36, m53] (by decide)
private def m57 : Value sourceTheory.sig := .app "pair" [m43, m56] (by decide)
private def m58 : Value sourceTheory.sig := .app "pair" [m15, m57] (by decide)
private def m59 : Value sourceTheory.sig := .app "MAC" [m55, m58] (by decide)
private def m60 : Value sourceTheory.sig := .app "pair" [m36, m37] (by decide)
private def m61 : Value sourceTheory.sig := .app "pair" [m49, m60] (by decide)
private def m62 : Value sourceTheory.sig := .app "pair" [m59, m61] (by decide)
private def m63 : Value sourceTheory.sig := .app "pair" [m53, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "pair" [m47, m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "pair" [m44, m64] (by decide)
private def m66 : Value sourceTheory.sig := .app "pair" [m43, m65] (by decide)
private def m67 : Value sourceTheory.sig := .pub "?expDate.1"
private def m68 : Value sourceTheory.sig := .pub "High"
private def m69 : Value sourceTheory.sig := .app "pair" [m37, m68] (by decide)
private def m70 : Value sourceTheory.sig := .pub "?format"
private def m71 : Value sourceTheory.sig := .pub "?CID"
private def m72 : Value sourceTheory.sig := .app "pair" [m69, m70] (by decide)
private def m73 : Value sourceTheory.sig := .app "pair" [m71, m72] (by decide)
private def m74 : Value sourceTheory.sig := .pub "?ATC.1"
private def m75 : Value sourceTheory.sig := .app "pair" [m74, m37] (by decide)
private def m76 : Value sourceTheory.sig := .pub "?AC"
private def m77 : Value sourceTheory.sig := .app "pair" [m71, m75] (by decide)
private def m78 : Value sourceTheory.sig := .app "pair" [m48, m73] (by decide)
private def m79 : Value sourceTheory.sig := .app "pair" [m76, m77] (by decide)
private def m80 : Value sourceTheory.sig := .app "pair" [m45, m67] (by decide)
private def m81 : Value sourceTheory.sig := .app "pair" [m78, m79] (by decide)
private def m82 : Value sourceTheory.sig := .app "pair" [m80, m81] (by decide)
private def m83 : Value sourceTheory.sig := .app "pair" [m39, m40] (by decide)
private def m84 : Value sourceTheory.sig := .app "pair" [m44, m82] (by decide)
private def m85 : Value sourceTheory.sig := .app "pair" [m83, m84] (by decide)
private def m86 : Value sourceTheory.sig := .pub "$amount"
private def m87 : Value sourceTheory.sig := .pub "YYMMDD"
private def m88 : Value sourceTheory.sig := .pub "Purchase"
private def m89 : Value sourceTheory.sig := .pub "$Terminal.2"
private def m90 : Value sourceTheory.sig := .fresh 57
private def m91 : Value sourceTheory.sig := .pub "Visa"
private def m92 : Value sourceTheory.sig := .pub "1"
private def m93 : Value sourceTheory.sig := .app "pair" [m91, m92] (by decide)
private def m94 : Value sourceTheory.sig := .app "pair" [m90, m93] (by decide)
private def m95 : Value sourceTheory.sig := .fresh 16
private def m96 : Value sourceTheory.sig := .app "pair" [m88, m95] (by decide)
private def m97 : Value sourceTheory.sig := .app "pair" [m87, m96] (by decide)
private def m98 : Value sourceTheory.sig := .app "pair" [m24, m97] (by decide)
private def m99 : Value sourceTheory.sig := .app "pair" [m23, m98] (by decide)
private def m100 : Value sourceTheory.sig := .app "pair" [m8, m99] (by decide)
private def m101 : Value sourceTheory.sig := .app "pair" [m86, m100] (by decide)
private def m102 : Value sourceTheory.sig := .app "pair" [m49, m101] (by decide)
private def m103 : Value sourceTheory.sig := .app "pair" [m78, m19] (by decide)
private def m104 : Value sourceTheory.sig := .app "pair" [m76, m103] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m74, m104] (by decide)
private def m106 : Value sourceTheory.sig := .app "pair" [m102, m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "pair" [m69, m106] (by decide)
private def m108 : Value sourceTheory.sig := .app "pair" [m83, m107] (by decide)
private def m109 : Value sourceTheory.sig := .app "pair" [m45, m108] (by decide)
private def m110 : Value sourceTheory.sig := .pub "Amount"
private def m111 : Value sourceTheory.sig := .app "pair" [m86, m110] (by decide)
private def m112 : Value sourceTheory.sig := .pub "Card"
private def m113 : Value sourceTheory.sig := .app "pair" [m36, m112] (by decide)
private def m114 : Value sourceTheory.sig := .app "pair" [m45, m113] (by decide)
private def m115 : Value sourceTheory.sig := .pub "Bank"
private def m116 : Value sourceTheory.sig := .app "pair" [m74, m115] (by decide)
private def m117 : Value sourceTheory.sig := .app "pair" [m45, m116] (by decide)
private def m118 : Value sourceTheory.sig := .pub "Create_Terminal"
private def m119 : Value sourceTheory.sig := .pub "Terminal_Sends_GPO_AnyValue_AnyMode_Visa"
private def m120 : Value sourceTheory.sig := .pub "computeCVR"
private def m121 : Value sourceTheory.sig := .pub "Create_Card_Visa"
private def m122 : Value sourceTheory.sig := .pub "Card_Responds_To_GPO_EMV_Visa_NoCheck"
private def m123 : Value sourceTheory.sig := .pub "Terminal_Receives_Records_EMV_Visa"
private def m124 : Value sourceTheory.sig := .pub "$Terminal.1"
private def m125 : Value sourceTheory.sig := .pub "Terminal"
private def m126 : Value sourceTheory.sig := .pub "CA"
private def m127 : Value sourceTheory.sig := .pub "Zero"

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "MagicBytes",
    publicName sourceTheory "GET_PROCESSING_OPTIONS",
    publicName sourceTheory "?TTQ",
    publicName sourceTheory "$amount.1",
    publicName sourceTheory "Low",
    publicName sourceTheory "?country",
    publicName sourceTheory "?currency",
    publicName sourceTheory "?date",
    publicName sourceTheory "?typeP",
    publicName sourceTheory "?UN.1",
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
    -- ValueSelector
    GroundBindings.protocolStep sourceTheory 16 (by decide) {},
    -- ValueSelector
    GroundBindings.protocolStep sourceTheory 16 (by decide) {},
    -- ModeSelector
    GroundBindings.protocolStep sourceTheory 17 (by decide) {},
    -- Create_Terminal
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        messages := [("mode", m19), ("optBytes", m20), ("val1", m21), ("val2", m22)],
        publicNames := [("Terminal", "$Terminal")] },
    -- Generate_Amount_Low
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        publicNames := [("amount", "$amount")] },
    fresh sourceTheory 16,
    -- Terminal_Sends_GPO_AnyValue_AnyMode_Visa
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
        fresh := [("UN", 16)],
        messages := [("cty", m23), ("curr", m24), ("mode", m19), ("optBytes", m20), ("value", m8)],
        publicNames := [("Terminal", "$Terminal.1"), ("amount", "$amount")] },
    -- computeCVR_Transport
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
        messages := [("TTQ", m12), ("UN", m1), ("country", m6), ("currency", m4), ("date", m2), ("typeP", m0), ("value", m8)],
        publicNames := [("amount", "$amount.1")] },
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
        messages := [("certBank", m35)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA")] },
    fresh sourceTheory 48,
    -- Generate_ATC
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("ATC", 48)] },
    -- Card_Responds_To_GPO_EMV_Visa_Apple
    GroundBindings.protocolStep sourceTheory 23 (by decide) {
        fresh := [("MK", 38), ("PAN", 35), ("expDate", 36), ("privkCard", 37)],
        messages := [("ATC", m36), ("CDCVM_noCDCVM", m37), ("TTQ", m12), ("UN", m1), ("country", m6), ("currency", m4), ("date", m2), ("perceivedAppMode", m38), ("typeP", m0), ("value", m8), ("valueType", m8)],
        publicNames := [("Bank", "$Bank"), ("amount", "$amount.1"), ("furtherData", "$furtherData")] },
    publicName sourceTheory "EMV",
    publicName sourceTheory "?furtherData.1",
    construct sourceTheory "pair" [m39, m40] (by decide +kernel),
    publicName sourceTheory "AFL",
    observe sourceTheory m66,
    construct sourceTheory "snd" [m66] (by decide +kernel),
    construct sourceTheory "snd" [m65] (by decide +kernel),
    construct sourceTheory "fst" [m64] (by decide +kernel),
    construct sourceTheory "fst" [m47] (by decide +kernel),
    publicName sourceTheory "?expDate.1",
    construct sourceTheory "pair" [m45, m67] (by decide +kernel),
    publicName sourceTheory "IADmobile",
    publicName sourceTheory "?CID",
    publicName sourceTheory "noAuth",
    publicName sourceTheory "High",
    construct sourceTheory "pair" [m37, m68] (by decide +kernel),
    publicName sourceTheory "?format",
    construct sourceTheory "pair" [m69, m70] (by decide +kernel),
    construct sourceTheory "pair" [m71, m72] (by decide +kernel),
    construct sourceTheory "pair" [m48, m73] (by decide +kernel),
    publicName sourceTheory "?AC",
    publicName sourceTheory "?ATC.1",
    construct sourceTheory "pair" [m74, m37] (by decide +kernel),
    construct sourceTheory "pair" [m71, m75] (by decide +kernel),
    construct sourceTheory "pair" [m76, m77] (by decide +kernel),
    construct sourceTheory "pair" [m78, m79] (by decide +kernel),
    construct sourceTheory "pair" [m80, m81] (by decide +kernel),
    construct sourceTheory "pair" [m44, m82] (by decide +kernel),
    construct sourceTheory "pair" [m83, m84] (by decide +kernel),
    send sourceTheory m85,
    fresh sourceTheory 57,
    -- NonTransportTerminal_Receives_Records_EMV_Visa
    GroundBindings.protocolStep sourceTheory 25 (by decide) {
        fresh := [("UN", 16), ("channelID", 57)],
        messages := [("AC", m76), ("ATC", m74), ("CDCVM_noCDCVM", m37), ("CID", m71), ("CTQ", m37), ("PAN", m45), ("TTQ", m49), ("amount", m86), ("cty", m23), ("curr", m24), ("date", m87), ("expDate", m67), ("furtherData", m40), ("mode", m19), ("perceivedAppMode", m70), ("pubkBank", m28), ("sign2", m34), ("typeP", m88), ("value", m8), ("valueType", m68)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA"), ("Terminal", "$Terminal.2")] },
    -- Terminal_Bank_Network
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("R", m26), ("S", m89), ("channelID", m94), ("msg", m109)] },
    -- Bank_Receives_AC_Visa_noIAD_check
    GroundBindings.protocolStep sourceTheory 29 (by decide) {
        fresh := [("MK", 38), ("PAN", 35)],
        messages := [("AC", m76), ("AIP", m83), ("ATC", m74), ("CID", m71), ("CVM", m69), ("MCC", m19), ("UN", m95), ("amount", m86), ("cardValidation", m37), ("cardValue", m68), ("channelID", m90), ("cty", m23), ("curr", m24), ("date", m87), ("format", m70), ("typeP", m88), ("value", m8)],
        publicNames := [("Bank", "$Bank"), ("Terminal", "$Terminal.2")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Bank_Got_AC {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Bank_Got_AC" xs q) :
    (q = 74 ∧ xs = [cls m45.term, cls m8.term, cls m37.term, cls m68.term, cls m19.term, cls m19.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(74, [m45.term, m8.term, m37.term, m68.term, m19.term, m19.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Card_PostGPO {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Card_PostGPO" xs q) :
    (q = 40 ∧ xs = [cls m45.term, cls m15.term, cls m8.term, cls m38.term, cls m37.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(40, [m45.term, m15.term, m8.term, m38.term, m37.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ComputeCVR {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ComputeCVR" xs q) :
    (q = 28 ∧ xs = [cls m8.term, cls m38.term, cls m37.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(28, [m8.term, m38.term, m37.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Once {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Once" xs q) :
    (q = 25 ∧ xs = [cls m111.term]) ∨
    (q = 30 ∧ xs = [cls m29.term]) ∨
    (q = 32 ∧ xs = [cls m26.term]) ∨
    (q = 40 ∧ xs = [cls m114.term]) ∨
    (q = 74 ∧ xs = [cls m117.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(25, [m111.term]), (30, [m29.term]), (32, [m26.term]), (40, [m114.term]), (74, [m117.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))

private theorem possibilities_OnlyOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyOnce" xs q) :
    (q = 24 ∧ xs = [cls m118.term]) ∨
    (q = 27 ∧ xs = [cls m119.term]) ∨
    (q = 28 ∧ xs = [cls m120.term]) ∨
    (q = 37 ∧ xs = [cls m121.term]) ∨
    (q = 40 ∧ xs = [cls m122.term]) ∨
    (q = 72 ∧ xs = [cls m123.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(24, [m118.term]), (27, [m119.term]), (28, [m120.term]), (37, [m121.term]), (40, [m122.term]), (72, [m123.term])] at hr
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
    (q = 27 ∧ xs = [cls m19.term, cls m8.term, cls m19.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(27, [m19.term, m8.term, m19.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Role {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Role" xs q) :
    (q = 27 ∧ xs = [cls m124.term, cls m125.term]) ∨
    (q = 30 ∧ xs = [cls m29.term, cls m126.term]) ∨
    (q = 32 ∧ xs = [cls m26.term, cls m115.term]) ∨
    (q = 37 ∧ xs = [cls m45.term, cls m112.term]) ∨
    (q = 40 ∧ xs = [cls m45.term, cls m112.term]) ∨
    (q = 72 ∧ xs = [cls m89.term, cls m125.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(27, [m124.term, m125.term]), (30, [m29.term, m126.term]), (32, [m26.term, m115.term]), (37, [m45.term, m112.term]), (40, [m45.term, m112.term]), (72, [m89.term, m125.term])] at hr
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
    (q = 72 ∧ xs = [cls m102.term, cls m19.term, cls m8.term, cls m37.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(72, [m102.term, m19.term, m8.term, m37.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Terminal_Created {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Terminal_Created" xs q) :
    (q = 24 ∧ xs = [cls m23.term, cls m24.term, cls m19.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(24, [m23.term, m24.term, m19.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Terminal_TTQ_out {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Terminal_TTQ_out" xs q) :
    (q = 27 ∧ xs = [cls m102.term, cls m19.term, cls m8.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(27, [m102.term, m19.term, m8.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem rowsA_Once {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Once" [a0] q) :
    (q = 25 ∧ a0 = cls m111.term) ∨
    (q = 30 ∧ a0 = cls m29.term) ∨
    (q = 32 ∧ a0 = cls m26.term) ∨
    (q = 40 ∧ a0 = cls m114.term) ∨
    (q = 74 ∧ a0 = cls m117.term) := by
  rcases possibilities_Once h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; exact Or.inl ⟨hq, e0⟩
  · injection hx with e0 hx; exact Or.inr (Or.inl ⟨hq, e0⟩)
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0⟩))))

private theorem rowsA_OnlyOnce {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "OnlyOnce" [a0] q) :
    (q = 24 ∧ a0 = cls m118.term) ∨
    (q = 27 ∧ a0 = cls m119.term) ∨
    (q = 28 ∧ a0 = cls m120.term) ∨
    (q = 37 ∧ a0 = cls m121.term) ∨
    (q = 40 ∧ a0 = cls m122.term) ∨
    (q = 72 ∧ a0 = cls m123.term) := by
  rcases possibilities_OnlyOnce h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; exact Or.inl ⟨hq, e0⟩
  · injection hx with e0 hx; exact Or.inr (Or.inl ⟨hq, e0⟩)
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0⟩)))))

private theorem rowsA_Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1 {q : Rat} {a0 a1 a2 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1" [a0, a1, a2] q) :
    (q = 27 ∧ a0 = cls m19.term ∧ a1 = cls m8.term ∧ a2 = cls m19.term) := by
  rcases possibilities_Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1 h with ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact ⟨hq, e0, e1, e2⟩

private theorem rowsA_Role {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Role" [a0, a1] q) :
    (q = 27 ∧ a0 = cls m124.term ∧ a1 = cls m125.term) ∨
    (q = 30 ∧ a0 = cls m29.term ∧ a1 = cls m126.term) ∨
    (q = 32 ∧ a0 = cls m26.term ∧ a1 = cls m115.term) ∨
    (q = 37 ∧ a0 = cls m45.term ∧ a1 = cls m112.term) ∨
    (q = 40 ∧ a0 = cls m45.term ∧ a1 = cls m112.term) ∨
    (q = 72 ∧ a0 = cls m89.term ∧ a1 = cls m125.term) := by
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
  · exact Msg.cls_eq_iff.mp (e_5.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m19.term = rep.repr (.pub "nontransport".toUTF8))).trans (rep.sound _))))
  · intro h_8
    exact absurd (e_6.symm.trans (Msg.cls_eq_iff.mpr h_8)) (distinctFreeMessages m8.term m127.term (by decide +kernel) (by decide +kernel) (by decide +kernel))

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
    · exact absurd (e_34.symm.trans e_36) (distinctFreeMessages m111.term m29.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_34.symm.trans e_37) (distinctFreeMessages m111.term m26.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_34.symm.trans e_38) (distinctFreeMessages m111.term m114.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_34.symm.trans e_39) (distinctFreeMessages m111.term m117.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Once h_33 with ⟨rfl, e_41⟩ | ⟨rfl, e_42⟩ | ⟨rfl, e_43⟩ | ⟨rfl, e_44⟩ | ⟨rfl, e_45⟩
    · exact absurd (e_40.symm.trans e_41) (distinctFreeMessages m29.term m111.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide
    · exact absurd (e_40.symm.trans e_43) (distinctFreeMessages m29.term m26.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_40.symm.trans e_44) (distinctFreeMessages m29.term m114.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_40.symm.trans e_45) (distinctFreeMessages m29.term m117.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Once h_33 with ⟨rfl, e_47⟩ | ⟨rfl, e_48⟩ | ⟨rfl, e_49⟩ | ⟨rfl, e_50⟩ | ⟨rfl, e_51⟩
    · exact absurd (e_46.symm.trans e_47) (distinctFreeMessages m26.term m111.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_46.symm.trans e_48) (distinctFreeMessages m26.term m29.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide
    · exact absurd (e_46.symm.trans e_50) (distinctFreeMessages m26.term m114.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_46.symm.trans e_51) (distinctFreeMessages m26.term m117.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Once h_33 with ⟨rfl, e_53⟩ | ⟨rfl, e_54⟩ | ⟨rfl, e_55⟩ | ⟨rfl, e_56⟩ | ⟨rfl, e_57⟩
    · exact absurd (e_52.symm.trans e_53) (distinctFreeMessages m114.term m111.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_52.symm.trans e_54) (distinctFreeMessages m114.term m29.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_52.symm.trans e_55) (distinctFreeMessages m114.term m26.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide
    · exact absurd (e_52.symm.trans e_57) (distinctFreeMessages m114.term m117.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Once h_33 with ⟨rfl, e_59⟩ | ⟨rfl, e_60⟩ | ⟨rfl, e_61⟩ | ⟨rfl, e_62⟩ | ⟨rfl, e_63⟩
    · exact absurd (e_58.symm.trans e_59) (distinctFreeMessages m117.term m111.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_58.symm.trans e_60) (distinctFreeMessages m117.term m29.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_58.symm.trans e_61) (distinctFreeMessages m117.term m26.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_58.symm.trans e_62) (distinctFreeMessages m117.term m114.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide

private theorem law_unique_role : Models sourceTheory.sig (actionsTrace witness) Mobile_Visa_EMV_with_MagicBytes.unique_role.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (msg_r1 : Message), InDomain sourceTheory.sig .msg msg_r1 → (∀ (msg_r2 : Message), InDomain sourceTheory.sig .msg msg_r2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Role" [cls msg_A, cls msg_r1] time_i) ∧ (observed "Role" [cls msg_A, cls msg_r2] time_j)) → (EqE sourceTheory.sig.equations msg_r1 msg_r2)))))))
  intro x_64 _ x_65 _ x_66 _ t_67 t_68
  rintro ⟨h_69, h_70⟩
  rcases rowsA_Role h_69 with ⟨rfl, e_71, e_72⟩ | ⟨rfl, e_85, e_86⟩ | ⟨rfl, e_99, e_100⟩ | ⟨rfl, e_113, e_114⟩ | ⟨rfl, e_127, e_128⟩ | ⟨rfl, e_141, e_142⟩
  · rcases rowsA_Role h_70 with ⟨rfl, e_73, e_74⟩ | ⟨rfl, e_75, e_76⟩ | ⟨rfl, e_77, e_78⟩ | ⟨rfl, e_79, e_80⟩ | ⟨rfl, e_81, e_82⟩ | ⟨rfl, e_83, e_84⟩
    · exact Msg.cls_eq_iff.mp (e_72.trans e_74.symm)
    · exact absurd (e_71.symm.trans e_75) (distinctFreeMessages m124.term m29.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_71.symm.trans e_77) (distinctFreeMessages m124.term m26.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_71.symm.trans e_79) (distinctFreeMessages m124.term m45.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_71.symm.trans e_81) (distinctFreeMessages m124.term m45.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_71.symm.trans e_83) (distinctFreeMessages m124.term m89.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_70 with ⟨rfl, e_87, e_88⟩ | ⟨rfl, e_89, e_90⟩ | ⟨rfl, e_91, e_92⟩ | ⟨rfl, e_93, e_94⟩ | ⟨rfl, e_95, e_96⟩ | ⟨rfl, e_97, e_98⟩
    · exact absurd (e_85.symm.trans e_87) (distinctFreeMessages m29.term m124.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_86.trans e_90.symm)
    · exact absurd (e_85.symm.trans e_91) (distinctFreeMessages m29.term m26.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_85.symm.trans e_93) (distinctFreeMessages m29.term m45.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_85.symm.trans e_95) (distinctFreeMessages m29.term m45.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_85.symm.trans e_97) (distinctFreeMessages m29.term m89.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_70 with ⟨rfl, e_101, e_102⟩ | ⟨rfl, e_103, e_104⟩ | ⟨rfl, e_105, e_106⟩ | ⟨rfl, e_107, e_108⟩ | ⟨rfl, e_109, e_110⟩ | ⟨rfl, e_111, e_112⟩
    · exact absurd (e_99.symm.trans e_101) (distinctFreeMessages m26.term m124.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_99.symm.trans e_103) (distinctFreeMessages m26.term m29.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_100.trans e_106.symm)
    · exact absurd (e_99.symm.trans e_107) (distinctFreeMessages m26.term m45.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_99.symm.trans e_109) (distinctFreeMessages m26.term m45.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_99.symm.trans e_111) (distinctFreeMessages m26.term m89.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_70 with ⟨rfl, e_115, e_116⟩ | ⟨rfl, e_117, e_118⟩ | ⟨rfl, e_119, e_120⟩ | ⟨rfl, e_121, e_122⟩ | ⟨rfl, e_123, e_124⟩ | ⟨rfl, e_125, e_126⟩
    · exact absurd (e_113.symm.trans e_115) (distinctFreeMessages m45.term m124.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_113.symm.trans e_117) (distinctFreeMessages m45.term m29.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_113.symm.trans e_119) (distinctFreeMessages m45.term m26.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_114.trans e_122.symm)
    · exact Msg.cls_eq_iff.mp (e_114.trans e_124.symm)
    · exact absurd (e_113.symm.trans e_125) (distinctFreeMessages m45.term m89.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_70 with ⟨rfl, e_129, e_130⟩ | ⟨rfl, e_131, e_132⟩ | ⟨rfl, e_133, e_134⟩ | ⟨rfl, e_135, e_136⟩ | ⟨rfl, e_137, e_138⟩ | ⟨rfl, e_139, e_140⟩
    · exact absurd (e_127.symm.trans e_129) (distinctFreeMessages m45.term m124.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_127.symm.trans e_131) (distinctFreeMessages m45.term m29.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_127.symm.trans e_133) (distinctFreeMessages m45.term m26.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_128.trans e_136.symm)
    · exact Msg.cls_eq_iff.mp (e_128.trans e_138.symm)
    · exact absurd (e_127.symm.trans e_139) (distinctFreeMessages m45.term m89.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_70 with ⟨rfl, e_143, e_144⟩ | ⟨rfl, e_145, e_146⟩ | ⟨rfl, e_147, e_148⟩ | ⟨rfl, e_149, e_150⟩ | ⟨rfl, e_151, e_152⟩ | ⟨rfl, e_153, e_154⟩
    · exact absurd (e_141.symm.trans e_143) (distinctFreeMessages m89.term m124.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_141.symm.trans e_145) (distinctFreeMessages m89.term m29.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_141.symm.trans e_147) (distinctFreeMessages m89.term m26.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_141.symm.trans e_149) (distinctFreeMessages m89.term m45.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_141.symm.trans e_151) (distinctFreeMessages m89.term m45.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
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

theorem proof : Mobile_Visa_EMV_with_MagicBytes.applePay_attack := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  change (∃ (msg_cty : Message), InDomain sourceTheory.sig .msg msg_cty ∧ (∃ (msg_curr : Message), InDomain sourceTheory.sig .msg msg_curr ∧ (∃ (msg_PAN : Message), InDomain sourceTheory.sig .msg msg_PAN ∧ (∃ (msg_PDOL : Message), InDomain sourceTheory.sig .msg msg_PDOL ∧ (∃ (msg_PDOL1 : Message), InDomain sourceTheory.sig .msg msg_PDOL1 ∧ (∃ (msg_value : Message), InDomain sourceTheory.sig .msg msg_value ∧ (∃ (msg_CDCVM_noCDCVM : Message), InDomain sourceTheory.sig .msg msg_CDCVM_noCDCVM ∧ (∃ (msg_CDCVM_noCDCVM1 : Message), InDomain sourceTheory.sig .msg msg_CDCVM_noCDCVM1 ∧ (∃ (msg_valuecard : Message), InDomain sourceTheory.sig .msg msg_valuecard ∧ (∃ (msg_formatIAD : Message), InDomain sourceTheory.sig .msg msg_formatIAD ∧ (∃ (msg_mcc : Message), InDomain sourceTheory.sig .msg msg_mcc ∧ (∃ (time_t01 : Rat), (∃ (time_t02 : Rat), (∃ (time_t03 : Rat), (∃ (time_t04 : Rat), (∃ (time_t05 : Rat), (∃ (time_t06 : Rat), ((observed "Terminal_Created" [cls msg_cty, cls msg_curr, cls (.pub "nontransport".toUTF8)] time_t01) ∧ ((observed "Terminal_TTQ_out" [cls msg_PDOL, cls (.pub "nontransport".toUTF8), cls (.pub "Low".toUTF8)] time_t02) ∧ ((observed "ComputeCVR" [cls msg_valuecard, cls (.pub "transport".toUTF8), cls msg_CDCVM_noCDCVM1] time_t03) ∧ ((observed "Card_PostGPO" [cls msg_PAN, cls msg_PDOL1, cls msg_valuecard, cls (.pub "transport".toUTF8), cls msg_CDCVM_noCDCVM1] time_t04) ∧ ((observed "Terminal_AC_in" [cls msg_PDOL, cls (.pub "nontransport".toUTF8), cls msg_value, cls msg_CDCVM_noCDCVM] time_t05) ∧ ((observed "Bank_Got_AC" [cls msg_PAN, cls msg_valuecard, cls (.pub "noAuth".toUTF8), cls (.pub "High".toUTF8), cls msg_formatIAD, cls msg_mcc] time_t06) ∧ ((time_t01 < time_t02) ∧ ((time_t02 < time_t03) ∧ ((time_t03 < time_t04) ∧ ((time_t04 < time_t05) ∧ ((time_t05 < time_t06) ∧ (∀ (msg_event : Message), InDomain sourceTheory.sig .msg msg_event → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyOnce" [cls msg_event] time_i) ∧ (observed "OnlyOnce" [cls msg_event] time_j)) → (time_i = time_j)))))))))))))))))))))))))))))))))
  refine ⟨m23.term, m23.built, m24.term, m24.built, m45.term, m45.built, m102.term, m102.built, m15.term, m15.built, m8.term, m8.built, m37.term, m37.built, m37.term, m37.built, m8.term, m8.built, m19.term, m19.built, m19.term, m19.built, 24, 27, 28, 40, 72, 74, ?_⟩
  refine ⟨?_, ?_⟩
  · exact (hasAction_sound (i := 23) (rep := rep) («as» := witness) (name := "Terminal_Created") (args := [m23.term, m24.term, (.pub "nontransport".toUTF8)]) (by decide +kernel))
  · refine ⟨?_, ?_⟩
    · exact (hasAction_sound (i := 26) (rep := rep) («as» := witness) (name := "Terminal_TTQ_out") (args := [m102.term, (.pub "nontransport".toUTF8), (.pub "Low".toUTF8)]) (by decide +kernel))
    · refine ⟨?_, ?_⟩
      · exact (hasAction_sound (i := 27) (rep := rep) («as» := witness) (name := "ComputeCVR") (args := [m8.term, (.pub "transport".toUTF8), m37.term]) (by decide +kernel))
      · refine ⟨?_, ?_⟩
        · exact (hasAction_sound (i := 39) (rep := rep) («as» := witness) (name := "Card_PostGPO") (args := [m45.term, m15.term, m8.term, (.pub "transport".toUTF8), m37.term]) (by decide +kernel))
        · refine ⟨?_, ?_⟩
          · exact (hasAction_sound (i := 71) (rep := rep) («as» := witness) (name := "Terminal_AC_in") (args := [m102.term, (.pub "nontransport".toUTF8), m8.term, m37.term]) (by decide +kernel))
          · refine ⟨?_, ?_⟩
            · exact (hasAction_sound (i := 73) (rep := rep) («as» := witness) (name := "Bank_Got_AC") (args := [m45.term, m8.term, (.pub "noAuth".toUTF8), (.pub "High".toUTF8), m19.term, m19.term]) (by decide +kernel))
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
                      · intro x_155 _ t_156 t_157
                        rintro ⟨h_158, h_159⟩
                        rcases rowsA_OnlyOnce h_158 with ⟨rfl, e_160⟩ | ⟨rfl, e_167⟩ | ⟨rfl, e_174⟩ | ⟨rfl, e_181⟩ | ⟨rfl, e_188⟩ | ⟨rfl, e_195⟩
                        · rcases rowsA_OnlyOnce h_159 with ⟨rfl, e_161⟩ | ⟨rfl, e_162⟩ | ⟨rfl, e_163⟩ | ⟨rfl, e_164⟩ | ⟨rfl, e_165⟩ | ⟨rfl, e_166⟩
                          · decide
                          · exact absurd (e_160.symm.trans e_162) (distinctFreeMessages m118.term m119.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                          · exact absurd (e_160.symm.trans e_163) (distinctFreeMessages m118.term m120.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                          · exact absurd (e_160.symm.trans e_164) (distinctFreeMessages m118.term m121.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                          · exact absurd (e_160.symm.trans e_165) (distinctFreeMessages m118.term m122.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                          · exact absurd (e_160.symm.trans e_166) (distinctFreeMessages m118.term m123.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                        · rcases rowsA_OnlyOnce h_159 with ⟨rfl, e_168⟩ | ⟨rfl, e_169⟩ | ⟨rfl, e_170⟩ | ⟨rfl, e_171⟩ | ⟨rfl, e_172⟩ | ⟨rfl, e_173⟩
                          · exact absurd (e_167.symm.trans e_168) (distinctFreeMessages m119.term m118.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                          · decide
                          · exact absurd (e_167.symm.trans e_170) (distinctFreeMessages m119.term m120.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                          · exact absurd (e_167.symm.trans e_171) (distinctFreeMessages m119.term m121.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                          · exact absurd (e_167.symm.trans e_172) (distinctFreeMessages m119.term m122.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                          · exact absurd (e_167.symm.trans e_173) (distinctFreeMessages m119.term m123.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                        · rcases rowsA_OnlyOnce h_159 with ⟨rfl, e_175⟩ | ⟨rfl, e_176⟩ | ⟨rfl, e_177⟩ | ⟨rfl, e_178⟩ | ⟨rfl, e_179⟩ | ⟨rfl, e_180⟩
                          · exact absurd (e_174.symm.trans e_175) (distinctFreeMessages m120.term m118.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                          · exact absurd (e_174.symm.trans e_176) (distinctFreeMessages m120.term m119.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                          · decide
                          · exact absurd (e_174.symm.trans e_178) (distinctFreeMessages m120.term m121.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                          · exact absurd (e_174.symm.trans e_179) (distinctFreeMessages m120.term m122.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                          · exact absurd (e_174.symm.trans e_180) (distinctFreeMessages m120.term m123.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                        · rcases rowsA_OnlyOnce h_159 with ⟨rfl, e_182⟩ | ⟨rfl, e_183⟩ | ⟨rfl, e_184⟩ | ⟨rfl, e_185⟩ | ⟨rfl, e_186⟩ | ⟨rfl, e_187⟩
                          · exact absurd (e_181.symm.trans e_182) (distinctFreeMessages m121.term m118.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                          · exact absurd (e_181.symm.trans e_183) (distinctFreeMessages m121.term m119.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                          · exact absurd (e_181.symm.trans e_184) (distinctFreeMessages m121.term m120.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                          · decide
                          · exact absurd (e_181.symm.trans e_186) (distinctFreeMessages m121.term m122.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                          · exact absurd (e_181.symm.trans e_187) (distinctFreeMessages m121.term m123.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                        · rcases rowsA_OnlyOnce h_159 with ⟨rfl, e_189⟩ | ⟨rfl, e_190⟩ | ⟨rfl, e_191⟩ | ⟨rfl, e_192⟩ | ⟨rfl, e_193⟩ | ⟨rfl, e_194⟩
                          · exact absurd (e_188.symm.trans e_189) (distinctFreeMessages m122.term m118.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                          · exact absurd (e_188.symm.trans e_190) (distinctFreeMessages m122.term m119.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                          · exact absurd (e_188.symm.trans e_191) (distinctFreeMessages m122.term m120.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                          · exact absurd (e_188.symm.trans e_192) (distinctFreeMessages m122.term m121.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                          · decide
                          · exact absurd (e_188.symm.trans e_194) (distinctFreeMessages m122.term m123.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                        · rcases rowsA_OnlyOnce h_159 with ⟨rfl, e_196⟩ | ⟨rfl, e_197⟩ | ⟨rfl, e_198⟩ | ⟨rfl, e_199⟩ | ⟨rfl, e_200⟩ | ⟨rfl, e_201⟩
                          · exact absurd (e_195.symm.trans e_196) (distinctFreeMessages m123.term m118.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                          · exact absurd (e_195.symm.trans e_197) (distinctFreeMessages m123.term m119.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                          · exact absurd (e_195.symm.trans e_198) (distinctFreeMessages m123.term m120.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                          · exact absurd (e_195.symm.trans e_199) (distinctFreeMessages m123.term m121.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                          · exact absurd (e_195.symm.trans e_200) (distinctFreeMessages m123.term m122.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
                          · decide

#tamarin_check_axioms proof

end Mobile_Visa_EMV_with_MagicBytes.applePay_attack
