import TamarinDyLean.ProtocolProofs.GroundSingle
import External.emv_relay_mobile_visa.Mobile_Visa.Trace
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace Mobile_Visa_EMV_with_MagicBytes.terminalModes_CDCVM_aligned_at_bankEnd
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
private def m8 : Value sourceTheory.sig := .pub "?value"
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
private def m31 : Value sourceTheory.sig := .pub "noAuth"
private def m32 : Value sourceTheory.sig := .pub "transport"
private def m33 : Value sourceTheory.sig := .pub "EMV"
private def m34 : Value sourceTheory.sig := .pub "?furtherData"
private def m35 : Value sourceTheory.sig := .pub "EMVDDA"
private def m36 : Value sourceTheory.sig := .pub "$furtherData.1"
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
private def m61 : Value sourceTheory.sig := .pub "?expDate"
private def m62 : Value sourceTheory.sig := .pub "High"
private def m63 : Value sourceTheory.sig := .app "pair" [m31, m62] (by decide)
private def m64 : Value sourceTheory.sig := .pub "?format"
private def m65 : Value sourceTheory.sig := .pub "?CID"
private def m66 : Value sourceTheory.sig := .app "pair" [m63, m64] (by decide)
private def m67 : Value sourceTheory.sig := .app "pair" [m65, m66] (by decide)
private def m68 : Value sourceTheory.sig := .pub "?ATC"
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
private def m80 : Value sourceTheory.sig := .pub "nontransport"
private def m81 : Value sourceTheory.sig := .pub "NoMagicBytes"
private def m82 : Value sourceTheory.sig := .pub "a"
private def m83 : Value sourceTheory.sig := .pub "b"
private def m84 : Value sourceTheory.sig := .app "country" [m82] (by decide)
private def m85 : Value sourceTheory.sig := .app "currency" [m83] (by decide)
private def m86 : Value sourceTheory.sig := .pub "Low"
private def m87 : Value sourceTheory.sig := .pub "$amount"
private def m88 : Value sourceTheory.sig := .pub "YYMMDD"
private def m89 : Value sourceTheory.sig := .pub "Purchase"
private def m90 : Value sourceTheory.sig := .pub "$Terminal"
private def m91 : Value sourceTheory.sig := .fresh 57
private def m92 : Value sourceTheory.sig := .pub "Visa"
private def m93 : Value sourceTheory.sig := .pub "1"
private def m94 : Value sourceTheory.sig := .app "pair" [m92, m93] (by decide)
private def m95 : Value sourceTheory.sig := .app "pair" [m91, m94] (by decide)
private def m96 : Value sourceTheory.sig := .fresh 52
private def m97 : Value sourceTheory.sig := .app "pair" [m89, m96] (by decide)
private def m98 : Value sourceTheory.sig := .app "pair" [m88, m97] (by decide)
private def m99 : Value sourceTheory.sig := .app "pair" [m85, m98] (by decide)
private def m100 : Value sourceTheory.sig := .app "pair" [m84, m99] (by decide)
private def m101 : Value sourceTheory.sig := .app "pair" [m86, m100] (by decide)
private def m102 : Value sourceTheory.sig := .app "pair" [m87, m101] (by decide)
private def m103 : Value sourceTheory.sig := .app "pair" [m43, m102] (by decide)
private def m104 : Value sourceTheory.sig := .app "pair" [m72, m80] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m70, m104] (by decide)
private def m106 : Value sourceTheory.sig := .app "pair" [m68, m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "pair" [m103, m106] (by decide)
private def m108 : Value sourceTheory.sig := .app "pair" [m63, m107] (by decide)
private def m109 : Value sourceTheory.sig := .app "pair" [m77, m108] (by decide)
private def m110 : Value sourceTheory.sig := .app "pair" [m39, m109] (by decide)
private def m111 : Value sourceTheory.sig := .pub "Amount"
private def m112 : Value sourceTheory.sig := .app "pair" [m87, m111] (by decide)
private def m113 : Value sourceTheory.sig := .pub "Card"
private def m114 : Value sourceTheory.sig := .app "pair" [m30, m113] (by decide)
private def m115 : Value sourceTheory.sig := .app "pair" [m39, m114] (by decide)
private def m116 : Value sourceTheory.sig := .pub "Bank"
private def m117 : Value sourceTheory.sig := .app "pair" [m68, m116] (by decide)
private def m118 : Value sourceTheory.sig := .app "pair" [m39, m117] (by decide)
private def m119 : Value sourceTheory.sig := .pub "CA"
private def m120 : Value sourceTheory.sig := .pub "$Terminal.1"
private def m121 : Value sourceTheory.sig := .pub "Terminal"
private def m122 : Value sourceTheory.sig := .pub "Zero"

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "MagicBytes",
    publicName sourceTheory "GET_PROCESSING_OPTIONS",
    publicName sourceTheory "?TTQ",
    publicName sourceTheory "$amount.1",
    publicName sourceTheory "?value",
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
    -- ModeSelector
    GroundBindings.protocolStep sourceTheory 17 (by decide) {},
    -- computeCVR_Transport
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
        messages := [("TTQ", m12), ("UN", m1), ("country", m6), ("currency", m4), ("date", m2), ("typeP", m0), ("value", m8)],
        publicNames := [("amount", "$amount.1")] },
    fresh sourceTheory 8,
    -- Generate_ATC
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("ATC", 8)] },
    -- Generate_Amount_Low
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        publicNames := [("amount", "$amount")] },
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
    -- Card_Responds_To_GPO_EMV_Visa_Apple
    GroundBindings.protocolStep sourceTheory 23 (by decide) {
        fresh := [("MK", 28), ("PAN", 25), ("expDate", 26), ("privkCard", 27)],
        messages := [("ATC", m30), ("CDCVM_noCDCVM", m31), ("TTQ", m12), ("UN", m1), ("country", m6), ("currency", m4), ("date", m2), ("perceivedAppMode", m32), ("typeP", m0), ("value", m8), ("valueType", m8)],
        publicNames := [("Bank", "$Bank"), ("amount", "$amount.1"), ("furtherData", "$furtherData.1")] },
    publicName sourceTheory "EMV",
    publicName sourceTheory "?furtherData",
    construct sourceTheory "pair" [m33, m34] (by decide +kernel),
    publicName sourceTheory "AFL",
    observe sourceTheory m60,
    construct sourceTheory "snd" [m60] (by decide +kernel),
    construct sourceTheory "snd" [m59] (by decide +kernel),
    construct sourceTheory "fst" [m58] (by decide +kernel),
    construct sourceTheory "fst" [m41] (by decide +kernel),
    publicName sourceTheory "?expDate",
    construct sourceTheory "pair" [m39, m61] (by decide +kernel),
    publicName sourceTheory "IADmobile",
    publicName sourceTheory "?CID",
    publicName sourceTheory "noAuth",
    publicName sourceTheory "High",
    construct sourceTheory "pair" [m31, m62] (by decide +kernel),
    publicName sourceTheory "?format",
    construct sourceTheory "pair" [m63, m64] (by decide +kernel),
    construct sourceTheory "pair" [m65, m66] (by decide +kernel),
    construct sourceTheory "pair" [m42, m67] (by decide +kernel),
    publicName sourceTheory "?AC",
    publicName sourceTheory "?ATC",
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
        messages := [("mode", m80), ("optBytes", m81), ("val1", m82), ("val2", m83)],
        publicNames := [("Terminal", "$Terminal.2")] },
    fresh sourceTheory 52,
    -- Terminal_Sends_GPO_AnyValue_AnyMode_Visa
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
        fresh := [("UN", 52)],
        messages := [("cty", m84), ("curr", m85), ("mode", m80), ("optBytes", m81), ("value", m86)],
        publicNames := [("Terminal", "$Terminal.1"), ("amount", "$amount")] },
    fresh sourceTheory 57,
    -- NonTransportTerminal_Receives_Records_EMV_Visa
    GroundBindings.protocolStep sourceTheory 25 (by decide) {
        fresh := [("UN", 52), ("channelID", 57)],
        messages := [("AC", m70), ("ATC", m68), ("CDCVM_noCDCVM", m31), ("CID", m65), ("CTQ", m31), ("PAN", m39), ("TTQ", m43), ("amount", m87), ("cty", m84), ("curr", m85), ("date", m88), ("expDate", m61), ("furtherData", m34), ("mode", m80), ("perceivedAppMode", m64), ("pubkBank", m22), ("sign2", m28), ("typeP", m89), ("value", m86), ("valueType", m62)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA"), ("Terminal", "$Terminal")] },
    -- Terminal_Bank_Network
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("R", m20), ("S", m90), ("channelID", m95), ("msg", m110)] },
    -- Bank_Receives_AC_Visa_noIAD_check
    GroundBindings.protocolStep sourceTheory 29 (by decide) {
        fresh := [("MK", 28), ("PAN", 25)],
        messages := [("AC", m70), ("AIP", m77), ("ATC", m68), ("CID", m65), ("CVM", m63), ("MCC", m80), ("UN", m96), ("amount", m87), ("cardValidation", m31), ("cardValue", m62), ("channelID", m91), ("cty", m84), ("curr", m85), ("date", m88), ("format", m64), ("typeP", m89), ("value", m86)],
        publicNames := [("Bank", "$Bank"), ("Terminal", "$Terminal")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Bank_Got_AC {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Bank_Got_AC" xs q) :
    (q = 74 ∧ xs = [cls m39.term, cls m86.term, cls m31.term, cls m62.term, cls m80.term, cls m80.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(74, [m39.term, m86.term, m31.term, m62.term, m80.term, m80.term])] at hr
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

private theorem possibilities_Once {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Once" xs q) :
    (q = 25 ∧ xs = [cls m112.term]) ∨
    (q = 27 ∧ xs = [cls m23.term]) ∨
    (q = 29 ∧ xs = [cls m20.term]) ∨
    (q = 35 ∧ xs = [cls m115.term]) ∨
    (q = 74 ∧ xs = [cls m118.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(25, [m112.term]), (27, [m23.term]), (29, [m20.term]), (35, [m115.term]), (74, [m118.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))

private theorem possibilities_Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1 {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1" xs q) :
    (q = 70 ∧ xs = [cls m80.term, cls m86.term, cls m80.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(70, [m80.term, m86.term, m80.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Role {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Role" xs q) :
    (q = 27 ∧ xs = [cls m23.term, cls m119.term]) ∨
    (q = 29 ∧ xs = [cls m20.term, cls m116.term]) ∨
    (q = 34 ∧ xs = [cls m39.term, cls m113.term]) ∨
    (q = 35 ∧ xs = [cls m39.term, cls m113.term]) ∨
    (q = 70 ∧ xs = [cls m120.term, cls m121.term]) ∨
    (q = 72 ∧ xs = [cls m90.term, cls m121.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(27, [m23.term, m119.term]), (29, [m20.term, m116.term]), (34, [m39.term, m113.term]), (35, [m39.term, m113.term]), (70, [m120.term, m121.term]), (72, [m90.term, m121.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))

private theorem rowsA_Card_PostGPO {q : Rat} {a0 a1 a2 a3 a4 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Card_PostGPO" [a0, a1, a2, a3, a4] q) :
    (q = 35 ∧ a0 = cls m39.term ∧ a1 = cls m15.term ∧ a2 = cls m8.term ∧ a3 = cls m32.term ∧ a4 = cls m31.term) := by
  rcases possibilities_Card_PostGPO h with ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; injection hx with e3 hx; injection hx with e4 hx; exact ⟨hq, e0, e1, e2, e3, e4⟩

private theorem rowsA_Once {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Once" [a0] q) :
    (q = 25 ∧ a0 = cls m112.term) ∨
    (q = 27 ∧ a0 = cls m23.term) ∨
    (q = 29 ∧ a0 = cls m20.term) ∨
    (q = 35 ∧ a0 = cls m115.term) ∨
    (q = 74 ∧ a0 = cls m118.term) := by
  rcases possibilities_Once h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; exact Or.inl ⟨hq, e0⟩
  · injection hx with e0 hx; exact Or.inr (Or.inl ⟨hq, e0⟩)
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0⟩))))

private theorem rowsA_Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1 {q : Rat} {a0 a1 a2 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1" [a0, a1, a2] q) :
    (q = 70 ∧ a0 = cls m80.term ∧ a1 = cls m86.term ∧ a2 = cls m80.term) := by
  rcases possibilities_Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1 h with ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact ⟨hq, e0, e1, e2⟩

private theorem rowsA_Role {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Role" [a0, a1] q) :
    (q = 27 ∧ a0 = cls m23.term ∧ a1 = cls m119.term) ∨
    (q = 29 ∧ a0 = cls m20.term ∧ a1 = cls m116.term) ∨
    (q = 34 ∧ a0 = cls m39.term ∧ a1 = cls m113.term) ∨
    (q = 35 ∧ a0 = cls m39.term ∧ a1 = cls m113.term) ∨
    (q = 70 ∧ a0 = cls m120.term ∧ a1 = cls m121.term) ∨
    (q = 72 ∧ a0 = cls m90.term ∧ a1 = cls m121.term) := by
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
  · exact Msg.cls_eq_iff.mp (e_5.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m80.term = rep.repr (.pub "nontransport".toUTF8))).trans (rep.sound _))))
  · intro h_8
    exact absurd (e_6.symm.trans (Msg.cls_eq_iff.mpr h_8)) (distinctFreeMessages m86.term m122.term (by decide +kernel) (by decide +kernel) (by decide +kernel))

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
    · exact absurd (e_34.symm.trans e_36) (distinctFreeMessages m112.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_34.symm.trans e_37) (distinctFreeMessages m112.term m20.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_34.symm.trans e_38) (distinctFreeMessages m112.term m115.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_34.symm.trans e_39) (distinctFreeMessages m112.term m118.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Once h_33 with ⟨rfl, e_41⟩ | ⟨rfl, e_42⟩ | ⟨rfl, e_43⟩ | ⟨rfl, e_44⟩ | ⟨rfl, e_45⟩
    · exact absurd (e_40.symm.trans e_41) (distinctFreeMessages m23.term m112.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide
    · exact absurd (e_40.symm.trans e_43) (distinctFreeMessages m23.term m20.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_40.symm.trans e_44) (distinctFreeMessages m23.term m115.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_40.symm.trans e_45) (distinctFreeMessages m23.term m118.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Once h_33 with ⟨rfl, e_47⟩ | ⟨rfl, e_48⟩ | ⟨rfl, e_49⟩ | ⟨rfl, e_50⟩ | ⟨rfl, e_51⟩
    · exact absurd (e_46.symm.trans e_47) (distinctFreeMessages m20.term m112.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_46.symm.trans e_48) (distinctFreeMessages m20.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide
    · exact absurd (e_46.symm.trans e_50) (distinctFreeMessages m20.term m115.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_46.symm.trans e_51) (distinctFreeMessages m20.term m118.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Once h_33 with ⟨rfl, e_53⟩ | ⟨rfl, e_54⟩ | ⟨rfl, e_55⟩ | ⟨rfl, e_56⟩ | ⟨rfl, e_57⟩
    · exact absurd (e_52.symm.trans e_53) (distinctFreeMessages m115.term m112.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_52.symm.trans e_54) (distinctFreeMessages m115.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_52.symm.trans e_55) (distinctFreeMessages m115.term m20.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide
    · exact absurd (e_52.symm.trans e_57) (distinctFreeMessages m115.term m118.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Once h_33 with ⟨rfl, e_59⟩ | ⟨rfl, e_60⟩ | ⟨rfl, e_61⟩ | ⟨rfl, e_62⟩ | ⟨rfl, e_63⟩
    · exact absurd (e_58.symm.trans e_59) (distinctFreeMessages m118.term m112.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_58.symm.trans e_60) (distinctFreeMessages m118.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_58.symm.trans e_61) (distinctFreeMessages m118.term m20.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_58.symm.trans e_62) (distinctFreeMessages m118.term m115.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide

private theorem law_unique_role : Models sourceTheory.sig (actionsTrace witness) Mobile_Visa_EMV_with_MagicBytes.unique_role.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (msg_r1 : Message), InDomain sourceTheory.sig .msg msg_r1 → (∀ (msg_r2 : Message), InDomain sourceTheory.sig .msg msg_r2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Role" [cls msg_A, cls msg_r1] time_i) ∧ (observed "Role" [cls msg_A, cls msg_r2] time_j)) → (EqE sourceTheory.sig.equations msg_r1 msg_r2)))))))
  intro x_64 _ x_65 _ x_66 _ t_67 t_68
  rintro ⟨h_69, h_70⟩
  rcases rowsA_Role h_69 with ⟨rfl, e_71, e_72⟩ | ⟨rfl, e_85, e_86⟩ | ⟨rfl, e_99, e_100⟩ | ⟨rfl, e_113, e_114⟩ | ⟨rfl, e_127, e_128⟩ | ⟨rfl, e_141, e_142⟩
  · rcases rowsA_Role h_70 with ⟨rfl, e_73, e_74⟩ | ⟨rfl, e_75, e_76⟩ | ⟨rfl, e_77, e_78⟩ | ⟨rfl, e_79, e_80⟩ | ⟨rfl, e_81, e_82⟩ | ⟨rfl, e_83, e_84⟩
    · exact Msg.cls_eq_iff.mp (e_72.trans e_74.symm)
    · exact absurd (e_71.symm.trans e_75) (distinctFreeMessages m23.term m20.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_71.symm.trans e_77) (distinctFreeMessages m23.term m39.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_71.symm.trans e_79) (distinctFreeMessages m23.term m39.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_71.symm.trans e_81) (distinctFreeMessages m23.term m120.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_71.symm.trans e_83) (distinctFreeMessages m23.term m90.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_70 with ⟨rfl, e_87, e_88⟩ | ⟨rfl, e_89, e_90⟩ | ⟨rfl, e_91, e_92⟩ | ⟨rfl, e_93, e_94⟩ | ⟨rfl, e_95, e_96⟩ | ⟨rfl, e_97, e_98⟩
    · exact absurd (e_85.symm.trans e_87) (distinctFreeMessages m20.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_86.trans e_90.symm)
    · exact absurd (e_85.symm.trans e_91) (distinctFreeMessages m20.term m39.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_85.symm.trans e_93) (distinctFreeMessages m20.term m39.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_85.symm.trans e_95) (distinctFreeMessages m20.term m120.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_85.symm.trans e_97) (distinctFreeMessages m20.term m90.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_70 with ⟨rfl, e_101, e_102⟩ | ⟨rfl, e_103, e_104⟩ | ⟨rfl, e_105, e_106⟩ | ⟨rfl, e_107, e_108⟩ | ⟨rfl, e_109, e_110⟩ | ⟨rfl, e_111, e_112⟩
    · exact absurd (e_99.symm.trans e_101) (distinctFreeMessages m39.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_99.symm.trans e_103) (distinctFreeMessages m39.term m20.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_100.trans e_106.symm)
    · exact Msg.cls_eq_iff.mp (e_100.trans e_108.symm)
    · exact absurd (e_99.symm.trans e_109) (distinctFreeMessages m39.term m120.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_99.symm.trans e_111) (distinctFreeMessages m39.term m90.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_70 with ⟨rfl, e_115, e_116⟩ | ⟨rfl, e_117, e_118⟩ | ⟨rfl, e_119, e_120⟩ | ⟨rfl, e_121, e_122⟩ | ⟨rfl, e_123, e_124⟩ | ⟨rfl, e_125, e_126⟩
    · exact absurd (e_113.symm.trans e_115) (distinctFreeMessages m39.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_113.symm.trans e_117) (distinctFreeMessages m39.term m20.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_114.trans e_120.symm)
    · exact Msg.cls_eq_iff.mp (e_114.trans e_122.symm)
    · exact absurd (e_113.symm.trans e_123) (distinctFreeMessages m39.term m120.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_113.symm.trans e_125) (distinctFreeMessages m39.term m90.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_70 with ⟨rfl, e_129, e_130⟩ | ⟨rfl, e_131, e_132⟩ | ⟨rfl, e_133, e_134⟩ | ⟨rfl, e_135, e_136⟩ | ⟨rfl, e_137, e_138⟩ | ⟨rfl, e_139, e_140⟩
    · exact absurd (e_127.symm.trans e_129) (distinctFreeMessages m120.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_127.symm.trans e_131) (distinctFreeMessages m120.term m20.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_127.symm.trans e_133) (distinctFreeMessages m120.term m39.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_127.symm.trans e_135) (distinctFreeMessages m120.term m39.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_128.trans e_138.symm)
    · exact absurd (e_127.symm.trans e_139) (distinctFreeMessages m120.term m90.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Role h_70 with ⟨rfl, e_143, e_144⟩ | ⟨rfl, e_145, e_146⟩ | ⟨rfl, e_147, e_148⟩ | ⟨rfl, e_149, e_150⟩ | ⟨rfl, e_151, e_152⟩ | ⟨rfl, e_153, e_154⟩
    · exact absurd (e_141.symm.trans e_143) (distinctFreeMessages m90.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_141.symm.trans e_145) (distinctFreeMessages m90.term m20.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_141.symm.trans e_147) (distinctFreeMessages m90.term m39.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_141.symm.trans e_149) (distinctFreeMessages m90.term m39.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_141.symm.trans e_151) (distinctFreeMessages m90.term m120.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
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

theorem refutation : ¬ Mobile_Visa_EMV_with_MagicBytes.terminalModes_CDCVM_aligned_at_bankEnd := by
  intro claim
  let b : GroundBindings sourceTheory.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  have required := claim (actionsTrace witness) admissible θ b.sorted m39.term m39.built m86.term m86.built m80.term m80.built 74
    (by
      change (observed "Bank_Got_AC" [cls m39.term, cls m86.term, cls (.pub "noAuth".toUTF8), cls (.pub "High".toUTF8), cls (.pub "nontransport".toUTF8), cls m80.term] 74)
      exact (hasAction_sound (i := 73) (rep := rep) («as» := witness) (name := "Bank_Got_AC") (args := [m39.term, m86.term, (.pub "noAuth".toUTF8), (.pub "High".toUTF8), (.pub "nontransport".toUTF8), m80.term]) (by decide +kernel)))
  revert required
  change (¬ ((∃ (msg_PDOL : Message), InDomain sourceTheory.sig .msg msg_PDOL ∧ (∃ (msg_CDCVM_noCDCVM : Message), InDomain sourceTheory.sig .msg msg_CDCVM_noCDCVM ∧ (∃ (time_t01 : Rat), ((observed "Card_PostGPO" [cls m39.term, cls msg_PDOL, cls m86.term, cls (.pub "nontransport".toUTF8), cls msg_CDCVM_noCDCVM] time_t01) ∧ (time_t01 < 74))))) ∨ (∃ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A ∧ (∃ (time_a : Rat), (observed "Compromise" [cls msg_A] time_a)))))
  rintro h_156
  rcases h_156 with h_157 | h_158
  · obtain ⟨x_159, _, x_160, _, t_161, ⟨h_162, h_163⟩⟩ := h_157
    rcases rowsA_Card_PostGPO h_162 with ⟨rfl, e_164, e_165, e_166, e_167, e_168⟩
    exact absurd e_166 (distinctFreeMessages m86.term m8.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · obtain ⟨x_169, _, t_170, h_171⟩ := h_158
    exact (absent (steps := witness) (f := _) (by rfl) h_171).elim

#tamarin_check_axioms refutation

end Mobile_Visa_EMV_with_MagicBytes.terminalModes_CDCVM_aligned_at_bankEnd
