import External.emverify_visa_dda.Visa_DDA_Low_Fix.Trace
import TamarinDyLean.ProtocolProofs.GroundAC

namespace Visa_DDA_Low_Fix.executable
open Tamarin.Semantics GroundExecution
open Visa_DDA_Low_Fix

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := Visa_DDA_Low_Fix.deep

private def m0 : Value sourceTheory.sig := .pub "READ_RECORD"
private def m1 : Value sourceTheory.sig := .pub "AFL"
private def m2 : Value sourceTheory.sig := .app "pair" [m0, m1] (by decide)
private def m3 : Value sourceTheory.sig := .pub "02"
private def m4 : Value sourceTheory.sig := .pub "$Bank"
private def m5 : Value sourceTheory.sig := .fresh 14
private def m6 : Value sourceTheory.sig := .app "pk" [m5] (by decide)
private def m7 : Value sourceTheory.sig := .pub "$CA"
private def m8 : Value sourceTheory.sig := .app "pair" [m6, m7] (by decide)
private def m9 : Value sourceTheory.sig := .app "pair" [m4, m8] (by decide)
private def m10 : Value sourceTheory.sig := .app "pair" [m3, m9] (by decide)
private def m11 : Value sourceTheory.sig := .fresh 9
private def m12 : Value sourceTheory.sig := .app "sign" [m10, m11] (by decide)
private def m13 : Value sourceTheory.sig := .app "pair" [m10, m12] (by decide)
private def m14 : Value sourceTheory.sig := .pub "GET_PROCESSING_OPTIONS"
private def m15 : Value sourceTheory.sig := .pub "TC"
private def m16 : Value sourceTheory.sig := .pub "NoPIN"
private def m17 : Value sourceTheory.sig := .app "pair" [m15, m16] (by decide)
private def m18 : Value sourceTheory.sig := .pub "$amount"
private def m19 : Value sourceTheory.sig := .pub "Switzerland"
private def m20 : Value sourceTheory.sig := .pub "CHF"
private def m21 : Value sourceTheory.sig := .pub "YYMMDD"
private def m22 : Value sourceTheory.sig := .pub "Purchase"
private def m23 : Value sourceTheory.sig := .fresh 38
private def m24 : Value sourceTheory.sig := .app "pair" [m22, m23] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m21, m24] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m20, m25] (by decide)
private def m27 : Value sourceTheory.sig := .app "pair" [m19, m26] (by decide)
private def m28 : Value sourceTheory.sig := .app "pair" [m18, m27] (by decide)
private def m29 : Value sourceTheory.sig := .app "pair" [m17, m28] (by decide)
private def m30 : Value sourceTheory.sig := .app "pair" [m14, m29] (by decide)
private def m31 : Value sourceTheory.sig := .fresh 5
private def m32 : Value sourceTheory.sig := .fresh 23
private def m33 : Value sourceTheory.sig := .app "f" [m32, m31] (by decide)
private def m34 : Value sourceTheory.sig := .pub "DDA"
private def m35 : Value sourceTheory.sig := .pub "$furtherData"
private def m36 : Value sourceTheory.sig := .app "pair" [m34, m35] (by decide)
private def m37 : Value sourceTheory.sig := .pub "IAD"
private def m38 : Value sourceTheory.sig := .app "pair" [m37, m15] (by decide)
private def m39 : Value sourceTheory.sig := .app "pair" [m31, m38] (by decide)
private def m40 : Value sourceTheory.sig := .app "pair" [m36, m39] (by decide)
private def m41 : Value sourceTheory.sig := .app "pair" [m29, m40] (by decide)
private def m42 : Value sourceTheory.sig := .app "MAC" [m33, m41] (by decide)
private def m43 : Value sourceTheory.sig := .pub "04"
private def m44 : Value sourceTheory.sig := .fresh 20
private def m45 : Value sourceTheory.sig := .fresh 22
private def m46 : Value sourceTheory.sig := .app "pk" [m45] (by decide)
private def m47 : Value sourceTheory.sig := .app "pair" [m46, m4] (by decide)
private def m48 : Value sourceTheory.sig := .app "pair" [m44, m47] (by decide)
private def m49 : Value sourceTheory.sig := .app "pair" [m43, m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "sign" [m49, m5] (by decide)
private def m51 : Value sourceTheory.sig := .app "pair" [m49, m50] (by decide)
private def m52 : Value sourceTheory.sig := .pub "05"
private def m53 : Value sourceTheory.sig := .fresh 21
private def m54 : Value sourceTheory.sig := .app "pair" [m44, m53] (by decide)
private def m55 : Value sourceTheory.sig := .app "pair" [m31, m16] (by decide)
private def m56 : Value sourceTheory.sig := .app "pair" [m15, m55] (by decide)
private def m57 : Value sourceTheory.sig := .app "pair" [m42, m56] (by decide)
private def m58 : Value sourceTheory.sig := .app "pair" [m38, m57] (by decide)
private def m59 : Value sourceTheory.sig := .app "pair" [m54, m58] (by decide)
private def m60 : Value sourceTheory.sig := .app "pair" [m1, m59] (by decide)
private def m61 : Value sourceTheory.sig := .app "pair" [m36, m60] (by decide)
private def m62 : Value sourceTheory.sig := .fresh 47
private def m63 : Value sourceTheory.sig := .app "pair" [m38, m36] (by decide)
private def m64 : Value sourceTheory.sig := .app "pair" [m23, m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "pair" [m16, m64] (by decide)
private def m66 : Value sourceTheory.sig := .app "pair" [m31, m65] (by decide)
private def m67 : Value sourceTheory.sig := .app "pair" [m29, m66] (by decide)
private def m68 : Value sourceTheory.sig := .app "pair" [m42, m67] (by decide)
private def m69 : Value sourceTheory.sig := .app "pair" [m15, m68] (by decide)
private def m70 : Value sourceTheory.sig := .app "pair" [m62, m69] (by decide)
private def m71 : Value sourceTheory.sig := .app "pair" [m52, m70] (by decide)
private def m72 : Value sourceTheory.sig := .app "sign" [m71, m45] (by decide)
private def m73 : Value sourceTheory.sig := .app "pair" [m16, m72] (by decide)
private def m74 : Value sourceTheory.sig := .app "pair" [m62, m73] (by decide)
private def m75 : Value sourceTheory.sig := .app "pair" [m51, m74] (by decide)
private def m76 : Value sourceTheory.sig := .app "pair" [m13, m75] (by decide)
private def m77 : Value sourceTheory.sig := .app "pair" [m7, m76] (by decide)
private def m78 : Value sourceTheory.sig := .app "pair" [m53, m77] (by decide)
private def m79 : Value sourceTheory.sig := .app "pair" [m44, m78] (by decide)
private def m80 : Value sourceTheory.sig := .pub "?expDate.1"
private def m81 : Value sourceTheory.sig := .app "pair" [m80, m77] (by decide)
private def m82 : Value sourceTheory.sig := .app "pair" [m44, m81] (by decide)
private def m83 : Value sourceTheory.sig := .app "pair" [m44, m80] (by decide)
private def m84 : Value sourceTheory.sig := .app "pair" [m83, m58] (by decide)
private def m85 : Value sourceTheory.sig := .app "pair" [m1, m84] (by decide)
private def m86 : Value sourceTheory.sig := .app "pair" [m36, m85] (by decide)
private def m87 : Value sourceTheory.sig := .app "pk" [m11] (by decide)
private def m88 : Value sourceTheory.sig := .pub "01"
private def m89 : Value sourceTheory.sig := .app "pair" [m87, m7] (by decide)
private def m90 : Value sourceTheory.sig := .app "pair" [m7, m89] (by decide)
private def m91 : Value sourceTheory.sig := .app "pair" [m88, m90] (by decide)
private def m92 : Value sourceTheory.sig := .app "sign" [m91, m11] (by decide)
private def m93 : Value sourceTheory.sig := .pub "Null"
private def m94 : Value sourceTheory.sig := .pub "$Terminal"
private def m95 : Value sourceTheory.sig := .fresh 61
private def m96 : Value sourceTheory.sig := .pub "Visa"
private def m97 : Value sourceTheory.sig := .pub "1"
private def m98 : Value sourceTheory.sig := .app "pair" [m96, m97] (by decide)
private def m99 : Value sourceTheory.sig := .app "pair" [m95, m98] (by decide)
private def m100 : Value sourceTheory.sig := .app "pair" [m42, m38] (by decide)
private def m101 : Value sourceTheory.sig := .app "pair" [m31, m100] (by decide)
private def m102 : Value sourceTheory.sig := .app "pair" [m29, m101] (by decide)
private def m103 : Value sourceTheory.sig := .app "pair" [m16, m102] (by decide)
private def m104 : Value sourceTheory.sig := .app "pair" [m36, m103] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m44, m104] (by decide)
private def m106 : Value sourceTheory.sig := .app "pair" [m105, m93] (by decide)
private def m107 : Value sourceTheory.sig := .pub "ARC"
private def m108 : Value sourceTheory.sig := .app "p8" [m107] (by decide)
private def m109 : Value sourceTheory.sig := .app "xor" [m42, m108] (by decide)
private def m110 : Value sourceTheory.sig := .app "MAC_arpc" [m33, m109] (by decide)
private def m111 : Value sourceTheory.sig := .pub "Terminal"
private def m112 : Value sourceTheory.sig := .pub "Card"
private def m113 : Value sourceTheory.sig := .app "pair" [m111, m105] (by decide)
private def m114 : Value sourceTheory.sig := .app "pair" [m112, m113] (by decide)
private def m115 : Value sourceTheory.sig := .pub "Bank"
private def m116 : Value sourceTheory.sig := .app "pair" [m115, m105] (by decide)
private def m117 : Value sourceTheory.sig := .app "pair" [m112, m116] (by decide)
private def m118 : Value sourceTheory.sig := .app "pair" [m111, m116] (by decide)
private def m119 : Value sourceTheory.sig := .app "verify" [m92, m91, m87] (by decide)
private def m120 : Value sourceTheory.sig := .app "true" [] (by decide)
private def m121 : Value sourceTheory.sig := .app "verify" [m12, m10, m87] (by decide)
private def m122 : Value sourceTheory.sig := .app "verify" [m50, m49, m6] (by decide)
private def m123 : Value sourceTheory.sig := .app "verify" [m72, m71, m46] (by decide)
private def m124 : Value sourceTheory.sig := .pub "CDCVM"
private def m125 : Value sourceTheory.sig := .pub "OnlinePIN"
private def m126 : Value sourceTheory.sig := .pub "Amount"
private def m127 : Value sourceTheory.sig := .app "pair" [m18, m126] (by decide)
private def m128 : Value sourceTheory.sig := .app "pair" [m31, m112] (by decide)
private def m129 : Value sourceTheory.sig := .app "pair" [m44, m128] (by decide)
private def m130 : Value sourceTheory.sig := .app "pair" [m31, m115] (by decide)
private def m131 : Value sourceTheory.sig := .app "pair" [m44, m130] (by decide)
private def m132 : Value sourceTheory.sig := .pub "CA"
private def m133 : Value sourceTheory.sig := .app "pair" [m115, m113] (by decide)
private def m134 : Value sourceTheory.sig := .pub "ARQC"

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.pairing (by decide +kernel) (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "READ_RECORD",
    publicName sourceTheory "AFL",
    construct sourceTheory "pair" [m0, m1] (by decide +kernel),
    send sourceTheory m2,
    -- Generate_SDAD_Format_Visa
    GroundBindings.protocolStep sourceTheory 4 (by decide) {},
    fresh sourceTheory 5,
    -- Generate_ATC
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
        fresh := [("ATC", 5)] },
    fresh sourceTheory 9,
    -- Create_CA
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("privkCA", 9)],
        publicNames := [("CA", "$CA")] },
    fresh sourceTheory 14,
    -- Create_Bank
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("privkBank", 14), ("privkCA", 9)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA")] },
    fresh sourceTheory 20,
    fresh sourceTheory 21,
    fresh sourceTheory 22,
    fresh sourceTheory 23,
    -- Create_Card_Visa
    GroundBindings.protocolStep sourceTheory 39 (by decide) {
        fresh := [("MK", 23), ("PAN", 20), ("expDate", 21), ("privkBank", 14), ("privkCard", 22)],
        messages := [("certBank", m13)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA")] },
    -- Generate_SDAD_Format_Visa
    GroundBindings.protocolStep sourceTheory 4 (by decide) {},
    -- Generate_Amount_Low
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        publicNames := [("amount", "$amount")] },
    fresh sourceTheory 38,
    -- Terminal_Sends_GPO_Low_Visa
    GroundBindings.protocolStep sourceTheory 40 (by decide) {
        fresh := [("UN", 38)],
        publicNames := [("Terminal", "$Terminal"), ("amount", "$amount")] },
    observe sourceTheory m30,
    send sourceTheory m30,
    -- Card_Responds_To_GPO_DDA_Visa
    GroundBindings.protocolStep sourceTheory 43 (by decide) {
        fresh := [("MK", 23), ("PAN", 20), ("expDate", 21)],
        messages := [("ATC", m31), ("CID", m15), ("CVM", m16), ("UN", m23), ("amount", m18), ("country", m19), ("currency", m20), ("date", m21), ("type", m22)],
        publicNames := [("furtherData", "$furtherData")] },
    fresh sourceTheory 47,
    -- Card_Responds_To_ReadRecord_DDA_Visa
    GroundBindings.protocolStep sourceTheory 46 (by decide) {
        fresh := [("PAN", 20), ("expDate", 21), ("nc", 47), ("privkCard", 22)],
        messages := [("AC", m42), ("ATC", m31), ("CID", m15), ("CTQ", m16), ("IAD", m38), ("TTQ", m17), ("UN", m23), ("amount", m18), ("certBank", m13), ("certCard", m51), ("country", m19), ("currency", m20), ("date", m21), ("format", m52), ("furtherData", m35), ("type", m22)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA")] },
    observe sourceTheory m61,
    construct sourceTheory "snd" [m61] (by decide +kernel),
    construct sourceTheory "snd" [m60] (by decide +kernel),
    construct sourceTheory "fst" [m59] (by decide +kernel),
    construct sourceTheory "fst" [m54] (by decide +kernel),
    publicName sourceTheory "?expDate.1",
    observe sourceTheory m79,
    construct sourceTheory "snd" [m79] (by decide +kernel),
    construct sourceTheory "snd" [m78] (by decide +kernel),
    construct sourceTheory "pair" [m80, m77] (by decide +kernel),
    construct sourceTheory "pair" [m44, m81] (by decide +kernel),
    send sourceTheory m82,
    construct sourceTheory "fst" [m61] (by decide +kernel),
    construct sourceTheory "pair" [m44, m80] (by decide +kernel),
    construct sourceTheory "snd" [m59] (by decide +kernel),
    construct sourceTheory "pair" [m83, m58] (by decide +kernel),
    construct sourceTheory "pair" [m1, m84] (by decide +kernel),
    construct sourceTheory "pair" [m36, m85] (by decide +kernel),
    send sourceTheory m86,
    -- Terminal_Sends_ReadRecord_Visa
    GroundBindings.protocolStep sourceTheory 44 (by decide) {
        fresh := [("PAN", 20), ("UN", 38)],
        messages := [("AC", m42), ("AIP", m36), ("ATC", m31), ("CID", m15), ("CTQ", m16), ("CVM", m16), ("IAD", m38), ("acType", m15), ("country", m19), ("currency", m20), ("date", m21), ("expDate", m80), ("type", m22)],
        publicNames := [("Terminal", "$Terminal"), ("amount", "$amount")] },
    -- Terminal_Receives_Records_DDA_Visa
    GroundBindings.protocolStep sourceTheory 48 (by decide) {
        fresh := [("PAN", 20), ("UN", 38)],
        messages := [("AC", m42), ("ATC", m31), ("CID", m15), ("CTQ", m16), ("IAD", m38), ("SDAD", m72), ("TTQ", m17), ("country", m19), ("currency", m20), ("date", m21), ("expDate", m80), ("format", m52), ("furtherData", m35), ("nc", m62), ("pubkBank", m6), ("pubkCA", m87), ("pubkCard", m46), ("sign1", m92), ("sign2", m12), ("sign3", m50), ("type", m22)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA"), ("Terminal", "$Terminal"), ("amount", "$amount")] },
    -- Terminal_Processes_CVM_NoPIN_Visa
    GroundBindings.protocolStep sourceTheory 49 (by decide) {
        fresh := [("PAN", 20), ("UN", 38)],
        messages := [("AC", m42), ("AIP", m36), ("ATC", m31), ("CID", m15), ("IAD", m38), ("TTQ", m17), ("country", m19), ("currency", m20), ("date", m21), ("nc", m62), ("pubkBank", m6), ("type", m22)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA"), ("Terminal", "$Terminal"), ("amount", "$amount")] },
    fresh sourceTheory 61,
    -- Terminal_Sends_AC_Visa
    GroundBindings.protocolStep sourceTheory 52 (by decide) {
        fresh := [("PAN", 20), ("channelID", 61)],
        messages := [("AC", m42), ("AIP", m36), ("ATC", m31), ("CID", m15), ("CVM", m16), ("IAD", m38), ("PDOL", m29), ("encPIN", m93), ("nc", m62)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA"), ("Terminal", "$Terminal")] },
    -- Terminal_Commits_TC_Visa
    GroundBindings.protocolStep sourceTheory 53 (by decide) {
        fresh := [("PAN", 20), ("UN", 38), ("channelID", 61)],
        messages := [("AC", m42), ("ATC", m31), ("CVM", m16), ("IAD", m38), ("TTQ", m17), ("country", m19), ("currency", m20), ("date", m21), ("furtherData", m35), ("nc", m62), ("type", m22)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA"), ("Terminal", "$Terminal"), ("amount", "$amount")] },
    -- Terminal_Bank_Network
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("R", m4), ("S", m94), ("channelID", m99), ("msg", m106)] },
    -- Bank_Receives_AC_Visa
    GroundBindings.protocolStep sourceTheory 54 (by decide) {
        fresh := [("MK", 23), ("PAN", 20)],
        messages := [("AIP", m36), ("ATC", m31), ("CVM", m16), ("IAD", m38), ("PDOL", m29), ("channelID", m95), ("encPIN", m93)],
        publicNames := [("Bank", "$Bank"), ("Terminal", "$Terminal")] },
    -- Bank_Processes_CVM_NotOnlinePIN_Visa
    GroundBindings.protocolStep sourceTheory 56 (by decide) {
        fresh := [("PAN", 20)],
        messages := [("AC", m42), ("AIP", m36), ("ARPC", m110), ("ATC", m31), ("CVM", m16), ("IAD", m38), ("TTQ", m17), ("UN", m23), ("amount", m18), ("channelID", m95), ("country", m19), ("currency", m20), ("date", m21), ("type", m22)],
        publicNames := [("Bank", "$Bank"), ("Terminal", "$Terminal")] },
    -- Bank_Commits_Visa
    GroundBindings.protocolStep sourceTheory 57 (by decide) {
        fresh := [("PAN", 20)],
        messages := [("AC", m42), ("ARPC", m110), ("ATC", m31), ("CVM", m16), ("IAD", m38), ("TTQ", m17), ("UN", m23), ("amount", m18), ("channelID", m95), ("country", m19), ("currency", m20), ("date", m21), ("furtherData", m35), ("type", m22)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA"), ("Terminal", "$Terminal")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Commit {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Commit" xs q) :
    (q = 50 ∧ xs = [cls m111.term, cls m44.term, cls m114.term]) ∨
    (q = 54 ∧ xs = [cls m4.term, cls m44.term, cls m117.term]) ∨
    (q = 54 ∧ xs = [cls m4.term, cls m94.term, cls m118.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(50, [m111.term, m44.term, m114.term]), (54, [m4.term, m44.term, m117.term]), (54, [m4.term, m94.term, m118.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

private theorem possibilities_Compatible_CID_acType {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Compatible_CID_acType" xs q) :
    (q = 45 ∧ xs = [cls m15.term, cls m15.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(45, [m15.term, m15.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Eq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Eq" xs q) :
    (q = 46 ∧ xs = [cls m119.term, cls m120.term]) ∨
    (q = 46 ∧ xs = [cls m121.term, cls m120.term]) ∨
    (q = 46 ∧ xs = [cls m122.term, cls m120.term]) ∨
    (q = 46 ∧ xs = [cls m123.term, cls m120.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(46, [m119.term, m120.term]), (46, [m121.term, m120.term]), (46, [m122.term, m120.term]), (46, [m123.term, m120.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))

private theorem possibilities_NEq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "NEq" xs q) :
    (q = 23 ∧ xs = [cls m16.term, cls m124.term]) ∨
    (q = 53 ∧ xs = [cls m16.term, cls m125.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(23, [m16.term, m124.term]), (53, [m16.term, m125.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_Once {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Once" xs q) :
    (q = 9 ∧ xs = [cls m7.term]) ∨
    (q = 11 ∧ xs = [cls m4.term]) ∨
    (q = 18 ∧ xs = [cls m127.term]) ∨
    (q = 23 ∧ xs = [cls m129.term]) ∨
    (q = 52 ∧ xs = [cls m131.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(9, [m7.term]), (11, [m4.term]), (18, [m127.term]), (23, [m129.term]), (52, [m131.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))

private theorem possibilities_OneCard {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OneCard" xs q) :
    (q = 23 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(23, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_OneTerminal {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OneTerminal" xs q) :
    (q = 20 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(20, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Role {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Role" xs q) :
    (q = 9 ∧ xs = [cls m7.term, cls m132.term]) ∨
    (q = 11 ∧ xs = [cls m4.term, cls m115.term]) ∨
    (q = 16 ∧ xs = [cls m44.term, cls m112.term]) ∨
    (q = 20 ∧ xs = [cls m94.term, cls m111.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(9, [m7.term, m132.term]), (11, [m4.term, m115.term]), (16, [m44.term, m112.term]), (20, [m94.term, m111.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))

private theorem possibilities_Running {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Running" xs q) :
    (q = 25 ∧ xs = [cls m44.term, cls m111.term, cls m114.term]) ∨
    (q = 25 ∧ xs = [cls m44.term, cls m4.term, cls m117.term]) ∨
    (q = 49 ∧ xs = [cls m94.term, cls m4.term, cls m118.term]) ∨
    (q = 53 ∧ xs = [cls m4.term, cls m94.term, cls m133.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(25, [m44.term, m111.term, m114.term]), (25, [m44.term, m4.term, m117.term]), (49, [m94.term, m4.term, m118.term]), (53, [m4.term, m94.term, m133.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))

private theorem law_equal : Models sourceTheory.sig (actionsTrace witness) Visa_DDA_Low_Fix.equal.deep := by
  intro θ _
  change (∀ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a → (∀ (msg_b : Message), InDomain sourceTheory.sig .msg msg_b → (∀ (time_i : Rat), ((observed "Eq" [cls msg_a, cls msg_b] time_i) → (EqE sourceTheory.sig.equations msg_a msg_b)))))
  intro msg_a _ msg_b _ time_i
  rintro h0
  have rows_h0 := possibilities_Eq h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have verified1 : cls m119.term = cls m120.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m91.term else m11.term))
  have verified2 : cls m121.term = cls m120.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m10.term else m11.term))
  have verified3 : cls m122.term = cls m120.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m49.term else m5.term))
  have verified4 : cls m123.term = cls m120.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m71.term else m45.term))
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_not_equal : Models sourceTheory.sig (actionsTrace witness) Visa_DDA_Low_Fix.not_equal.deep := by
  intro θ _
  change (∀ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a → (∀ (time_i : Rat), ((observed "NEq" [cls msg_a, cls msg_a] time_i) → False)))
  intro msg_a _ time_i
  rintro h0
  have rows_h0 := possibilities_NEq h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have apart0 : cls m124.term ≠ cls m16.term :=
    distinctFreeMessages m124.term m16.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls m124.term ≠ cls m125.term :=
    distinctFreeMessages m124.term m125.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart2 : cls m16.term ≠ cls m125.term :=
    distinctFreeMessages m16.term m125.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_once : Models sourceTheory.sig (actionsTrace witness) Visa_DDA_Low_Fix.once.deep := by
  intro θ _
  change (∀ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Once" [cls msg_a] time_i) ∧ (observed "Once" [cls msg_a] time_j)) → (time_i = time_j)))))
  intro msg_a _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_Once h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Once h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m131.term ≠ cls m129.term :=
    distinctFreeMessages m131.term m129.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls m131.term ≠ cls m127.term :=
    distinctFreeMessages m131.term m127.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart2 : cls m131.term ≠ cls m4.term :=
    distinctFreeMessages m131.term m4.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart3 : cls m131.term ≠ cls m7.term :=
    distinctFreeMessages m131.term m7.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart4 : cls m129.term ≠ cls m127.term :=
    distinctFreeMessages m129.term m127.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart5 : cls m129.term ≠ cls m4.term :=
    distinctFreeMessages m129.term m4.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart6 : cls m129.term ≠ cls m7.term :=
    distinctFreeMessages m129.term m7.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart7 : cls m127.term ≠ cls m4.term :=
    distinctFreeMessages m127.term m4.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart8 : cls m127.term ≠ cls m7.term :=
    distinctFreeMessages m127.term m7.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart9 : cls m4.term ≠ cls m7.term :=
    distinctFreeMessages m4.term m7.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_unique_role : Models sourceTheory.sig (actionsTrace witness) Visa_DDA_Low_Fix.unique_role.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (msg_r1 : Message), InDomain sourceTheory.sig .msg msg_r1 → (∀ (msg_r2 : Message), InDomain sourceTheory.sig .msg msg_r2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Role" [cls msg_A, cls msg_r1] time_i) ∧ (observed "Role" [cls msg_A, cls msg_r2] time_j)) → (EqE sourceTheory.sig.equations msg_r1 msg_r2)))))))
  intro msg_A _ msg_r1 _ msg_r2 _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_Role h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Role h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m44.term ≠ cls m4.term :=
    distinctFreeMessages m44.term m4.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls m44.term ≠ cls m7.term :=
    distinctFreeMessages m44.term m7.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart2 : cls m44.term ≠ cls m94.term :=
    distinctFreeMessages m44.term m94.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart3 : cls m115.term ≠ cls m132.term :=
    distinctFreeMessages m115.term m132.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart4 : cls m115.term ≠ cls m112.term :=
    distinctFreeMessages m115.term m112.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart5 : cls m115.term ≠ cls m111.term :=
    distinctFreeMessages m115.term m111.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart6 : cls m132.term ≠ cls m112.term :=
    distinctFreeMessages m132.term m112.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart7 : cls m132.term ≠ cls m111.term :=
    distinctFreeMessages m132.term m111.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart8 : cls m112.term ≠ cls m111.term :=
    distinctFreeMessages m112.term m111.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart9 : cls m4.term ≠ cls m7.term :=
    distinctFreeMessages m4.term m7.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart10 : cls m4.term ≠ cls m94.term :=
    distinctFreeMessages m4.term m94.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart11 : cls m7.term ≠ cls m94.term :=
    distinctFreeMessages m7.term m94.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_compatibility : Models sourceTheory.sig (actionsTrace witness) Visa_DDA_Low_Fix.compatibility.deep := by
  intro θ _
  change ((∀ (time_i : Rat), ((observed "Compatible_CID_CVM" [cls (.pub "TC".toUTF8), cls (.pub "OnlinePIN".toUTF8)] time_i) → False)) ∧ (∀ (time_i : Rat), ((observed "Compatible_CID_acType" [cls (.pub "TC".toUTF8), cls (.pub "ARQC".toUTF8)] time_i) → False)))
  constructor
  · intro time_i
    rintro h0
    exact (absent (steps := witness) (f := _) (by rfl) h0).elim
  · intro time_i
    rintro h0
    have rows_h0 := possibilities_Compatible_CID_acType h0
    simp only [List.cons.injEq, and_true] at rows_h0
    have apart0 : cls m134.term ≠ cls m15.term :=
      distinctFreeMessages m134.term m15.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
    try simp only [← Msg.cls_eq_iff] at *
    exact apart0 rows_h0.2.2

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [Visa_DDA_Low_Fix.equal.deep, Visa_DDA_Low_Fix.not_equal.deep, Visa_DDA_Low_Fix.once.deep, Visa_DDA_Low_Fix.unique_role.deep, Visa_DDA_Low_Fix.compatibility.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact law_equal
  · exact law_not_equal
  · exact law_once
  · exact law_unique_role
  · exact law_compatibility

theorem proof : Visa_DDA_Low_Fix.executable := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m4.term, m4.built, m44.term, m44.built, m105.term, m105.built, 25, 50, 25, 54,
    ⟨(by decide : (25 : Rat) < 50), ⟨⟨25, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨50, rfl, ⟨by decide, by decide⟩, (.tail _ (.head _))⟩, ⟨(by decide : (25 : Rat) < 54), ⟨⟨25, rfl, ⟨by decide, by decide⟩, (.tail _ (.head _))⟩, ⟨⟨54, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨(by
      change (∀ (time_a : Rat), (∀ (time_b : Rat), (((observed "OneCard" [] time_a) ∧ (observed "OneCard" [] time_b)) → (time_a = time_b))))
      intro time_a time_b
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_OneCard h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_OneCard h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (time_a : Rat), (∀ (time_b : Rat), (((observed "OneTerminal" [] time_a) ∧ (observed "OneTerminal" [] time_b)) → (time_a = time_b))))
      intro time_a time_b
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_OneTerminal h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_OneTerminal h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (msg_B : Message), InDomain sourceTheory.sig .msg msg_B → (∀ (msg_r : Message), InDomain sourceTheory.sig .msg msg_r → (∀ (time_a : Rat), (∀ (time_b : Rat), (((observed "Role" [cls msg_A, cls msg_r] time_a) ∧ (observed "Role" [cls msg_B, cls msg_r] time_b)) → (EqE sourceTheory.sig.equations msg_A msg_B)))))))
      intro msg_A _ msg_B _ msg_r _ time_a time_b
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_Role h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_Role h1
      simp only [List.cons.injEq, and_true] at rows_h1
      have apart0 : cls m44.term ≠ cls m4.term :=
        distinctFreeMessages m44.term m4.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart1 : cls m44.term ≠ cls m7.term :=
        distinctFreeMessages m44.term m7.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart2 : cls m44.term ≠ cls m94.term :=
        distinctFreeMessages m44.term m94.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart3 : cls m115.term ≠ cls m132.term :=
        distinctFreeMessages m115.term m132.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart4 : cls m115.term ≠ cls m112.term :=
        distinctFreeMessages m115.term m112.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart5 : cls m115.term ≠ cls m111.term :=
        distinctFreeMessages m115.term m111.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart6 : cls m132.term ≠ cls m112.term :=
        distinctFreeMessages m132.term m112.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart7 : cls m132.term ≠ cls m111.term :=
        distinctFreeMessages m132.term m111.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart8 : cls m112.term ≠ cls m111.term :=
        distinctFreeMessages m112.term m111.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart9 : cls m4.term ≠ cls m7.term :=
        distinctFreeMessages m4.term m7.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart10 : cls m4.term ≠ cls m94.term :=
        distinctFreeMessages m4.term m94.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart11 : cls m7.term ≠ cls m94.term :=
        distinctFreeMessages m7.term m94.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      try simp only [← Msg.cls_eq_iff] at *
      grind), (by rintro ⟨_, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end Visa_DDA_Low_Fix.executable
