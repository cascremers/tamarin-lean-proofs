import External.ikev2_rfc8784_psk.IKEv2_PSK_main.Trace
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality

namespace IKEv2PSK_main.InitialChild_existence
open Tamarin.Semantics GroundExecution
open IKEv2PSK_main

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := IKEv2PSK_main.deep

private def m0 : Value sourceTheory.sig := .fresh 4
private def m1 : Value sourceTheory.sig := .pub "IKE_SA_INIT"
private def m2 : Value sourceTheory.sig := .pub "msg1"
private def m3 : Value sourceTheory.sig := .pub "flag_i"
private def m4 : Value sourceTheory.sig := .pub "g"
private def m5 : Value sourceTheory.sig := .fresh 5
private def m6 : Value sourceTheory.sig := .app "exp" [m4, m5] (by decide)
private def m7 : Value sourceTheory.sig := .fresh 3
private def m8 : Value sourceTheory.sig := .pub "USE_PPK"
private def m9 : Value sourceTheory.sig := .app "pair" [m7, m8] (by decide)
private def m10 : Value sourceTheory.sig := .app "pair" [m6, m9] (by decide)
private def m11 : Value sourceTheory.sig := .app "pair" [m3, m10] (by decide)
private def m12 : Value sourceTheory.sig := .app "pair" [m2, m11] (by decide)
private def m13 : Value sourceTheory.sig := .app "pair" [m1, m12] (by decide)
private def m14 : Value sourceTheory.sig := .app "pair" [m0, m13] (by decide)
private def m15 : Value sourceTheory.sig := .fresh 0
private def m16 : Value sourceTheory.sig := .fresh 17
private def m17 : Value sourceTheory.sig := .fresh 30
private def m18 : Value sourceTheory.sig := .pub "flag_r"
private def m19 : Value sourceTheory.sig := .fresh 31
private def m20 : Value sourceTheory.sig := .app "exp" [m4, m19] (by decide)
private def m21 : Value sourceTheory.sig := .fresh 29
private def m22 : Value sourceTheory.sig := .app "pair" [m21, m8] (by decide)
private def m23 : Value sourceTheory.sig := .app "pair" [m20, m22] (by decide)
private def m24 : Value sourceTheory.sig := .app "pair" [m18, m23] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m2, m24] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m1, m25] (by decide)
private def m27 : Value sourceTheory.sig := .app "pair" [m17, m26] (by decide)
private def m28 : Value sourceTheory.sig := .app "pair" [m0, m27] (by decide)
private def m29 : Value sourceTheory.sig := .fresh 13
private def m30 : Value sourceTheory.sig := .fresh 12
private def m31 : Value sourceTheory.sig := .fresh 20
private def m32 : Value sourceTheory.sig := .pub "IKE_AUTH"
private def m33 : Value sourceTheory.sig := .pub "msg2"
private def m34 : Value sourceTheory.sig := .pub "KeyPadforIKEv2"
private def m35 : Value sourceTheory.sig := .app "pair" [m31, m34] (by decide)
private def m36 : Value sourceTheory.sig := .app "h" [m35] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m7, m21] (by decide)
private def m38 : Value sourceTheory.sig := .app "exp" [m20, m5] (by decide)
private def m39 : Value sourceTheory.sig := .app "prf" [m37, m38] (by decide)
private def m40 : Value sourceTheory.sig := .app "pair" [m0, m17] (by decide)
private def m41 : Value sourceTheory.sig := .app "pair" [m21, m40] (by decide)
private def m42 : Value sourceTheory.sig := .app "pair" [m7, m41] (by decide)
private def m43 : Value sourceTheory.sig := .app "pair" [m39, m42] (by decide)
private def m44 : Value sourceTheory.sig := .pub "pi"
private def m45 : Value sourceTheory.sig := .app "select" [m43, m44] (by decide)
private def m46 : Value sourceTheory.sig := .app "h" [m45] (by decide)
private def m47 : Value sourceTheory.sig := .pub "0x01"
private def m48 : Value sourceTheory.sig := .app "pair" [m46, m47] (by decide)
private def m49 : Value sourceTheory.sig := .app "prf" [m30, m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "hmac" [m15, m49] (by decide)
private def m51 : Value sourceTheory.sig := .app "pair" [m21, m50] (by decide)
private def m52 : Value sourceTheory.sig := .app "pair" [m14, m51] (by decide)
private def m53 : Value sourceTheory.sig := .app "pair" [m36, m52] (by decide)
private def m54 : Value sourceTheory.sig := .app "h" [m53] (by decide)
private def m55 : Value sourceTheory.sig := .fresh 38
private def m56 : Value sourceTheory.sig := .pub "notify_initial_contact"
private def m57 : Value sourceTheory.sig := .pub "ppk_identity"
private def m58 : Value sourceTheory.sig := .app "pair" [m57, m29] (by decide)
private def m59 : Value sourceTheory.sig := .app "pair" [m56, m58] (by decide)
private def m60 : Value sourceTheory.sig := .app "pair" [m55, m59] (by decide)
private def m61 : Value sourceTheory.sig := .app "pair" [m54, m60] (by decide)
private def m62 : Value sourceTheory.sig := .app "pair" [m15, m61] (by decide)
private def m63 : Value sourceTheory.sig := .pub "ei"
private def m64 : Value sourceTheory.sig := .app "select" [m43, m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "h" [m64] (by decide)
private def m66 : Value sourceTheory.sig := .app "senc" [m62, m65] (by decide)
private def m67 : Value sourceTheory.sig := .pub "ai"
private def m68 : Value sourceTheory.sig := .app "select" [m43, m67] (by decide)
private def m69 : Value sourceTheory.sig := .app "h" [m68] (by decide)
private def m70 : Value sourceTheory.sig := .app "hmac" [m62, m69] (by decide)
private def m71 : Value sourceTheory.sig := .app "pair" [m66, m70] (by decide)
private def m72 : Value sourceTheory.sig := .app "pair" [m3, m71] (by decide)
private def m73 : Value sourceTheory.sig := .app "pair" [m33, m72] (by decide)
private def m74 : Value sourceTheory.sig := .app "pair" [m32, m73] (by decide)
private def m75 : Value sourceTheory.sig := .app "pair" [m17, m74] (by decide)
private def m76 : Value sourceTheory.sig := .app "pair" [m0, m75] (by decide)
private def m77 : Value sourceTheory.sig := .app "mult" [m5, m19] (by decide)
private def m78 : Value sourceTheory.sig := .app "exp" [m4, m77] (by decide)
private def m79 : Value sourceTheory.sig := .app "prf" [m37, m78] (by decide)
private def m80 : Value sourceTheory.sig := .app "pair" [m79, m42] (by decide)
private def m81 : Value sourceTheory.sig := .app "select" [m80, m44] (by decide)
private def m82 : Value sourceTheory.sig := .app "h" [m81] (by decide)
private def m83 : Value sourceTheory.sig := .app "pair" [m82, m47] (by decide)
private def m84 : Value sourceTheory.sig := .app "prf" [m30, m83] (by decide)
private def m85 : Value sourceTheory.sig := .app "hmac" [m15, m84] (by decide)
private def m86 : Value sourceTheory.sig := .app "pair" [m21, m85] (by decide)
private def m87 : Value sourceTheory.sig := .app "pair" [m14, m86] (by decide)
private def m88 : Value sourceTheory.sig := .app "pair" [m36, m87] (by decide)
private def m89 : Value sourceTheory.sig := .app "h" [m88] (by decide)
private def m90 : Value sourceTheory.sig := .app "pair" [m89, m60] (by decide)
private def m91 : Value sourceTheory.sig := .app "pair" [m15, m90] (by decide)
private def m92 : Value sourceTheory.sig := .app "select" [m80, m63] (by decide)
private def m93 : Value sourceTheory.sig := .app "h" [m92] (by decide)
private def m94 : Value sourceTheory.sig := .app "senc" [m91, m93] (by decide)
private def m95 : Value sourceTheory.sig := .app "select" [m80, m67] (by decide)
private def m96 : Value sourceTheory.sig := .app "h" [m95] (by decide)
private def m97 : Value sourceTheory.sig := .app "hmac" [m91, m96] (by decide)
private def m98 : Value sourceTheory.sig := .app "pair" [m94, m97] (by decide)
private def m99 : Value sourceTheory.sig := .app "pair" [m3, m98] (by decide)
private def m100 : Value sourceTheory.sig := .app "pair" [m33, m99] (by decide)
private def m101 : Value sourceTheory.sig := .app "pair" [m32, m100] (by decide)
private def m102 : Value sourceTheory.sig := .app "pair" [m17, m101] (by decide)
private def m103 : Value sourceTheory.sig := .app "pair" [m0, m102] (by decide)
private def m104 : Value sourceTheory.sig := .pub "pr"
private def m105 : Value sourceTheory.sig := .app "select" [m80, m104] (by decide)
private def m106 : Value sourceTheory.sig := .app "h" [m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "pair" [m106, m47] (by decide)
private def m108 : Value sourceTheory.sig := .app "prf" [m30, m107] (by decide)
private def m109 : Value sourceTheory.sig := .app "hmac" [m16, m108] (by decide)
private def m110 : Value sourceTheory.sig := .app "pair" [m7, m109] (by decide)
private def m111 : Value sourceTheory.sig := .app "pair" [m28, m110] (by decide)
private def m112 : Value sourceTheory.sig := .app "pair" [m36, m111] (by decide)
private def m113 : Value sourceTheory.sig := .app "h" [m112] (by decide)
private def m114 : Value sourceTheory.sig := .fresh 45
private def m115 : Value sourceTheory.sig := .app "pair" [m114, m57] (by decide)
private def m116 : Value sourceTheory.sig := .app "pair" [m113, m115] (by decide)
private def m117 : Value sourceTheory.sig := .app "pair" [m16, m116] (by decide)
private def m118 : Value sourceTheory.sig := .pub "er"
private def m119 : Value sourceTheory.sig := .app "select" [m80, m118] (by decide)
private def m120 : Value sourceTheory.sig := .app "h" [m119] (by decide)
private def m121 : Value sourceTheory.sig := .app "senc" [m117, m120] (by decide)
private def m122 : Value sourceTheory.sig := .pub "ar"
private def m123 : Value sourceTheory.sig := .app "select" [m80, m122] (by decide)
private def m124 : Value sourceTheory.sig := .app "h" [m123] (by decide)
private def m125 : Value sourceTheory.sig := .app "hmac" [m117, m124] (by decide)
private def m126 : Value sourceTheory.sig := .app "pair" [m121, m125] (by decide)
private def m127 : Value sourceTheory.sig := .app "pair" [m18, m126] (by decide)
private def m128 : Value sourceTheory.sig := .app "pair" [m33, m127] (by decide)
private def m129 : Value sourceTheory.sig := .app "pair" [m32, m128] (by decide)
private def m130 : Value sourceTheory.sig := .app "pair" [m17, m129] (by decide)
private def m131 : Value sourceTheory.sig := .app "pair" [m0, m130] (by decide)
private def m132 : Value sourceTheory.sig := .pub "d"
private def m133 : Value sourceTheory.sig := .app "select" [m80, m132] (by decide)
private def m134 : Value sourceTheory.sig := .app "h" [m133] (by decide)
private def m135 : Value sourceTheory.sig := .app "pair" [m134, m47] (by decide)
private def m136 : Value sourceTheory.sig := .app "prf" [m30, m135] (by decide)
private def m137 : Value sourceTheory.sig := .fresh 25
private def m138 : Value sourceTheory.sig := .fresh 24
private def m139 : Value sourceTheory.sig := .pub "$I"
private def m140 : Value sourceTheory.sig := .pub "$R"
private def m141 : Value sourceTheory.sig := .app "pair" [m136, m37] (by decide)
private def m142 : Value sourceTheory.sig := .app "select" [m141, m132] (by decide)
private def m143 : Value sourceTheory.sig := .app "h" [m142] (by decide)
private def m144 : Value sourceTheory.sig := .app "select" [m141, m67] (by decide)
private def m145 : Value sourceTheory.sig := .app "h" [m144] (by decide)
private def m146 : Value sourceTheory.sig := .app "select" [m141, m122] (by decide)
private def m147 : Value sourceTheory.sig := .app "h" [m146] (by decide)
private def m148 : Value sourceTheory.sig := .app "select" [m141, m63] (by decide)
private def m149 : Value sourceTheory.sig := .app "h" [m148] (by decide)
private def m150 : Value sourceTheory.sig := .app "select" [m141, m118] (by decide)
private def m151 : Value sourceTheory.sig := .app "h" [m150] (by decide)
private def m152 : Value sourceTheory.sig := .app "pair" [m149, m151] (by decide)
private def m153 : Value sourceTheory.sig := .app "pair" [m147, m152] (by decide)
private def m154 : Value sourceTheory.sig := .app "pair" [m145, m153] (by decide)
private def m155 : Value sourceTheory.sig := .app "pair" [m143, m154] (by decide)

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.powers (GroundAC.extend (RootReducer.pairing (by decide +kernel) (by decide +kernel))
    "mult" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered) (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    -- enrol_agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ID", 0)],
        publicNames := [("A", "$I")] },
    fresh sourceTheory 3,
    fresh sourceTheory 4,
    fresh sourceTheory 5,
    -- IKE_SA_INIT_I
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("SPI_init", 4), ("e_init", 5), ("n_init", 3)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    observe sourceTheory m14,
    send sourceTheory m14,
    fresh sourceTheory 12,
    fresh sourceTheory 13,
    -- generate_ppk
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
        fresh := [("id_ppk", 13), ("ppk", 12)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    fresh sourceTheory 17,
    -- enrol_agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ID", 17)],
        publicNames := [("A", "$R")] },
    fresh sourceTheory 20,
    -- generate_psk
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        fresh := [("psk", 20)],
        messages := [("ID_init", m15), ("ID_resp", m16)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    fresh sourceTheory 24,
    fresh sourceTheory 25,
    -- generate_ppk
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
        fresh := [("id_ppk", 25), ("ppk", 24)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    fresh sourceTheory 29,
    fresh sourceTheory 30,
    fresh sourceTheory 31,
    -- IKE_SA_INIT_R
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("SPI_resp", 30), ("e_resp", 31), ("n_resp", 29)],
        messages := [("KEi", m6), ("SPI_init", m0), ("n_init", m7)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    observe sourceTheory m28,
    send sourceTheory m28,
    fresh sourceTheory 38,
    -- IKE_AUTH_I
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("SPIi2", 38)],
        messages := [("ID_init", m15), ("ID_resp", m16), ("KEr", m20), ("SPI_init", m0), ("SPI_resp", m17), ("e_init", m5), ("id_ppk", m29), ("msg1", m14), ("n_init", m7), ("n_resp", m21), ("ppk", m30), ("psk", m31)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    observe sourceTheory m76,
    send sourceTheory m103,
    fresh sourceTheory 45,
    -- IKE_AUTH_R
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("SPIr2", 45)],
        messages := [("ID_init", m15), ("ID_resp", m16), ("S", m42), ("SKEYSEED", m79), ("SPI_init", m0), ("SPI_resp", m17), ("SPIi2", m55), ("id_ppk", m29), ("msg1", m14), ("msg2", m28), ("n_init", m7), ("n_resp", m21), ("ppk", m30), ("psk", m31)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    observe sourceTheory m131,
    send sourceTheory m131,
    -- IKE_AUTH_COMPLETE
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        messages := [("ID_init", m15), ("ID_resp", m16), ("SK_ai", m96), ("SK_ar", m124), ("SK_d", m136), ("SK_ei", m93), ("SK_er", m120), ("SK_pi", m84), ("SK_pr", m108), ("SPI_init", m0), ("SPI_resp", m17), ("SPIi2", m55), ("SPIr2", m114), ("generatedKey", m80), ("id_ppk", m137), ("msg1", m14), ("msg2", m28), ("n_init", m7), ("n_resp", m21), ("ppk", m138), ("psk", m31)],
        publicNames := [("I", "$I"), ("R", "$R")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_IKE_ChildSA_InitialI {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "IKE_ChildSA_InitialI" xs q) :
    (q = 33 ∧ xs = [cls m55.term, cls m114.term, cls m139.term, cls m140.term, cls m155.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(33, [m55.term, m114.term, m139.term, m140.term, m155.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_IKE_ChildSA_InitialR {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "IKE_ChildSA_InitialR" xs q) :
    (q = 30 ∧ xs = [cls m55.term, cls m114.term, cls m139.term, cls m140.term, cls m155.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(30, [m55.term, m114.term, m139.term, m140.term, m155.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_UniqueID {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UniqueID" xs q) :
    (q = 2 ∧ xs = [cls m139.term, cls m15.term]) ∨
    (q = 11 ∧ xs = [cls m29.term, cls m30.term]) ∨
    (q = 13 ∧ xs = [cls m140.term, cls m16.term]) ∨
    (q = 18 ∧ xs = [cls m137.term, cls m138.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(2, [m139.term, m15.term]), (11, [m29.term, m30.term]), (13, [m140.term, m16.term]), (18, [m137.term, m138.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))

private theorem possibilities_UniquePSK {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UniquePSK" xs q) :
    (q = 15 ∧ xs = [cls m139.term, cls m140.term, cls m31.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(15, [m139.term, m140.term, m31.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem law_UniqueID : Models sourceTheory.sig (actionsTrace witness) IKEv2PSK_main.UniqueID.deep := by
  intro θ _
  change (∀ (msg_ID : Message), InDomain sourceTheory.sig .msg msg_ID → (∀ (msg_o1 : Message), InDomain sourceTheory.sig .msg msg_o1 → (∀ (msg_o2 : Message), InDomain sourceTheory.sig .msg msg_o2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UniqueID" [cls msg_ID, cls msg_o1] time_i) ∧ (observed "UniqueID" [cls msg_ID, cls msg_o2] time_j)) → (EqE sourceTheory.sig.equations msg_o1 msg_o2)))))))
  intro msg_ID _ msg_o1 _ msg_o2 _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_UniqueID h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_UniqueID h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m16.term ≠ cls m15.term :=
    distinctFreeMessages m16.term m15.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls m16.term ≠ cls m30.term :=
    distinctFreeMessages m16.term m30.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart2 : cls m16.term ≠ cls m138.term :=
    distinctFreeMessages m16.term m138.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart3 : cls m15.term ≠ cls m30.term :=
    distinctFreeMessages m15.term m30.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart4 : cls m15.term ≠ cls m138.term :=
    distinctFreeMessages m15.term m138.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart5 : cls m137.term ≠ cls m29.term :=
    distinctFreeMessages m137.term m29.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart6 : cls m137.term ≠ cls m139.term :=
    distinctFreeMessages m137.term m139.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart7 : cls m137.term ≠ cls m140.term :=
    distinctFreeMessages m137.term m140.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart8 : cls m29.term ≠ cls m139.term :=
    distinctFreeMessages m29.term m139.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart9 : cls m29.term ≠ cls m140.term :=
    distinctFreeMessages m29.term m140.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart10 : cls m30.term ≠ cls m138.term :=
    distinctFreeMessages m30.term m138.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart11 : cls m139.term ≠ cls m140.term :=
    distinctFreeMessages m139.term m140.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_UniqueID2 : Models sourceTheory.sig (actionsTrace witness) IKEv2PSK_main.UniqueID2.deep := by
  intro θ _
  change (∀ (msg_ID1 : Message), InDomain sourceTheory.sig .msg msg_ID1 → (∀ (msg_ID2 : Message), InDomain sourceTheory.sig .msg msg_ID2 → (∀ (msg_o : Message), InDomain sourceTheory.sig .msg msg_o → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UniqueID" [cls msg_ID1, cls msg_o] time_i) ∧ (observed "UniqueID" [cls msg_ID2, cls msg_o] time_j)) → (EqE sourceTheory.sig.equations msg_ID1 msg_ID2)))))))
  intro msg_ID1 _ msg_ID2 _ msg_o _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_UniqueID h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_UniqueID h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m16.term ≠ cls m15.term :=
    distinctFreeMessages m16.term m15.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls m16.term ≠ cls m30.term :=
    distinctFreeMessages m16.term m30.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart2 : cls m16.term ≠ cls m138.term :=
    distinctFreeMessages m16.term m138.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart3 : cls m15.term ≠ cls m30.term :=
    distinctFreeMessages m15.term m30.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart4 : cls m15.term ≠ cls m138.term :=
    distinctFreeMessages m15.term m138.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart5 : cls m137.term ≠ cls m29.term :=
    distinctFreeMessages m137.term m29.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart6 : cls m137.term ≠ cls m139.term :=
    distinctFreeMessages m137.term m139.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart7 : cls m137.term ≠ cls m140.term :=
    distinctFreeMessages m137.term m140.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart8 : cls m29.term ≠ cls m139.term :=
    distinctFreeMessages m29.term m139.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart9 : cls m29.term ≠ cls m140.term :=
    distinctFreeMessages m29.term m140.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart10 : cls m30.term ≠ cls m138.term :=
    distinctFreeMessages m30.term m138.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart11 : cls m139.term ≠ cls m140.term :=
    distinctFreeMessages m139.term m140.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_UniquePSK : Models sourceTheory.sig (actionsTrace witness) IKEv2PSK_main.UniquePSK.deep := by
  intro θ _
  change (∀ (msg_I : Message), InDomain sourceTheory.sig .msg msg_I → (∀ (msg_R : Message), InDomain sourceTheory.sig .msg msg_R → (∀ (msg_psk1 : Message), InDomain sourceTheory.sig .msg msg_psk1 → (∀ (msg_psk2 : Message), InDomain sourceTheory.sig .msg msg_psk2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UniquePSK" [cls msg_I, cls msg_R, cls msg_psk1] time_i) ∧ (observed "UniquePSK" [cls msg_I, cls msg_R, cls msg_psk2] time_j)) → (EqE sourceTheory.sig.equations msg_psk1 msg_psk2))))))))
  intro msg_I _ msg_R _ msg_psk1 _ msg_psk2 _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_UniquePSK h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_UniquePSK h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [IKEv2PSK_main.UniqueID.deep, IKEv2PSK_main.UniqueID2.deep, IKEv2PSK_main.UniquePSK.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact law_UniqueID
  · exact law_UniqueID2
  · exact law_UniquePSK

theorem proof : IKEv2PSK_main.InitialChild_existence := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m55.term, m55.built, m114.term, m114.built, m139.term, m139.built, m140.term, m140.built, m155.term, m155.built, 33, 30,
    ⟨⟨30, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩, ⟨⟨33, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.head _))))⟩, (by decide : (30 : Rat) < 33)⟩⟩⟩

#tamarin_check_axioms proof

end IKEv2PSK_main.InitialChild_existence
