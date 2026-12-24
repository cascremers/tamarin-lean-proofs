import TamarinDyLean.ProtocolProofs.GroundSingle
import External.ikev2_rfc8784_psk.IKEv2_PSK_main.Trace
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace IKEv2PSK_main.CreateChild_aliveness_R_simple_Contrapositive_alt
open Tamarin.Semantics GroundExecution
open IKEv2PSK_main

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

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
private def m17 : Value sourceTheory.sig := .fresh 31
private def m18 : Value sourceTheory.sig := .fresh 30
private def m19 : Value sourceTheory.sig := .pub "flag_r"
private def m20 : Value sourceTheory.sig := .app "exp" [m4, m17] (by decide)
private def m21 : Value sourceTheory.sig := .fresh 29
private def m22 : Value sourceTheory.sig := .app "pair" [m21, m8] (by decide)
private def m23 : Value sourceTheory.sig := .app "pair" [m20, m22] (by decide)
private def m24 : Value sourceTheory.sig := .app "pair" [m19, m23] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m2, m24] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m1, m25] (by decide)
private def m27 : Value sourceTheory.sig := .app "pair" [m18, m26] (by decide)
private def m28 : Value sourceTheory.sig := .app "pair" [m0, m27] (by decide)
private def m29 : Value sourceTheory.sig := .pub "?child_ni"
private def m30 : Value sourceTheory.sig := .pub "?KEi"
private def m31 : Value sourceTheory.sig := .pub "?newspiI"
private def m32 : Value sourceTheory.sig := .app "pair" [m29, m30] (by decide)
private def m33 : Value sourceTheory.sig := .pub "CREATE_CHILD_REQUEST"
private def m34 : Value sourceTheory.sig := .app "pair" [m31, m32] (by decide)
private def m35 : Value sourceTheory.sig := .app "pair" [m7, m21] (by decide)
private def m36 : Value sourceTheory.sig := .app "mult" [m5, m17] (by decide)
private def m37 : Value sourceTheory.sig := .app "exp" [m4, m36] (by decide)
private def m38 : Value sourceTheory.sig := .app "pair" [m0, m18] (by decide)
private def m39 : Value sourceTheory.sig := .app "pair" [m21, m38] (by decide)
private def m40 : Value sourceTheory.sig := .app "prf" [m35, m37] (by decide)
private def m41 : Value sourceTheory.sig := .app "pair" [m7, m39] (by decide)
private def m42 : Value sourceTheory.sig := .app "pair" [m40, m41] (by decide)
private def m43 : Value sourceTheory.sig := .pub "ei"
private def m44 : Value sourceTheory.sig := .app "select" [m42, m43] (by decide)
private def m45 : Value sourceTheory.sig := .app "pair" [m33, m34] (by decide)
private def m46 : Value sourceTheory.sig := .app "h" [m44] (by decide)
private def m47 : Value sourceTheory.sig := .pub "ai"
private def m48 : Value sourceTheory.sig := .app "select" [m42, m47] (by decide)
private def m49 : Value sourceTheory.sig := .app "h" [m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "senc" [m45, m46] (by decide)
private def m51 : Value sourceTheory.sig := .app "hmac" [m45, m49] (by decide)
private def m52 : Value sourceTheory.sig := .app "pair" [m50, m51] (by decide)
private def m53 : Value sourceTheory.sig := .pub "msg3"
private def m54 : Value sourceTheory.sig := .app "pair" [m3, m52] (by decide)
private def m55 : Value sourceTheory.sig := .app "pair" [m53, m54] (by decide)
private def m56 : Value sourceTheory.sig := .app "pair" [m33, m55] (by decide)
private def m57 : Value sourceTheory.sig := .app "pair" [m18, m56] (by decide)
private def m58 : Value sourceTheory.sig := .app "pair" [m0, m57] (by decide)
private def m59 : Value sourceTheory.sig := .fresh 13
private def m60 : Value sourceTheory.sig := .fresh 12
private def m61 : Value sourceTheory.sig := .fresh 20
private def m62 : Value sourceTheory.sig := .pub "IKE_AUTH"
private def m63 : Value sourceTheory.sig := .pub "msg2"
private def m64 : Value sourceTheory.sig := .pub "KeyPadforIKEv2"
private def m65 : Value sourceTheory.sig := .app "pair" [m61, m64] (by decide)
private def m66 : Value sourceTheory.sig := .app "h" [m65] (by decide)
private def m67 : Value sourceTheory.sig := .pub "pi"
private def m68 : Value sourceTheory.sig := .app "select" [m42, m67] (by decide)
private def m69 : Value sourceTheory.sig := .app "h" [m68] (by decide)
private def m70 : Value sourceTheory.sig := .pub "0x01"
private def m71 : Value sourceTheory.sig := .app "pair" [m69, m70] (by decide)
private def m72 : Value sourceTheory.sig := .app "prf" [m60, m71] (by decide)
private def m73 : Value sourceTheory.sig := .app "hmac" [m15, m72] (by decide)
private def m74 : Value sourceTheory.sig := .app "pair" [m21, m73] (by decide)
private def m75 : Value sourceTheory.sig := .app "pair" [m14, m74] (by decide)
private def m76 : Value sourceTheory.sig := .app "pair" [m66, m75] (by decide)
private def m77 : Value sourceTheory.sig := .app "h" [m76] (by decide)
private def m78 : Value sourceTheory.sig := .fresh 42
private def m79 : Value sourceTheory.sig := .pub "notify_initial_contact"
private def m80 : Value sourceTheory.sig := .pub "ppk_identity"
private def m81 : Value sourceTheory.sig := .app "pair" [m80, m59] (by decide)
private def m82 : Value sourceTheory.sig := .app "pair" [m79, m81] (by decide)
private def m83 : Value sourceTheory.sig := .app "pair" [m78, m82] (by decide)
private def m84 : Value sourceTheory.sig := .app "pair" [m77, m83] (by decide)
private def m85 : Value sourceTheory.sig := .app "pair" [m15, m84] (by decide)
private def m86 : Value sourceTheory.sig := .app "senc" [m85, m46] (by decide)
private def m87 : Value sourceTheory.sig := .app "hmac" [m85, m49] (by decide)
private def m88 : Value sourceTheory.sig := .app "pair" [m86, m87] (by decide)
private def m89 : Value sourceTheory.sig := .app "pair" [m3, m88] (by decide)
private def m90 : Value sourceTheory.sig := .app "pair" [m63, m89] (by decide)
private def m91 : Value sourceTheory.sig := .app "pair" [m62, m90] (by decide)
private def m92 : Value sourceTheory.sig := .app "pair" [m18, m91] (by decide)
private def m93 : Value sourceTheory.sig := .app "pair" [m0, m92] (by decide)
private def m94 : Value sourceTheory.sig := .pub "pr"
private def m95 : Value sourceTheory.sig := .app "select" [m42, m94] (by decide)
private def m96 : Value sourceTheory.sig := .app "h" [m95] (by decide)
private def m97 : Value sourceTheory.sig := .app "pair" [m96, m70] (by decide)
private def m98 : Value sourceTheory.sig := .app "prf" [m60, m97] (by decide)
private def m99 : Value sourceTheory.sig := .app "hmac" [m16, m98] (by decide)
private def m100 : Value sourceTheory.sig := .app "pair" [m7, m99] (by decide)
private def m101 : Value sourceTheory.sig := .app "pair" [m28, m100] (by decide)
private def m102 : Value sourceTheory.sig := .app "pair" [m66, m101] (by decide)
private def m103 : Value sourceTheory.sig := .app "h" [m102] (by decide)
private def m104 : Value sourceTheory.sig := .fresh 49
private def m105 : Value sourceTheory.sig := .app "pair" [m104, m80] (by decide)
private def m106 : Value sourceTheory.sig := .app "pair" [m103, m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "pair" [m16, m106] (by decide)
private def m108 : Value sourceTheory.sig := .pub "er"
private def m109 : Value sourceTheory.sig := .app "select" [m42, m108] (by decide)
private def m110 : Value sourceTheory.sig := .app "h" [m109] (by decide)
private def m111 : Value sourceTheory.sig := .app "senc" [m107, m110] (by decide)
private def m112 : Value sourceTheory.sig := .pub "ar"
private def m113 : Value sourceTheory.sig := .app "select" [m42, m112] (by decide)
private def m114 : Value sourceTheory.sig := .app "h" [m113] (by decide)
private def m115 : Value sourceTheory.sig := .app "hmac" [m107, m114] (by decide)
private def m116 : Value sourceTheory.sig := .app "pair" [m111, m115] (by decide)
private def m117 : Value sourceTheory.sig := .app "pair" [m19, m116] (by decide)
private def m118 : Value sourceTheory.sig := .app "pair" [m63, m117] (by decide)
private def m119 : Value sourceTheory.sig := .app "pair" [m62, m118] (by decide)
private def m120 : Value sourceTheory.sig := .app "pair" [m18, m119] (by decide)
private def m121 : Value sourceTheory.sig := .app "pair" [m0, m120] (by decide)
private def m122 : Value sourceTheory.sig := .pub "d"
private def m123 : Value sourceTheory.sig := .app "select" [m42, m122] (by decide)
private def m124 : Value sourceTheory.sig := .app "h" [m123] (by decide)
private def m125 : Value sourceTheory.sig := .app "pair" [m124, m70] (by decide)
private def m126 : Value sourceTheory.sig := .app "prf" [m60, m125] (by decide)
private def m127 : Value sourceTheory.sig := .fresh 25
private def m128 : Value sourceTheory.sig := .fresh 24
private def m129 : Value sourceTheory.sig := .pub "$R"
private def m130 : Value sourceTheory.sig := .pub "$I"
private def m131 : Value sourceTheory.sig := .fresh 63
private def m132 : Value sourceTheory.sig := .fresh 65
private def m133 : Value sourceTheory.sig := .app "exp" [m30, m132] (by decide)
private def m134 : Value sourceTheory.sig := .fresh 64
private def m135 : Value sourceTheory.sig := .app "pair" [m29, m134] (by decide)
private def m136 : Value sourceTheory.sig := .app "pair" [m133, m135] (by decide)
private def m137 : Value sourceTheory.sig := .app "pair" [m126, m136] (by decide)
private def m138 : Value sourceTheory.sig := .app "pair" [m72, m98] (by decide)
private def m139 : Value sourceTheory.sig := .app "pair" [m110, m138] (by decide)
private def m140 : Value sourceTheory.sig := .app "pair" [m46, m139] (by decide)
private def m141 : Value sourceTheory.sig := .app "pair" [m114, m140] (by decide)
private def m142 : Value sourceTheory.sig := .app "pair" [m49, m141] (by decide)
private def m143 : Value sourceTheory.sig := .app "pair" [m126, m142] (by decide)

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.powers (GroundAC.extend (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel))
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
    construct sourceTheory "fst" [m14] (by decide +kernel),
    publicName sourceTheory "IKE_SA_INIT",
    publicName sourceTheory "msg1",
    publicName sourceTheory "flag_i",
    construct sourceTheory "snd" [m14] (by decide +kernel),
    construct sourceTheory "snd" [m13] (by decide +kernel),
    construct sourceTheory "snd" [m12] (by decide +kernel),
    construct sourceTheory "snd" [m11] (by decide +kernel),
    construct sourceTheory "fst" [m10] (by decide +kernel),
    construct sourceTheory "snd" [m10] (by decide +kernel),
    construct sourceTheory "fst" [m9] (by decide +kernel),
    publicName sourceTheory "USE_PPK",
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
    -- reveal_dh
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("k", m17)],
        publicNames := [("I", "$R")] },
    observe sourceTheory m28,
    construct sourceTheory "snd" [m28] (by decide +kernel),
    construct sourceTheory "fst" [m27] (by decide +kernel),
    publicName sourceTheory "CREATE_CHILD_REQUEST",
    publicName sourceTheory "msg3",
    publicName sourceTheory "?newspiI",
    publicName sourceTheory "?child_ni",
    publicName sourceTheory "?KEi",
    construct sourceTheory "pair" [m29, m30] (by decide +kernel),
    construct sourceTheory "pair" [m31, m32] (by decide +kernel),
    construct sourceTheory "pair" [m33, m34] (by decide +kernel),
    construct sourceTheory "snd" [m27] (by decide +kernel),
    construct sourceTheory "snd" [m26] (by decide +kernel),
    construct sourceTheory "snd" [m25] (by decide +kernel),
    construct sourceTheory "snd" [m24] (by decide +kernel),
    construct sourceTheory "snd" [m23] (by decide +kernel),
    construct sourceTheory "fst" [m22] (by decide +kernel),
    construct sourceTheory "pair" [m7, m21] (by decide +kernel),
    observe sourceTheory m17,
    construct sourceTheory "exp" [m6, m17] (by decide +kernel),
    construct sourceTheory "prf" [m35, m37] (by decide +kernel),
    construct sourceTheory "pair" [m0, m18] (by decide +kernel),
    construct sourceTheory "pair" [m21, m38] (by decide +kernel),
    construct sourceTheory "pair" [m7, m39] (by decide +kernel),
    construct sourceTheory "pair" [m40, m41] (by decide +kernel),
    publicName sourceTheory "ei",
    construct sourceTheory "select" [m42, m43] (by decide +kernel),
    construct sourceTheory "h" [m44] (by decide +kernel),
    construct sourceTheory "senc" [m45, m46] (by decide +kernel),
    publicName sourceTheory "ai",
    construct sourceTheory "select" [m42, m47] (by decide +kernel),
    construct sourceTheory "h" [m48] (by decide +kernel),
    construct sourceTheory "hmac" [m45, m49] (by decide +kernel),
    construct sourceTheory "pair" [m50, m51] (by decide +kernel),
    construct sourceTheory "pair" [m3, m52] (by decide +kernel),
    construct sourceTheory "pair" [m53, m54] (by decide +kernel),
    construct sourceTheory "pair" [m33, m55] (by decide +kernel),
    construct sourceTheory "pair" [m18, m56] (by decide +kernel),
    construct sourceTheory "pair" [m0, m57] (by decide +kernel),
    send sourceTheory m58,
    send sourceTheory m28,
    fresh sourceTheory 42,
    -- IKE_AUTH_I
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("SPIi2", 42)],
        messages := [("ID_init", m15), ("ID_resp", m16), ("KEr", m20), ("SPI_init", m0), ("SPI_resp", m18), ("e_init", m5), ("id_ppk", m59), ("msg1", m14), ("n_init", m7), ("n_resp", m21), ("ppk", m60), ("psk", m61)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    publicName sourceTheory "IKE_AUTH",
    publicName sourceTheory "msg2",
    observe sourceTheory m93,
    construct sourceTheory "snd" [m93] (by decide +kernel),
    construct sourceTheory "snd" [m92] (by decide +kernel),
    construct sourceTheory "snd" [m91] (by decide +kernel),
    construct sourceTheory "snd" [m90] (by decide +kernel),
    construct sourceTheory "snd" [m89] (by decide +kernel),
    construct sourceTheory "fst" [m88] (by decide +kernel),
    construct sourceTheory "snd" [m88] (by decide +kernel),
    send sourceTheory m93,
    fresh sourceTheory 49,
    -- IKE_AUTH_R
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("SPIr2", 49)],
        messages := [("ID_init", m15), ("ID_resp", m16), ("S", m41), ("SKEYSEED", m40), ("SPI_init", m0), ("SPI_resp", m18), ("SPIi2", m78), ("id_ppk", m59), ("msg1", m14), ("msg2", m28), ("n_init", m7), ("n_resp", m21), ("ppk", m60), ("psk", m61)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    publicName sourceTheory "flag_r",
    observe sourceTheory m121,
    construct sourceTheory "snd" [m121] (by decide +kernel),
    construct sourceTheory "snd" [m120] (by decide +kernel),
    construct sourceTheory "snd" [m119] (by decide +kernel),
    construct sourceTheory "snd" [m118] (by decide +kernel),
    construct sourceTheory "snd" [m117] (by decide +kernel),
    construct sourceTheory "fst" [m116] (by decide +kernel),
    construct sourceTheory "snd" [m116] (by decide +kernel),
    send sourceTheory m121,
    -- IKE_AUTH_COMPLETE
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        messages := [("ID_init", m15), ("ID_resp", m16), ("SK_ai", m49), ("SK_ar", m114), ("SK_d", m126), ("SK_ei", m46), ("SK_er", m110), ("SK_pi", m72), ("SK_pr", m98), ("SPI_init", m0), ("SPI_resp", m18), ("SPIi2", m78), ("SPIr2", m104), ("generatedKey", m42), ("id_ppk", m127), ("msg1", m14), ("msg2", m28), ("n_init", m7), ("n_resp", m21), ("ppk", m128), ("psk", m61)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    fresh sourceTheory 63,
    fresh sourceTheory 64,
    fresh sourceTheory 65,
    -- IKE_CREATE_CHILD_SA_RESP
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("child_e_resp", 65), ("child_nr", 64), ("child_spi_resp", 63)],
        messages := [("KEi", m30), ("SK_ai", m49), ("SK_ar", m114), ("SK_d", m126), ("SK_ei", m46), ("SK_er", m110), ("SK_pi", m72), ("SK_pr", m98), ("SPI_init", m0), ("SPI_resp", m18), ("child_ni", m29), ("child_spi_init", m31), ("generatedKey", m42)],
        publicNames := [("I", "$I"), ("R", "$R")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_CreateChildAliveness {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CreateChildAliveness" xs q) :
    (q = 106 ∧ xs = [cls m129.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(106, [m129.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_CreateChildSAR {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CreateChildSAR" xs q) :
    (q = 106 ∧ xs = [cls m130.term, cls m129.term, cls m42.term, cls m31.term, cls m131.term, cls m137.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(106, [m130.term, m129.term, m42.term, m31.term, m131.term, m137.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_IKE_SA_CompletedFullI {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "IKE_SA_CompletedFullI" xs q) :
    (q = 102 ∧ xs = [cls m0.term, cls m18.term, cls m7.term, cls m21.term, cls m130.term, cls m129.term, cls m42.term, cls m143.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(102, [m0.term, m18.term, m7.term, m21.term, m130.term, m129.term, m42.term, m143.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_UniqueID {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UniqueID" xs q) :
    (q = 2 ∧ xs = [cls m130.term, cls m15.term]) ∨
    (q = 23 ∧ xs = [cls m59.term, cls m60.term]) ∨
    (q = 25 ∧ xs = [cls m129.term, cls m16.term]) ∨
    (q = 30 ∧ xs = [cls m127.term, cls m128.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(2, [m130.term, m15.term]), (23, [m59.term, m60.term]), (25, [m129.term, m16.term]), (30, [m127.term, m128.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))

private theorem possibilities_UniquePSK {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UniquePSK" xs q) :
    (q = 27 ∧ xs = [cls m130.term, cls m129.term, cls m61.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(27, [m130.term, m129.term, m61.term])] at hr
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
  have apart1 : cls m16.term ≠ cls m60.term :=
    distinctFreeMessages m16.term m60.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart2 : cls m16.term ≠ cls m128.term :=
    distinctFreeMessages m16.term m128.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart3 : cls m15.term ≠ cls m60.term :=
    distinctFreeMessages m15.term m60.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart4 : cls m15.term ≠ cls m128.term :=
    distinctFreeMessages m15.term m128.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart5 : cls m127.term ≠ cls m59.term :=
    distinctFreeMessages m127.term m59.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart6 : cls m127.term ≠ cls m130.term :=
    distinctFreeMessages m127.term m130.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart7 : cls m127.term ≠ cls m129.term :=
    distinctFreeMessages m127.term m129.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart8 : cls m59.term ≠ cls m130.term :=
    distinctFreeMessages m59.term m130.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart9 : cls m59.term ≠ cls m129.term :=
    distinctFreeMessages m59.term m129.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart10 : cls m60.term ≠ cls m128.term :=
    distinctFreeMessages m60.term m128.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart11 : cls m130.term ≠ cls m129.term :=
    distinctFreeMessages m130.term m129.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
  have apart1 : cls m16.term ≠ cls m60.term :=
    distinctFreeMessages m16.term m60.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart2 : cls m16.term ≠ cls m128.term :=
    distinctFreeMessages m16.term m128.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart3 : cls m15.term ≠ cls m60.term :=
    distinctFreeMessages m15.term m60.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart4 : cls m15.term ≠ cls m128.term :=
    distinctFreeMessages m15.term m128.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart5 : cls m127.term ≠ cls m59.term :=
    distinctFreeMessages m127.term m59.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart6 : cls m127.term ≠ cls m130.term :=
    distinctFreeMessages m127.term m130.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart7 : cls m127.term ≠ cls m129.term :=
    distinctFreeMessages m127.term m129.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart8 : cls m59.term ≠ cls m130.term :=
    distinctFreeMessages m59.term m130.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart9 : cls m59.term ≠ cls m129.term :=
    distinctFreeMessages m59.term m129.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart10 : cls m60.term ≠ cls m128.term :=
    distinctFreeMessages m60.term m128.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart11 : cls m130.term ≠ cls m129.term :=
    distinctFreeMessages m130.term m129.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

private theorem rowsA_CreateChildAliveness {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "CreateChildAliveness" [a0] q) :
    (q = 106 ∧ a0 = cls m129.term) := by
  rcases possibilities_CreateChildAliveness h with ⟨hq, hx⟩
  · injection hx with e0 hx; exact ⟨hq, e0⟩

theorem proof : IKEv2PSK_main.CreateChild_aliveness_R_simple_Contrapositive_alt := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  change (∃ (msg_spiI : Message), InDomain sourceTheory.sig .msg msg_spiI ∧ (∃ (msg_spiR : Message), InDomain sourceTheory.sig .msg msg_spiR ∧ (∃ (msg_nI : Message), InDomain sourceTheory.sig .msg msg_nI ∧ (∃ (msg_nR : Message), InDomain sourceTheory.sig .msg msg_nR ∧ (∃ (msg_I : Message), InDomain sourceTheory.sig .msg msg_I ∧ (∃ (msg_R : Message), InDomain sourceTheory.sig .msg msg_R ∧ (∃ (msg_keymat : Message), InDomain sourceTheory.sig .msg msg_keymat ∧ (∃ (msg_keys : Message), InDomain sourceTheory.sig .msg msg_keys ∧ (∃ (msg_newspiI : Message), InDomain sourceTheory.sig .msg msg_newspiI ∧ (∃ (msg_newspiR : Message), InDomain sourceTheory.sig .msg msg_newspiR ∧ (∃ (msg_childKey : Message), InDomain sourceTheory.sig .msg msg_childKey ∧ (∃ (time_j : Rat), (∃ (time_k : Rat), ((observed "IKE_SA_CompletedFullI" [cls msg_spiI, cls msg_spiR, cls msg_nI, cls msg_nR, cls msg_I, cls msg_R, cls msg_keymat, cls msg_keys] time_j) ∧ ((observed "CreateChildSAR" [cls msg_I, cls msg_R, cls msg_keymat, cls msg_newspiI, cls msg_newspiR, cls msg_childKey] time_k) ∧ ((time_j < time_k) ∧ (¬ (∃ (time_i : Rat), ((observed "CreateChildAliveness" [cls msg_I] time_i) ∧ (time_i < time_k))))))))))))))))))))
  refine ⟨m0.term, m0.built, m18.term, m18.built, m7.term, m7.built, m21.term, m21.built, m130.term, m130.built, m129.term, m129.built, m42.term, m42.built, m143.term, m143.built, m31.term, m31.built, m131.term, m131.built, m137.term, m137.built, 102, 106, ?_⟩
  refine ⟨?_, ?_⟩
  · exact (hasAction_sound (i := 101) (rep := rep) («as» := witness) (name := "IKE_SA_CompletedFullI") (args := [m0.term, m18.term, m7.term, m21.term, m130.term, m129.term, m42.term, m143.term]) (by decide +kernel))
  · refine ⟨?_, ?_⟩
    · exact (hasAction_sound (i := 105) (rep := rep) («as» := witness) (name := "CreateChildSAR") (args := [m130.term, m129.term, m42.term, m31.term, m131.term, m137.term]) (by decide +kernel))
    · refine ⟨?_, ?_⟩
      · decide
      · rintro ⟨t_1, ⟨h_2, h_3⟩⟩
        rcases rowsA_CreateChildAliveness h_2 with ⟨rfl, e_4⟩
        exact absurd e_4 (distinctFreeMessages m130.term m129.term (by decide +kernel) (by decide +kernel) (by decide +kernel))

#tamarin_check_axioms proof

end IKEv2PSK_main.CreateChild_aliveness_R_simple_Contrapositive_alt
