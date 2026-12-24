import TamarinDyLean.ProtocolProofs.GroundSingle
import External.ikev2_rfc8784_psk.IKEv2_PSK_main.Trace
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace IKEv2PSK_main.Rekey_aliveness_R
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
private def m15 : Value sourceTheory.sig := .fresh 14
private def m16 : Value sourceTheory.sig := .fresh 13
private def m17 : Value sourceTheory.sig := .pub "flag_r"
private def m18 : Value sourceTheory.sig := .app "exp" [m4, m15] (by decide)
private def m19 : Value sourceTheory.sig := .fresh 12
private def m20 : Value sourceTheory.sig := .app "pair" [m19, m8] (by decide)
private def m21 : Value sourceTheory.sig := .app "pair" [m18, m20] (by decide)
private def m22 : Value sourceTheory.sig := .app "pair" [m17, m21] (by decide)
private def m23 : Value sourceTheory.sig := .app "pair" [m2, m22] (by decide)
private def m24 : Value sourceTheory.sig := .app "pair" [m1, m23] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m16, m24] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m0, m25] (by decide)
private def m27 : Value sourceTheory.sig := .pub "?nI"
private def m28 : Value sourceTheory.sig := .pub "?KEi_rekey"
private def m29 : Value sourceTheory.sig := .pub "?spiI"
private def m30 : Value sourceTheory.sig := .app "pair" [m27, m28] (by decide)
private def m31 : Value sourceTheory.sig := .pub "REKEY_REQUEST"
private def m32 : Value sourceTheory.sig := .app "pair" [m29, m30] (by decide)
private def m33 : Value sourceTheory.sig := .app "pair" [m7, m19] (by decide)
private def m34 : Value sourceTheory.sig := .app "mult" [m5, m15] (by decide)
private def m35 : Value sourceTheory.sig := .app "exp" [m4, m34] (by decide)
private def m36 : Value sourceTheory.sig := .app "pair" [m0, m16] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m19, m36] (by decide)
private def m38 : Value sourceTheory.sig := .app "prf" [m33, m35] (by decide)
private def m39 : Value sourceTheory.sig := .app "pair" [m7, m37] (by decide)
private def m40 : Value sourceTheory.sig := .app "pair" [m38, m39] (by decide)
private def m41 : Value sourceTheory.sig := .pub "ei"
private def m42 : Value sourceTheory.sig := .app "select" [m40, m41] (by decide)
private def m43 : Value sourceTheory.sig := .app "pair" [m31, m32] (by decide)
private def m44 : Value sourceTheory.sig := .app "h" [m42] (by decide)
private def m45 : Value sourceTheory.sig := .pub "ai"
private def m46 : Value sourceTheory.sig := .app "select" [m40, m45] (by decide)
private def m47 : Value sourceTheory.sig := .app "h" [m46] (by decide)
private def m48 : Value sourceTheory.sig := .app "senc" [m43, m44] (by decide)
private def m49 : Value sourceTheory.sig := .app "hmac" [m43, m47] (by decide)
private def m50 : Value sourceTheory.sig := .app "pair" [m48, m49] (by decide)
private def m51 : Value sourceTheory.sig := .pub "msg4"
private def m52 : Value sourceTheory.sig := .app "pair" [m3, m50] (by decide)
private def m53 : Value sourceTheory.sig := .pub "REKEY_SA"
private def m54 : Value sourceTheory.sig := .app "pair" [m51, m52] (by decide)
private def m55 : Value sourceTheory.sig := .app "pair" [m53, m54] (by decide)
private def m56 : Value sourceTheory.sig := .app "pair" [m16, m55] (by decide)
private def m57 : Value sourceTheory.sig := .app "pair" [m0, m56] (by decide)
private def m58 : Value sourceTheory.sig := .fresh 30
private def m59 : Value sourceTheory.sig := .fresh 0
private def m60 : Value sourceTheory.sig := .fresh 26
private def m61 : Value sourceTheory.sig := .fresh 25
private def m62 : Value sourceTheory.sig := .fresh 33
private def m63 : Value sourceTheory.sig := .pub "IKE_AUTH"
private def m64 : Value sourceTheory.sig := .pub "msg2"
private def m65 : Value sourceTheory.sig := .pub "KeyPadforIKEv2"
private def m66 : Value sourceTheory.sig := .app "pair" [m62, m65] (by decide)
private def m67 : Value sourceTheory.sig := .app "h" [m66] (by decide)
private def m68 : Value sourceTheory.sig := .pub "pi"
private def m69 : Value sourceTheory.sig := .app "select" [m40, m68] (by decide)
private def m70 : Value sourceTheory.sig := .app "h" [m69] (by decide)
private def m71 : Value sourceTheory.sig := .pub "0x01"
private def m72 : Value sourceTheory.sig := .app "pair" [m70, m71] (by decide)
private def m73 : Value sourceTheory.sig := .app "prf" [m61, m72] (by decide)
private def m74 : Value sourceTheory.sig := .app "hmac" [m58, m73] (by decide)
private def m75 : Value sourceTheory.sig := .app "pair" [m19, m74] (by decide)
private def m76 : Value sourceTheory.sig := .app "pair" [m14, m75] (by decide)
private def m77 : Value sourceTheory.sig := .app "pair" [m67, m76] (by decide)
private def m78 : Value sourceTheory.sig := .app "h" [m77] (by decide)
private def m79 : Value sourceTheory.sig := .fresh 37
private def m80 : Value sourceTheory.sig := .pub "notify_initial_contact"
private def m81 : Value sourceTheory.sig := .pub "ppk_identity"
private def m82 : Value sourceTheory.sig := .app "pair" [m81, m60] (by decide)
private def m83 : Value sourceTheory.sig := .app "pair" [m80, m82] (by decide)
private def m84 : Value sourceTheory.sig := .app "pair" [m79, m83] (by decide)
private def m85 : Value sourceTheory.sig := .app "pair" [m78, m84] (by decide)
private def m86 : Value sourceTheory.sig := .app "pair" [m58, m85] (by decide)
private def m87 : Value sourceTheory.sig := .app "senc" [m86, m44] (by decide)
private def m88 : Value sourceTheory.sig := .app "hmac" [m86, m47] (by decide)
private def m89 : Value sourceTheory.sig := .app "pair" [m87, m88] (by decide)
private def m90 : Value sourceTheory.sig := .app "pair" [m3, m89] (by decide)
private def m91 : Value sourceTheory.sig := .app "pair" [m64, m90] (by decide)
private def m92 : Value sourceTheory.sig := .app "pair" [m63, m91] (by decide)
private def m93 : Value sourceTheory.sig := .app "pair" [m16, m92] (by decide)
private def m94 : Value sourceTheory.sig := .app "pair" [m0, m93] (by decide)
private def m95 : Value sourceTheory.sig := .pub "ar"
private def m96 : Value sourceTheory.sig := .app "select" [m40, m95] (by decide)
private def m97 : Value sourceTheory.sig := .app "h" [m96] (by decide)
private def m98 : Value sourceTheory.sig := .pub "d"
private def m99 : Value sourceTheory.sig := .app "select" [m40, m98] (by decide)
private def m100 : Value sourceTheory.sig := .app "h" [m99] (by decide)
private def m101 : Value sourceTheory.sig := .app "pair" [m100, m71] (by decide)
private def m102 : Value sourceTheory.sig := .app "prf" [m61, m101] (by decide)
private def m103 : Value sourceTheory.sig := .pub "er"
private def m104 : Value sourceTheory.sig := .app "select" [m40, m103] (by decide)
private def m105 : Value sourceTheory.sig := .app "h" [m104] (by decide)
private def m106 : Value sourceTheory.sig := .pub "pr"
private def m107 : Value sourceTheory.sig := .app "select" [m40, m106] (by decide)
private def m108 : Value sourceTheory.sig := .app "h" [m107] (by decide)
private def m109 : Value sourceTheory.sig := .app "pair" [m108, m71] (by decide)
private def m110 : Value sourceTheory.sig := .app "prf" [m61, m109] (by decide)
private def m111 : Value sourceTheory.sig := .pub "$R"
private def m112 : Value sourceTheory.sig := .pub "$I"
private def m113 : Value sourceTheory.sig := .app "pair" [m73, m110] (by decide)
private def m114 : Value sourceTheory.sig := .app "pair" [m105, m113] (by decide)
private def m115 : Value sourceTheory.sig := .app "pair" [m44, m114] (by decide)
private def m116 : Value sourceTheory.sig := .app "pair" [m97, m115] (by decide)
private def m117 : Value sourceTheory.sig := .app "pair" [m47, m116] (by decide)
private def m118 : Value sourceTheory.sig := .app "pair" [m102, m117] (by decide)
private def m119 : Value sourceTheory.sig := .fresh 52
private def m120 : Value sourceTheory.sig := .app "exp" [m28, m119] (by decide)
private def m121 : Value sourceTheory.sig := .fresh 51
private def m122 : Value sourceTheory.sig := .app "pair" [m27, m121] (by decide)
private def m123 : Value sourceTheory.sig := .app "pair" [m120, m122] (by decide)
private def m124 : Value sourceTheory.sig := .app "pair" [m102, m123] (by decide)
private def m125 : Value sourceTheory.sig := .app "h" [m124] (by decide)
private def m126 : Value sourceTheory.sig := .fresh 53
private def m127 : Value sourceTheory.sig := .app "pair" [m29, m126] (by decide)
private def m128 : Value sourceTheory.sig := .app "pair" [m121, m127] (by decide)
private def m129 : Value sourceTheory.sig := .app "pair" [m27, m128] (by decide)
private def m130 : Value sourceTheory.sig := .app "pair" [m125, m129] (by decide)
private def m131 : Value sourceTheory.sig := .app "select" [m130, m98] (by decide)
private def m132 : Value sourceTheory.sig := .app "h" [m131] (by decide)
private def m133 : Value sourceTheory.sig := .app "select" [m130, m45] (by decide)
private def m134 : Value sourceTheory.sig := .app "h" [m133] (by decide)
private def m135 : Value sourceTheory.sig := .app "select" [m130, m95] (by decide)
private def m136 : Value sourceTheory.sig := .app "h" [m135] (by decide)
private def m137 : Value sourceTheory.sig := .app "select" [m130, m41] (by decide)
private def m138 : Value sourceTheory.sig := .app "h" [m137] (by decide)
private def m139 : Value sourceTheory.sig := .app "select" [m130, m103] (by decide)
private def m140 : Value sourceTheory.sig := .app "h" [m139] (by decide)
private def m141 : Value sourceTheory.sig := .app "pair" [m138, m140] (by decide)
private def m142 : Value sourceTheory.sig := .app "pair" [m136, m141] (by decide)
private def m143 : Value sourceTheory.sig := .app "pair" [m134, m142] (by decide)
private def m144 : Value sourceTheory.sig := .app "pair" [m132, m143] (by decide)

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.powers (GroundAC.extend (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel))
    "mult" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered) (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    -- enrol_agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ID", 0)],
        publicNames := [("A", "$R")] },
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
    fresh sourceTheory 14,
    -- IKE_SA_INIT_R
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("SPI_resp", 13), ("e_resp", 14), ("n_resp", 12)],
        messages := [("KEi", m6), ("SPI_init", m0), ("n_init", m7)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    -- reveal_dh
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("k", m15)],
        publicNames := [("I", "$R")] },
    observe sourceTheory m26,
    construct sourceTheory "snd" [m26] (by decide +kernel),
    construct sourceTheory "fst" [m25] (by decide +kernel),
    publicName sourceTheory "REKEY_SA",
    publicName sourceTheory "msg4",
    publicName sourceTheory "REKEY_REQUEST",
    publicName sourceTheory "?spiI",
    publicName sourceTheory "?nI",
    publicName sourceTheory "?KEi_rekey",
    construct sourceTheory "pair" [m27, m28] (by decide +kernel),
    construct sourceTheory "pair" [m29, m30] (by decide +kernel),
    construct sourceTheory "pair" [m31, m32] (by decide +kernel),
    construct sourceTheory "snd" [m25] (by decide +kernel),
    construct sourceTheory "snd" [m24] (by decide +kernel),
    construct sourceTheory "snd" [m23] (by decide +kernel),
    construct sourceTheory "snd" [m22] (by decide +kernel),
    construct sourceTheory "snd" [m21] (by decide +kernel),
    construct sourceTheory "fst" [m20] (by decide +kernel),
    construct sourceTheory "pair" [m7, m19] (by decide +kernel),
    observe sourceTheory m15,
    construct sourceTheory "exp" [m6, m15] (by decide +kernel),
    construct sourceTheory "prf" [m33, m35] (by decide +kernel),
    construct sourceTheory "pair" [m0, m16] (by decide +kernel),
    construct sourceTheory "pair" [m19, m36] (by decide +kernel),
    construct sourceTheory "pair" [m7, m37] (by decide +kernel),
    construct sourceTheory "pair" [m38, m39] (by decide +kernel),
    publicName sourceTheory "ei",
    construct sourceTheory "select" [m40, m41] (by decide +kernel),
    construct sourceTheory "h" [m42] (by decide +kernel),
    construct sourceTheory "senc" [m43, m44] (by decide +kernel),
    publicName sourceTheory "ai",
    construct sourceTheory "select" [m40, m45] (by decide +kernel),
    construct sourceTheory "h" [m46] (by decide +kernel),
    construct sourceTheory "hmac" [m43, m47] (by decide +kernel),
    construct sourceTheory "pair" [m48, m49] (by decide +kernel),
    construct sourceTheory "pair" [m3, m50] (by decide +kernel),
    construct sourceTheory "pair" [m51, m52] (by decide +kernel),
    construct sourceTheory "pair" [m53, m54] (by decide +kernel),
    construct sourceTheory "pair" [m16, m55] (by decide +kernel),
    construct sourceTheory "pair" [m0, m56] (by decide +kernel),
    send sourceTheory m57,
    send sourceTheory m26,
    fresh sourceTheory 25,
    fresh sourceTheory 26,
    -- generate_ppk
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
        fresh := [("id_ppk", 26), ("ppk", 25)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    fresh sourceTheory 30,
    -- enrol_agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ID", 30)],
        publicNames := [("A", "$I")] },
    fresh sourceTheory 33,
    -- generate_psk
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        fresh := [("psk", 33)],
        messages := [("ID_init", m58), ("ID_resp", m59)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    fresh sourceTheory 37,
    -- IKE_AUTH_I
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("SPIi2", 37)],
        messages := [("ID_init", m58), ("ID_resp", m59), ("KEr", m18), ("SPI_init", m0), ("SPI_resp", m16), ("e_init", m5), ("id_ppk", m60), ("msg1", m14), ("n_init", m7), ("n_resp", m19), ("ppk", m61), ("psk", m62)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    publicName sourceTheory "IKE_AUTH",
    publicName sourceTheory "msg2",
    observe sourceTheory m94,
    construct sourceTheory "snd" [m94] (by decide +kernel),
    construct sourceTheory "snd" [m93] (by decide +kernel),
    construct sourceTheory "snd" [m92] (by decide +kernel),
    construct sourceTheory "snd" [m91] (by decide +kernel),
    construct sourceTheory "snd" [m90] (by decide +kernel),
    construct sourceTheory "fst" [m89] (by decide +kernel),
    construct sourceTheory "snd" [m89] (by decide +kernel),
    send sourceTheory m94,
    fresh sourceTheory 44,
    -- IKE_AUTH_R
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("SPIr2", 44)],
        messages := [("ID_init", m58), ("ID_resp", m59), ("S", m39), ("SKEYSEED", m38), ("SPI_init", m0), ("SPI_resp", m16), ("SPIi2", m79), ("id_ppk", m60), ("msg1", m14), ("msg2", m26), ("n_init", m7), ("n_resp", m19), ("ppk", m61), ("psk", m62)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    fresh sourceTheory 51,
    fresh sourceTheory 52,
    fresh sourceTheory 53,
    -- IKE_REKEY_SA_RESP
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("e_resp", 52), ("n_resp", 51), ("newSPI_resp", 53)],
        messages := [("KEi_rekey", m28), ("SK_ai", m47), ("SK_ar", m97), ("SK_d", m102), ("SK_ei", m44), ("SK_er", m105), ("SK_pi", m73), ("SK_pr", m110), ("SPI_init", m0), ("SPI_resp", m16), ("generatedKey", m40), ("n_init", m27), ("newSPI_init", m29)],
        publicNames := [("I", "$I"), ("R", "$R")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_REKEY_Aliveness {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "REKEY_Aliveness" xs q) :
    (q = 93 ∧ xs = [cls m111.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(93, [m111.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_REKEY_SA_CompleteR {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "REKEY_SA_CompleteR" xs q) :
    (q = 93 ∧ xs = [cls m112.term, cls m111.term, cls m118.term, cls m144.term, cls m29.term, cls m126.term, cls m27.term, cls m121.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(93, [m112.term, m111.term, m118.term, m144.term, m29.term, m126.term, m27.term, m121.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_UniqueID {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UniqueID" xs q) :
    (q = 2 ∧ xs = [cls m111.term, cls m59.term]) ∨
    (q = 70 ∧ xs = [cls m60.term, cls m61.term]) ∨
    (q = 72 ∧ xs = [cls m112.term, cls m58.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(2, [m111.term, m59.term]), (70, [m60.term, m61.term]), (72, [m112.term, m58.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

private theorem possibilities_UniquePSK {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UniquePSK" xs q) :
    (q = 74 ∧ xs = [cls m112.term, cls m111.term, cls m62.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(74, [m112.term, m111.term, m62.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem rowsA_REKEY_Aliveness {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "REKEY_Aliveness" [a0] q) :
    (q = 93 ∧ a0 = cls m111.term) := by
  rcases possibilities_REKEY_Aliveness h with ⟨hq, hx⟩
  · injection hx with e0 hx; exact ⟨hq, e0⟩

private theorem rowsA_UniqueID {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "UniqueID" [a0, a1] q) :
    (q = 2 ∧ a0 = cls m111.term ∧ a1 = cls m59.term) ∨
    (q = 70 ∧ a0 = cls m60.term ∧ a1 = cls m61.term) ∨
    (q = 72 ∧ a0 = cls m112.term ∧ a1 = cls m58.term) := by
  rcases possibilities_UniqueID h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inl ⟨hq, e0, e1⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inl ⟨hq, e0, e1⟩)
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (⟨hq, e0, e1⟩))

private theorem rowsA_UniquePSK {q : Rat} {a0 a1 a2 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "UniquePSK" [a0, a1, a2] q) :
    (q = 74 ∧ a0 = cls m112.term ∧ a1 = cls m111.term ∧ a2 = cls m62.term) := by
  rcases possibilities_UniquePSK h with ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact ⟨hq, e0, e1, e2⟩

private theorem law_UniqueID : Models sourceTheory.sig (actionsTrace witness) IKEv2PSK_main.UniqueID.deep := by
  intro θ _
  change (∀ (msg_ID : Message), InDomain sourceTheory.sig .msg msg_ID → (∀ (msg_o1 : Message), InDomain sourceTheory.sig .msg msg_o1 → (∀ (msg_o2 : Message), InDomain sourceTheory.sig .msg msg_o2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UniqueID" [cls msg_ID, cls msg_o1] time_i) ∧ (observed "UniqueID" [cls msg_ID, cls msg_o2] time_j)) → (EqE sourceTheory.sig.equations msg_o1 msg_o2)))))))
  intro x_0 _ x_1 _ x_2 _ t_3 t_4
  rintro ⟨h_5, h_6⟩
  rcases rowsA_UniqueID h_5 with ⟨rfl, e_7, e_8⟩ | ⟨rfl, e_15, e_16⟩ | ⟨rfl, e_23, e_24⟩
  · rcases rowsA_UniqueID h_6 with ⟨rfl, e_9, e_10⟩ | ⟨rfl, e_11, e_12⟩ | ⟨rfl, e_13, e_14⟩
    · exact Msg.cls_eq_iff.mp (e_8.trans e_10.symm)
    · exact absurd (e_7.symm.trans e_11) (distinctFreeMessages m111.term m60.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_7.symm.trans e_13) (distinctFreeMessages m111.term m112.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_UniqueID h_6 with ⟨rfl, e_17, e_18⟩ | ⟨rfl, e_19, e_20⟩ | ⟨rfl, e_21, e_22⟩
    · exact absurd (e_15.symm.trans e_17) (distinctFreeMessages m60.term m111.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_16.trans e_20.symm)
    · exact absurd (e_15.symm.trans e_21) (distinctFreeMessages m60.term m112.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_UniqueID h_6 with ⟨rfl, e_25, e_26⟩ | ⟨rfl, e_27, e_28⟩ | ⟨rfl, e_29, e_30⟩
    · exact absurd (e_23.symm.trans e_25) (distinctFreeMessages m112.term m111.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_23.symm.trans e_27) (distinctFreeMessages m112.term m60.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_24.trans e_30.symm)

private theorem law_UniqueID2 : Models sourceTheory.sig (actionsTrace witness) IKEv2PSK_main.UniqueID2.deep := by
  intro θ _
  change (∀ (msg_ID1 : Message), InDomain sourceTheory.sig .msg msg_ID1 → (∀ (msg_ID2 : Message), InDomain sourceTheory.sig .msg msg_ID2 → (∀ (msg_o : Message), InDomain sourceTheory.sig .msg msg_o → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UniqueID" [cls msg_ID1, cls msg_o] time_i) ∧ (observed "UniqueID" [cls msg_ID2, cls msg_o] time_j)) → (EqE sourceTheory.sig.equations msg_ID1 msg_ID2)))))))
  intro x_31 _ x_32 _ x_33 _ t_34 t_35
  rintro ⟨h_36, h_37⟩
  rcases rowsA_UniqueID h_36 with ⟨rfl, e_38, e_39⟩ | ⟨rfl, e_46, e_47⟩ | ⟨rfl, e_54, e_55⟩
  · rcases rowsA_UniqueID h_37 with ⟨rfl, e_40, e_41⟩ | ⟨rfl, e_42, e_43⟩ | ⟨rfl, e_44, e_45⟩
    · exact Msg.cls_eq_iff.mp (e_38.trans e_40.symm)
    · exact absurd (e_39.symm.trans e_43) (distinctFreeMessages m59.term m61.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_39.symm.trans e_45) (distinctFreeMessages m59.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_UniqueID h_37 with ⟨rfl, e_48, e_49⟩ | ⟨rfl, e_50, e_51⟩ | ⟨rfl, e_52, e_53⟩
    · exact absurd (e_47.symm.trans e_49) (distinctFreeMessages m61.term m59.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_46.trans e_50.symm)
    · exact absurd (e_47.symm.trans e_53) (distinctFreeMessages m61.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_UniqueID h_37 with ⟨rfl, e_56, e_57⟩ | ⟨rfl, e_58, e_59⟩ | ⟨rfl, e_60, e_61⟩
    · exact absurd (e_55.symm.trans e_57) (distinctFreeMessages m58.term m59.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_55.symm.trans e_59) (distinctFreeMessages m58.term m61.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_54.trans e_60.symm)

private theorem law_UniquePSK : Models sourceTheory.sig (actionsTrace witness) IKEv2PSK_main.UniquePSK.deep := by
  intro θ _
  change (∀ (msg_I : Message), InDomain sourceTheory.sig .msg msg_I → (∀ (msg_R : Message), InDomain sourceTheory.sig .msg msg_R → (∀ (msg_psk1 : Message), InDomain sourceTheory.sig .msg msg_psk1 → (∀ (msg_psk2 : Message), InDomain sourceTheory.sig .msg msg_psk2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UniquePSK" [cls msg_I, cls msg_R, cls msg_psk1] time_i) ∧ (observed "UniquePSK" [cls msg_I, cls msg_R, cls msg_psk2] time_j)) → (EqE sourceTheory.sig.equations msg_psk1 msg_psk2))))))))
  intro x_62 _ x_63 _ x_64 _ x_65 _ t_66 t_67
  rintro ⟨h_68, h_69⟩
  rcases rowsA_UniquePSK h_68 with ⟨rfl, e_70, e_71, e_72⟩
  rcases rowsA_UniquePSK h_69 with ⟨rfl, e_73, e_74, e_75⟩
  exact Msg.cls_eq_iff.mp (e_72.trans e_75.symm)

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [IKEv2PSK_main.UniqueID.deep, IKEv2PSK_main.UniqueID2.deep, IKEv2PSK_main.UniquePSK.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact law_UniqueID
  · exact law_UniqueID2
  · exact law_UniquePSK

theorem refutation : ¬ IKEv2PSK_main.Rekey_aliveness_R := by
  intro claim
  let b : GroundBindings sourceTheory.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  have claimed := claim (actionsTrace witness) admissible θ b.sorted
  change (∀ (msg_I : Message), InDomain sourceTheory.sig .msg msg_I → (∀ (msg_R : Message), InDomain sourceTheory.sig .msg msg_R → (∀ (msg_Keys : Message), InDomain sourceTheory.sig .msg msg_Keys → (∀ (msg_newKeys : Message), InDomain sourceTheory.sig .msg msg_newKeys → (∀ (msg_spiI : Message), InDomain sourceTheory.sig .msg msg_spiI → (∀ (msg_spiR : Message), InDomain sourceTheory.sig .msg msg_spiR → (∀ (msg_ni : Message), InDomain sourceTheory.sig .msg msg_ni → (∀ (msg_nr : Message), InDomain sourceTheory.sig .msg msg_nr → (∀ (time_i : Rat), ((observed "REKEY_SA_CompleteR" [cls msg_I, cls msg_R, cls msg_Keys, cls msg_newKeys, cls msg_spiI, cls msg_spiR, cls msg_ni, cls msg_nr] time_i) → (∃ (time_j : Rat), ((observed "REKEY_Aliveness" [cls msg_I] time_j) ∧ (time_j < time_i))))))))))))) at claimed
  have h_76 := claimed m112.term m112.built m111.term m111.built m118.term m118.built m144.term m144.built m29.term m29.built m126.term m126.built m27.term m27.built m121.term m121.built 93
  have h_77 := h_76 (by
      exact (hasAction_sound (i := 92) (rep := rep) («as» := witness) (name := "REKEY_SA_CompleteR") (args := [m112.term, m111.term, m118.term, m144.term, m29.term, m126.term, m27.term, m121.term]) (by decide +kernel)))
  obtain ⟨t_78, ⟨h_79, h_80⟩⟩ := h_77
  rcases rowsA_REKEY_Aliveness h_79 with ⟨rfl, e_81⟩
  exact absurd e_81 (distinctFreeMessages m112.term m111.term (by decide +kernel) (by decide +kernel) (by decide +kernel))

#tamarin_check_axioms refutation

end IKEv2PSK_main.Rekey_aliveness_R
