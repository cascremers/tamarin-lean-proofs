import TamarinDyLean.ProtocolProofs.GroundSingle
import External.ikev2_rfc8784_psk.IKEv2_PSK_main.Trace
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace IKEv2PSK_main.RekeyChild_aliveness_I_v2
open Tamarin.Semantics GroundExecution
open IKEv2PSK_main

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private abbrev sourceTheory := IKEv2PSK_main.deep

private def m0 : Value sourceTheory.sig := .fresh 9
private def m1 : Value sourceTheory.sig := .pub "IKE_SA_INIT"
private def m2 : Value sourceTheory.sig := .pub "msg1"
private def m3 : Value sourceTheory.sig := .pub "flag_i"
private def m4 : Value sourceTheory.sig := .pub "g"
private def m5 : Value sourceTheory.sig := .fresh 10
private def m6 : Value sourceTheory.sig := .app "exp" [m4, m5] (by decide)
private def m7 : Value sourceTheory.sig := .fresh 8
private def m8 : Value sourceTheory.sig := .pub "USE_PPK"
private def m9 : Value sourceTheory.sig := .app "pair" [m7, m8] (by decide)
private def m10 : Value sourceTheory.sig := .app "pair" [m6, m9] (by decide)
private def m11 : Value sourceTheory.sig := .app "pair" [m3, m10] (by decide)
private def m12 : Value sourceTheory.sig := .app "pair" [m2, m11] (by decide)
private def m13 : Value sourceTheory.sig := .app "pair" [m1, m12] (by decide)
private def m14 : Value sourceTheory.sig := .app "pair" [m0, m13] (by decide)
private def m15 : Value sourceTheory.sig := .fresh 19
private def m16 : Value sourceTheory.sig := .fresh 18
private def m17 : Value sourceTheory.sig := .pub "flag_r"
private def m18 : Value sourceTheory.sig := .app "exp" [m4, m15] (by decide)
private def m19 : Value sourceTheory.sig := .fresh 17
private def m20 : Value sourceTheory.sig := .app "pair" [m19, m8] (by decide)
private def m21 : Value sourceTheory.sig := .app "pair" [m18, m20] (by decide)
private def m22 : Value sourceTheory.sig := .app "pair" [m17, m21] (by decide)
private def m23 : Value sourceTheory.sig := .app "pair" [m2, m22] (by decide)
private def m24 : Value sourceTheory.sig := .app "pair" [m1, m23] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m16, m24] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m0, m25] (by decide)
private def m27 : Value sourceTheory.sig := .pub "?nR"
private def m28 : Value sourceTheory.sig := .pub "?KEr_rekey"
private def m29 : Value sourceTheory.sig := .pub "?spiR"
private def m30 : Value sourceTheory.sig := .app "pair" [m27, m28] (by decide)
private def m31 : Value sourceTheory.sig := .pub "REKEY_RESPONSE"
private def m32 : Value sourceTheory.sig := .app "pair" [m29, m30] (by decide)
private def m33 : Value sourceTheory.sig := .app "pair" [m7, m19] (by decide)
private def m34 : Value sourceTheory.sig := .app "mult" [m5, m15] (by decide)
private def m35 : Value sourceTheory.sig := .app "exp" [m4, m34] (by decide)
private def m36 : Value sourceTheory.sig := .app "pair" [m0, m16] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m19, m36] (by decide)
private def m38 : Value sourceTheory.sig := .app "prf" [m33, m35] (by decide)
private def m39 : Value sourceTheory.sig := .app "pair" [m7, m37] (by decide)
private def m40 : Value sourceTheory.sig := .app "pair" [m38, m39] (by decide)
private def m41 : Value sourceTheory.sig := .pub "er"
private def m42 : Value sourceTheory.sig := .app "select" [m40, m41] (by decide)
private def m43 : Value sourceTheory.sig := .app "pair" [m31, m32] (by decide)
private def m44 : Value sourceTheory.sig := .app "h" [m42] (by decide)
private def m45 : Value sourceTheory.sig := .pub "ar"
private def m46 : Value sourceTheory.sig := .app "select" [m40, m45] (by decide)
private def m47 : Value sourceTheory.sig := .app "h" [m46] (by decide)
private def m48 : Value sourceTheory.sig := .app "senc" [m43, m44] (by decide)
private def m49 : Value sourceTheory.sig := .app "hmac" [m43, m47] (by decide)
private def m50 : Value sourceTheory.sig := .app "pair" [m48, m49] (by decide)
private def m51 : Value sourceTheory.sig := .pub "msg4"
private def m52 : Value sourceTheory.sig := .app "pair" [m17, m50] (by decide)
private def m53 : Value sourceTheory.sig := .pub "REKEY_SA"
private def m54 : Value sourceTheory.sig := .app "pair" [m51, m52] (by decide)
private def m55 : Value sourceTheory.sig := .app "pair" [m53, m54] (by decide)
private def m56 : Value sourceTheory.sig := .app "pair" [m16, m55] (by decide)
private def m57 : Value sourceTheory.sig := .app "pair" [m0, m56] (by decide)
private def m58 : Value sourceTheory.sig := .fresh 5
private def m59 : Value sourceTheory.sig := .fresh 35
private def m60 : Value sourceTheory.sig := .fresh 31
private def m61 : Value sourceTheory.sig := .fresh 30
private def m62 : Value sourceTheory.sig := .fresh 38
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
private def m79 : Value sourceTheory.sig := .fresh 42
private def m80 : Value sourceTheory.sig := .pub "notify_initial_contact"
private def m81 : Value sourceTheory.sig := .pub "ppk_identity"
private def m82 : Value sourceTheory.sig := .app "pair" [m81, m60] (by decide)
private def m83 : Value sourceTheory.sig := .app "pair" [m80, m82] (by decide)
private def m84 : Value sourceTheory.sig := .app "pair" [m79, m83] (by decide)
private def m85 : Value sourceTheory.sig := .app "pair" [m78, m84] (by decide)
private def m86 : Value sourceTheory.sig := .app "pair" [m58, m85] (by decide)
private def m87 : Value sourceTheory.sig := .pub "ei"
private def m88 : Value sourceTheory.sig := .app "select" [m40, m87] (by decide)
private def m89 : Value sourceTheory.sig := .app "h" [m88] (by decide)
private def m90 : Value sourceTheory.sig := .app "senc" [m86, m89] (by decide)
private def m91 : Value sourceTheory.sig := .pub "ai"
private def m92 : Value sourceTheory.sig := .app "select" [m40, m91] (by decide)
private def m93 : Value sourceTheory.sig := .app "h" [m92] (by decide)
private def m94 : Value sourceTheory.sig := .app "hmac" [m86, m93] (by decide)
private def m95 : Value sourceTheory.sig := .app "pair" [m90, m94] (by decide)
private def m96 : Value sourceTheory.sig := .app "pair" [m3, m95] (by decide)
private def m97 : Value sourceTheory.sig := .app "pair" [m64, m96] (by decide)
private def m98 : Value sourceTheory.sig := .app "pair" [m63, m97] (by decide)
private def m99 : Value sourceTheory.sig := .app "pair" [m16, m98] (by decide)
private def m100 : Value sourceTheory.sig := .app "pair" [m0, m99] (by decide)
private def m101 : Value sourceTheory.sig := .pub "pr"
private def m102 : Value sourceTheory.sig := .app "select" [m40, m101] (by decide)
private def m103 : Value sourceTheory.sig := .app "h" [m102] (by decide)
private def m104 : Value sourceTheory.sig := .app "pair" [m103, m71] (by decide)
private def m105 : Value sourceTheory.sig := .app "prf" [m61, m104] (by decide)
private def m106 : Value sourceTheory.sig := .app "hmac" [m59, m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "pair" [m7, m106] (by decide)
private def m108 : Value sourceTheory.sig := .app "pair" [m26, m107] (by decide)
private def m109 : Value sourceTheory.sig := .app "pair" [m67, m108] (by decide)
private def m110 : Value sourceTheory.sig := .app "h" [m109] (by decide)
private def m111 : Value sourceTheory.sig := .fresh 49
private def m112 : Value sourceTheory.sig := .app "pair" [m111, m81] (by decide)
private def m113 : Value sourceTheory.sig := .app "pair" [m110, m112] (by decide)
private def m114 : Value sourceTheory.sig := .app "pair" [m59, m113] (by decide)
private def m115 : Value sourceTheory.sig := .app "senc" [m114, m44] (by decide)
private def m116 : Value sourceTheory.sig := .app "hmac" [m114, m47] (by decide)
private def m117 : Value sourceTheory.sig := .app "pair" [m115, m116] (by decide)
private def m118 : Value sourceTheory.sig := .app "pair" [m17, m117] (by decide)
private def m119 : Value sourceTheory.sig := .app "pair" [m64, m118] (by decide)
private def m120 : Value sourceTheory.sig := .app "pair" [m63, m119] (by decide)
private def m121 : Value sourceTheory.sig := .app "pair" [m16, m120] (by decide)
private def m122 : Value sourceTheory.sig := .app "pair" [m0, m121] (by decide)
private def m123 : Value sourceTheory.sig := .pub "d"
private def m124 : Value sourceTheory.sig := .app "select" [m40, m123] (by decide)
private def m125 : Value sourceTheory.sig := .app "h" [m124] (by decide)
private def m126 : Value sourceTheory.sig := .app "pair" [m125, m71] (by decide)
private def m127 : Value sourceTheory.sig := .app "prf" [m61, m126] (by decide)
private def m128 : Value sourceTheory.sig := .fresh 1
private def m129 : Value sourceTheory.sig := .fresh 0
private def m130 : Value sourceTheory.sig := .fresh 64
private def m131 : Value sourceTheory.sig := .fresh 63
private def m132 : Value sourceTheory.sig := .fresh 65
private def m133 : Value sourceTheory.sig := .pub "$I"
private def m134 : Value sourceTheory.sig := .pub "$R"
private def m135 : Value sourceTheory.sig := .app "pair" [m73, m105] (by decide)
private def m136 : Value sourceTheory.sig := .app "pair" [m44, m135] (by decide)
private def m137 : Value sourceTheory.sig := .app "pair" [m89, m136] (by decide)
private def m138 : Value sourceTheory.sig := .app "pair" [m47, m137] (by decide)
private def m139 : Value sourceTheory.sig := .app "pair" [m93, m138] (by decide)
private def m140 : Value sourceTheory.sig := .app "pair" [m127, m139] (by decide)
private def m141 : Value sourceTheory.sig := .app "exp" [m28, m130] (by decide)
private def m142 : Value sourceTheory.sig := .app "pair" [m131, m27] (by decide)
private def m143 : Value sourceTheory.sig := .app "pair" [m141, m142] (by decide)
private def m144 : Value sourceTheory.sig := .app "pair" [m127, m143] (by decide)
private def m145 : Value sourceTheory.sig := .app "h" [m144] (by decide)
private def m146 : Value sourceTheory.sig := .app "pair" [m132, m29] (by decide)
private def m147 : Value sourceTheory.sig := .app "pair" [m27, m146] (by decide)
private def m148 : Value sourceTheory.sig := .app "pair" [m131, m147] (by decide)
private def m149 : Value sourceTheory.sig := .app "pair" [m145, m148] (by decide)
private def m150 : Value sourceTheory.sig := .app "select" [m149, m123] (by decide)
private def m151 : Value sourceTheory.sig := .app "h" [m150] (by decide)
private def m152 : Value sourceTheory.sig := .app "select" [m149, m91] (by decide)
private def m153 : Value sourceTheory.sig := .app "h" [m152] (by decide)
private def m154 : Value sourceTheory.sig := .app "select" [m149, m45] (by decide)
private def m155 : Value sourceTheory.sig := .app "h" [m154] (by decide)
private def m156 : Value sourceTheory.sig := .app "select" [m149, m87] (by decide)
private def m157 : Value sourceTheory.sig := .app "h" [m156] (by decide)
private def m158 : Value sourceTheory.sig := .app "select" [m149, m41] (by decide)
private def m159 : Value sourceTheory.sig := .app "h" [m158] (by decide)
private def m160 : Value sourceTheory.sig := .app "pair" [m157, m159] (by decide)
private def m161 : Value sourceTheory.sig := .app "pair" [m155, m160] (by decide)
private def m162 : Value sourceTheory.sig := .app "pair" [m153, m161] (by decide)
private def m163 : Value sourceTheory.sig := .app "pair" [m151, m162] (by decide)

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.powers (GroundAC.extend (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel))
    "mult" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered) (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    fresh sourceTheory 1,
    -- generate_ppk
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
        fresh := [("id_ppk", 1), ("ppk", 0)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    fresh sourceTheory 5,
    -- enrol_agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ID", 5)],
        publicNames := [("A", "$I")] },
    fresh sourceTheory 8,
    fresh sourceTheory 9,
    fresh sourceTheory 10,
    -- IKE_SA_INIT_I
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("SPI_init", 9), ("e_init", 10), ("n_init", 8)],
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
    fresh sourceTheory 17,
    fresh sourceTheory 18,
    fresh sourceTheory 19,
    -- IKE_SA_INIT_R
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("SPI_resp", 18), ("e_resp", 19), ("n_resp", 17)],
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
    publicName sourceTheory "flag_r",
    publicName sourceTheory "REKEY_RESPONSE",
    publicName sourceTheory "?spiR",
    publicName sourceTheory "?nR",
    publicName sourceTheory "?KEr_rekey",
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
    publicName sourceTheory "er",
    construct sourceTheory "select" [m40, m41] (by decide +kernel),
    construct sourceTheory "h" [m42] (by decide +kernel),
    construct sourceTheory "senc" [m43, m44] (by decide +kernel),
    publicName sourceTheory "ar",
    construct sourceTheory "select" [m40, m45] (by decide +kernel),
    construct sourceTheory "h" [m46] (by decide +kernel),
    construct sourceTheory "hmac" [m43, m47] (by decide +kernel),
    construct sourceTheory "pair" [m48, m49] (by decide +kernel),
    construct sourceTheory "pair" [m17, m50] (by decide +kernel),
    construct sourceTheory "pair" [m51, m52] (by decide +kernel),
    construct sourceTheory "pair" [m53, m54] (by decide +kernel),
    construct sourceTheory "pair" [m16, m55] (by decide +kernel),
    construct sourceTheory "pair" [m0, m56] (by decide +kernel),
    send sourceTheory m57,
    send sourceTheory m26,
    fresh sourceTheory 30,
    fresh sourceTheory 31,
    -- generate_ppk
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
        fresh := [("id_ppk", 31), ("ppk", 30)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    fresh sourceTheory 35,
    -- enrol_agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ID", 35)],
        publicNames := [("A", "$R")] },
    fresh sourceTheory 38,
    -- generate_psk
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        fresh := [("psk", 38)],
        messages := [("ID_init", m58), ("ID_resp", m59)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    fresh sourceTheory 42,
    -- IKE_AUTH_I
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("SPIi2", 42)],
        messages := [("ID_init", m58), ("ID_resp", m59), ("KEr", m18), ("SPI_init", m0), ("SPI_resp", m16), ("e_init", m5), ("id_ppk", m60), ("msg1", m14), ("n_init", m7), ("n_resp", m19), ("ppk", m61), ("psk", m62)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    publicName sourceTheory "IKE_AUTH",
    publicName sourceTheory "msg2",
    observe sourceTheory m100,
    construct sourceTheory "snd" [m100] (by decide +kernel),
    construct sourceTheory "snd" [m99] (by decide +kernel),
    construct sourceTheory "snd" [m98] (by decide +kernel),
    construct sourceTheory "snd" [m97] (by decide +kernel),
    construct sourceTheory "snd" [m96] (by decide +kernel),
    construct sourceTheory "fst" [m95] (by decide +kernel),
    construct sourceTheory "snd" [m95] (by decide +kernel),
    send sourceTheory m100,
    fresh sourceTheory 49,
    -- IKE_AUTH_R
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("SPIr2", 49)],
        messages := [("ID_init", m58), ("ID_resp", m59), ("S", m39), ("SKEYSEED", m38), ("SPI_init", m0), ("SPI_resp", m16), ("SPIi2", m79), ("id_ppk", m60), ("msg1", m14), ("msg2", m26), ("n_init", m7), ("n_resp", m19), ("ppk", m61), ("psk", m62)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    observe sourceTheory m122,
    construct sourceTheory "snd" [m122] (by decide +kernel),
    construct sourceTheory "snd" [m121] (by decide +kernel),
    construct sourceTheory "snd" [m120] (by decide +kernel),
    construct sourceTheory "snd" [m119] (by decide +kernel),
    construct sourceTheory "snd" [m118] (by decide +kernel),
    construct sourceTheory "fst" [m117] (by decide +kernel),
    construct sourceTheory "snd" [m117] (by decide +kernel),
    send sourceTheory m122,
    -- IKE_AUTH_COMPLETE
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        messages := [("ID_init", m58), ("ID_resp", m59), ("SK_ai", m93), ("SK_ar", m47), ("SK_d", m127), ("SK_ei", m89), ("SK_er", m44), ("SK_pi", m73), ("SK_pr", m105), ("SPI_init", m0), ("SPI_resp", m16), ("SPIi2", m79), ("SPIr2", m111), ("generatedKey", m40), ("id_ppk", m128), ("msg1", m14), ("msg2", m26), ("n_init", m7), ("n_resp", m19), ("ppk", m129), ("psk", m62)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    fresh sourceTheory 63,
    fresh sourceTheory 64,
    fresh sourceTheory 65,
    -- IKE_REKEY_SA_INIT
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("e_init", 64), ("n_init", 63), ("newSPI_init", 65)],
        messages := [("SK_ai", m93), ("SK_ar", m47), ("SK_d", m127), ("SK_ei", m89), ("SK_er", m44), ("SK_pi", m73), ("SK_pr", m105), ("SPI_init", m0), ("SPI_resp", m16), ("generatedKey", m40)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    -- IKE_REKEY_SA_COMPLETE_INIT
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        messages := [("KEr_rekey", m28), ("SK_ai", m93), ("SK_ar", m47), ("SK_d", m127), ("SK_ei", m89), ("SK_er", m44), ("SK_pi", m73), ("SK_pr", m105), ("SPI_init", m0), ("SPI_resp", m16), ("e_init", m130), ("generatedKey", m40), ("n_init", m131), ("n_resp", m27), ("newSPI_init", m132), ("newSPI_resp", m29)],
        publicNames := [("I", "$I"), ("R", "$R")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_REKEY_RequestI {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "REKEY_RequestI" xs q) :
    (q = 107 ∧ xs = [cls m133.term, cls m134.term, cls m140.term, cls m132.term, cls m131.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(107, [m133.term, m134.term, m140.term, m132.term, m131.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_REKEY_SA_CompleteI {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "REKEY_SA_CompleteI" xs q) :
    (q = 108 ∧ xs = [cls m133.term, cls m134.term, cls m140.term, cls m163.term, cls m132.term, cls m29.term, cls m131.term, cls m27.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(108, [m133.term, m134.term, m140.term, m163.term, m132.term, m29.term, m131.term, m27.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_UniqueID {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UniqueID" xs q) :
    (q = 3 ∧ xs = [cls m128.term, cls m129.term]) ∨
    (q = 5 ∧ xs = [cls m133.term, cls m58.term]) ∨
    (q = 74 ∧ xs = [cls m60.term, cls m61.term]) ∨
    (q = 76 ∧ xs = [cls m134.term, cls m59.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(3, [m128.term, m129.term]), (5, [m133.term, m58.term]), (74, [m60.term, m61.term]), (76, [m134.term, m59.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))

private theorem possibilities_UniquePSK {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UniquePSK" xs q) :
    (q = 78 ∧ xs = [cls m133.term, cls m134.term, cls m62.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(78, [m133.term, m134.term, m62.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem rowsA_REKEY_RequestI {q : Rat} {a0 a1 a2 a3 a4 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "REKEY_RequestI" [a0, a1, a2, a3, a4] q) :
    (q = 107 ∧ a0 = cls m133.term ∧ a1 = cls m134.term ∧ a2 = cls m140.term ∧ a3 = cls m132.term ∧ a4 = cls m131.term) := by
  rcases possibilities_REKEY_RequestI h with ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; injection hx with e3 hx; injection hx with e4 hx; exact ⟨hq, e0, e1, e2, e3, e4⟩

private theorem rowsA_UniqueID {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "UniqueID" [a0, a1] q) :
    (q = 3 ∧ a0 = cls m128.term ∧ a1 = cls m129.term) ∨
    (q = 5 ∧ a0 = cls m133.term ∧ a1 = cls m58.term) ∨
    (q = 74 ∧ a0 = cls m60.term ∧ a1 = cls m61.term) ∨
    (q = 76 ∧ a0 = cls m134.term ∧ a1 = cls m59.term) := by
  rcases possibilities_UniqueID h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inl ⟨hq, e0, e1⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inl ⟨hq, e0, e1⟩)
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (⟨hq, e0, e1⟩)))

private theorem rowsA_UniquePSK {q : Rat} {a0 a1 a2 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "UniquePSK" [a0, a1, a2] q) :
    (q = 78 ∧ a0 = cls m133.term ∧ a1 = cls m134.term ∧ a2 = cls m62.term) := by
  rcases possibilities_UniquePSK h with ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact ⟨hq, e0, e1, e2⟩

private theorem law_UniqueID : Models sourceTheory.sig (actionsTrace witness) IKEv2PSK_main.UniqueID.deep := by
  intro θ _
  change (∀ (msg_ID : Message), InDomain sourceTheory.sig .msg msg_ID → (∀ (msg_o1 : Message), InDomain sourceTheory.sig .msg msg_o1 → (∀ (msg_o2 : Message), InDomain sourceTheory.sig .msg msg_o2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UniqueID" [cls msg_ID, cls msg_o1] time_i) ∧ (observed "UniqueID" [cls msg_ID, cls msg_o2] time_j)) → (EqE sourceTheory.sig.equations msg_o1 msg_o2)))))))
  intro x_0 _ x_1 _ x_2 _ t_3 t_4
  rintro ⟨h_5, h_6⟩
  rcases rowsA_UniqueID h_5 with ⟨rfl, e_7, e_8⟩ | ⟨rfl, e_17, e_18⟩ | ⟨rfl, e_27, e_28⟩ | ⟨rfl, e_37, e_38⟩
  · rcases rowsA_UniqueID h_6 with ⟨rfl, e_9, e_10⟩ | ⟨rfl, e_11, e_12⟩ | ⟨rfl, e_13, e_14⟩ | ⟨rfl, e_15, e_16⟩
    · exact Msg.cls_eq_iff.mp (e_8.trans e_10.symm)
    · exact absurd (e_7.symm.trans e_11) (distinctFreeMessages m128.term m133.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_7.symm.trans e_13) (distinctFreeMessages m128.term m60.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_7.symm.trans e_15) (distinctFreeMessages m128.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_UniqueID h_6 with ⟨rfl, e_19, e_20⟩ | ⟨rfl, e_21, e_22⟩ | ⟨rfl, e_23, e_24⟩ | ⟨rfl, e_25, e_26⟩
    · exact absurd (e_17.symm.trans e_19) (distinctFreeMessages m133.term m128.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_18.trans e_22.symm)
    · exact absurd (e_17.symm.trans e_23) (distinctFreeMessages m133.term m60.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_17.symm.trans e_25) (distinctFreeMessages m133.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_UniqueID h_6 with ⟨rfl, e_29, e_30⟩ | ⟨rfl, e_31, e_32⟩ | ⟨rfl, e_33, e_34⟩ | ⟨rfl, e_35, e_36⟩
    · exact absurd (e_27.symm.trans e_29) (distinctFreeMessages m60.term m128.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_27.symm.trans e_31) (distinctFreeMessages m60.term m133.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_28.trans e_34.symm)
    · exact absurd (e_27.symm.trans e_35) (distinctFreeMessages m60.term m134.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_UniqueID h_6 with ⟨rfl, e_39, e_40⟩ | ⟨rfl, e_41, e_42⟩ | ⟨rfl, e_43, e_44⟩ | ⟨rfl, e_45, e_46⟩
    · exact absurd (e_37.symm.trans e_39) (distinctFreeMessages m134.term m128.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_37.symm.trans e_41) (distinctFreeMessages m134.term m133.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_37.symm.trans e_43) (distinctFreeMessages m134.term m60.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_38.trans e_46.symm)

private theorem law_UniqueID2 : Models sourceTheory.sig (actionsTrace witness) IKEv2PSK_main.UniqueID2.deep := by
  intro θ _
  change (∀ (msg_ID1 : Message), InDomain sourceTheory.sig .msg msg_ID1 → (∀ (msg_ID2 : Message), InDomain sourceTheory.sig .msg msg_ID2 → (∀ (msg_o : Message), InDomain sourceTheory.sig .msg msg_o → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UniqueID" [cls msg_ID1, cls msg_o] time_i) ∧ (observed "UniqueID" [cls msg_ID2, cls msg_o] time_j)) → (EqE sourceTheory.sig.equations msg_ID1 msg_ID2)))))))
  intro x_47 _ x_48 _ x_49 _ t_50 t_51
  rintro ⟨h_52, h_53⟩
  rcases rowsA_UniqueID h_52 with ⟨rfl, e_54, e_55⟩ | ⟨rfl, e_64, e_65⟩ | ⟨rfl, e_74, e_75⟩ | ⟨rfl, e_84, e_85⟩
  · rcases rowsA_UniqueID h_53 with ⟨rfl, e_56, e_57⟩ | ⟨rfl, e_58, e_59⟩ | ⟨rfl, e_60, e_61⟩ | ⟨rfl, e_62, e_63⟩
    · exact Msg.cls_eq_iff.mp (e_54.trans e_56.symm)
    · exact absurd (e_55.symm.trans e_59) (distinctFreeMessages m129.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_55.symm.trans e_61) (distinctFreeMessages m129.term m61.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_55.symm.trans e_63) (distinctFreeMessages m129.term m59.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_UniqueID h_53 with ⟨rfl, e_66, e_67⟩ | ⟨rfl, e_68, e_69⟩ | ⟨rfl, e_70, e_71⟩ | ⟨rfl, e_72, e_73⟩
    · exact absurd (e_65.symm.trans e_67) (distinctFreeMessages m58.term m129.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_64.trans e_68.symm)
    · exact absurd (e_65.symm.trans e_71) (distinctFreeMessages m58.term m61.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_65.symm.trans e_73) (distinctFreeMessages m58.term m59.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_UniqueID h_53 with ⟨rfl, e_76, e_77⟩ | ⟨rfl, e_78, e_79⟩ | ⟨rfl, e_80, e_81⟩ | ⟨rfl, e_82, e_83⟩
    · exact absurd (e_75.symm.trans e_77) (distinctFreeMessages m61.term m129.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_75.symm.trans e_79) (distinctFreeMessages m61.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_74.trans e_80.symm)
    · exact absurd (e_75.symm.trans e_83) (distinctFreeMessages m61.term m59.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_UniqueID h_53 with ⟨rfl, e_86, e_87⟩ | ⟨rfl, e_88, e_89⟩ | ⟨rfl, e_90, e_91⟩ | ⟨rfl, e_92, e_93⟩
    · exact absurd (e_85.symm.trans e_87) (distinctFreeMessages m59.term m129.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_85.symm.trans e_89) (distinctFreeMessages m59.term m58.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_85.symm.trans e_91) (distinctFreeMessages m59.term m61.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_84.trans e_92.symm)

private theorem law_UniquePSK : Models sourceTheory.sig (actionsTrace witness) IKEv2PSK_main.UniquePSK.deep := by
  intro θ _
  change (∀ (msg_I : Message), InDomain sourceTheory.sig .msg msg_I → (∀ (msg_R : Message), InDomain sourceTheory.sig .msg msg_R → (∀ (msg_psk1 : Message), InDomain sourceTheory.sig .msg msg_psk1 → (∀ (msg_psk2 : Message), InDomain sourceTheory.sig .msg msg_psk2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UniquePSK" [cls msg_I, cls msg_R, cls msg_psk1] time_i) ∧ (observed "UniquePSK" [cls msg_I, cls msg_R, cls msg_psk2] time_j)) → (EqE sourceTheory.sig.equations msg_psk1 msg_psk2))))))))
  intro x_94 _ x_95 _ x_96 _ x_97 _ t_98 t_99
  rintro ⟨h_100, h_101⟩
  rcases rowsA_UniquePSK h_100 with ⟨rfl, e_102, e_103, e_104⟩
  rcases rowsA_UniquePSK h_101 with ⟨rfl, e_105, e_106, e_107⟩
  exact Msg.cls_eq_iff.mp (e_104.trans e_107.symm)

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [IKEv2PSK_main.UniqueID.deep, IKEv2PSK_main.UniqueID2.deep, IKEv2PSK_main.UniquePSK.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact law_UniqueID
  · exact law_UniqueID2
  · exact law_UniquePSK

theorem refutation : ¬ IKEv2PSK_main.RekeyChild_aliveness_I_v2 := by
  intro claim
  let b : GroundBindings sourceTheory.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  have claimed := claim (actionsTrace witness) admissible θ b.sorted
  change (∀ (msg_spiI : Message), InDomain sourceTheory.sig .msg msg_spiI → (∀ (msg_spiR : Message), InDomain sourceTheory.sig .msg msg_spiR → (∀ (msg_I : Message), InDomain sourceTheory.sig .msg msg_I → (∀ (msg_R : Message), InDomain sourceTheory.sig .msg msg_R → (∀ (msg_keys : Message), InDomain sourceTheory.sig .msg msg_keys → (∀ (msg_newKeys : Message), InDomain sourceTheory.sig .msg msg_newKeys → (∀ (msg_nI : Message), InDomain sourceTheory.sig .msg msg_nI → (∀ (msg_nR : Message), InDomain sourceTheory.sig .msg msg_nR → (∀ (time_i : Rat), ((observed "REKEY_SA_CompleteI" [cls msg_I, cls msg_R, cls msg_keys, cls msg_newKeys, cls msg_spiI, cls msg_spiR, cls msg_nI, cls msg_nR] time_i) → ((∃ (msg_spiI1 : Message), InDomain sourceTheory.sig .msg msg_spiI1 ∧ (∃ (msg_spiR1 : Message), InDomain sourceTheory.sig .msg msg_spiR1 ∧ (∃ (msg_I1 : Message), InDomain sourceTheory.sig .msg msg_I1 ∧ (∃ (msg_keys1 : Message), InDomain sourceTheory.sig .msg msg_keys1 ∧ (∃ (msg_newKeys1 : Message), InDomain sourceTheory.sig .msg msg_newKeys1 ∧ (∃ (msg_nI1 : Message), InDomain sourceTheory.sig .msg msg_nI1 ∧ (∃ (msg_nR1 : Message), InDomain sourceTheory.sig .msg msg_nR1 ∧ (∃ (time_j : Rat), ((observed "REKEY_SA_CompleteR" [cls msg_I1, cls msg_R, cls msg_keys1, cls msg_newKeys1, cls msg_spiI1, cls msg_spiR1, cls msg_nI1, cls msg_nR1] time_j) ∧ (time_j < time_i)))))))))) ∨ (∃ (msg_I1 : Message), InDomain sourceTheory.sig .msg msg_I1 ∧ (∃ (msg_keys1 : Message), InDomain sourceTheory.sig .msg msg_keys1 ∧ (∃ (msg_spiI1 : Message), InDomain sourceTheory.sig .msg msg_spiI1 ∧ (∃ (msg_nI1 : Message), InDomain sourceTheory.sig .msg msg_nI1 ∧ (∃ (time_j : Rat), ((observed "REKEY_RequestI" [cls msg_R, cls msg_I1, cls msg_keys1, cls msg_spiI1, cls msg_nI1] time_j) ∧ (time_j < time_i)))))))))))))))))) at claimed
  have h_108 := claimed m132.term m132.built m29.term m29.built m133.term m133.built m134.term m134.built m140.term m140.built m163.term m163.built m131.term m131.built m27.term m27.built 108
  have h_109 := h_108 (by
      exact (hasAction_sound (i := 107) (rep := rep) («as» := witness) (name := "REKEY_SA_CompleteI") (args := [m133.term, m134.term, m140.term, m163.term, m132.term, m29.term, m131.term, m27.term]) (by decide +kernel)))
  rcases h_109 with h_110 | h_111
  · obtain ⟨x_112, _, x_113, _, x_114, _, x_115, _, x_116, _, x_117, _, x_118, _, t_119, ⟨h_120, h_121⟩⟩ := h_110
    exact (absent (steps := witness) (f := _) (by rfl) h_120).elim
  · obtain ⟨x_122, _, x_123, _, x_124, _, x_125, _, t_126, ⟨h_127, h_128⟩⟩ := h_111
    rcases rowsA_REKEY_RequestI h_127 with ⟨rfl, e_129, e_130, e_131, e_132, e_133⟩
    exact absurd e_129 (distinctFreeMessages m134.term m133.term (by decide +kernel) (by decide +kernel) (by decide +kernel))

#tamarin_check_axioms refutation

end IKEv2PSK_main.RekeyChild_aliveness_I_v2
