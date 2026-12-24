import TamarinDyLean.ProtocolProofs.GroundSingle
import External.ikev2_rfc8784_psk.IKEv2_PSK_main.Trace
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace IKEv2PSK_main.CreateChild_exists
open Tamarin.Semantics GroundExecution
open IKEv2PSK_main

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := IKEv2PSK_main.deep

private def m0 : Value sourceTheory.sig := .fresh 0
private def m1 : Value sourceTheory.sig := .fresh 1
private def m2 : Value sourceTheory.sig := .fresh 6
private def m3 : Value sourceTheory.sig := .pub "IKE_SA_INIT"
private def m4 : Value sourceTheory.sig := .pub "msg1"
private def m5 : Value sourceTheory.sig := .pub "flag_i"
private def m6 : Value sourceTheory.sig := .pub "g"
private def m7 : Value sourceTheory.sig := .fresh 7
private def m8 : Value sourceTheory.sig := .app "exp" [m6, m7] (by decide)
private def m9 : Value sourceTheory.sig := .fresh 5
private def m10 : Value sourceTheory.sig := .pub "USE_PPK"
private def m11 : Value sourceTheory.sig := .app "pair" [m9, m10] (by decide)
private def m12 : Value sourceTheory.sig := .app "pair" [m8, m11] (by decide)
private def m13 : Value sourceTheory.sig := .app "pair" [m5, m12] (by decide)
private def m14 : Value sourceTheory.sig := .app "pair" [m4, m13] (by decide)
private def m15 : Value sourceTheory.sig := .app "pair" [m3, m14] (by decide)
private def m16 : Value sourceTheory.sig := .app "pair" [m2, m15] (by decide)
private def m17 : Value sourceTheory.sig := .fresh 9
private def m18 : Value sourceTheory.sig := .pub "flag_r"
private def m19 : Value sourceTheory.sig := .fresh 10
private def m20 : Value sourceTheory.sig := .app "exp" [m6, m19] (by decide)
private def m21 : Value sourceTheory.sig := .fresh 8
private def m22 : Value sourceTheory.sig := .app "pair" [m21, m10] (by decide)
private def m23 : Value sourceTheory.sig := .app "pair" [m20, m22] (by decide)
private def m24 : Value sourceTheory.sig := .app "pair" [m18, m23] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m4, m24] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m3, m25] (by decide)
private def m27 : Value sourceTheory.sig := .app "pair" [m17, m26] (by decide)
private def m28 : Value sourceTheory.sig := .app "pair" [m2, m27] (by decide)
private def m29 : Value sourceTheory.sig := .fresh 4
private def m30 : Value sourceTheory.sig := .fresh 3
private def m31 : Value sourceTheory.sig := .fresh 2
private def m32 : Value sourceTheory.sig := .pub "IKE_AUTH"
private def m33 : Value sourceTheory.sig := .pub "msg2"
private def m34 : Value sourceTheory.sig := .pub "KeyPadforIKEv2"
private def m35 : Value sourceTheory.sig := .app "pair" [m31, m34] (by decide)
private def m36 : Value sourceTheory.sig := .app "h" [m35] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m9, m21] (by decide)
private def m38 : Value sourceTheory.sig := .app "mult" [m19, m7] (by decide)
private def m39 : Value sourceTheory.sig := .app "exp" [m6, m38] (by decide)
private def m40 : Value sourceTheory.sig := .app "prf" [m37, m39] (by decide)
private def m41 : Value sourceTheory.sig := .app "pair" [m2, m17] (by decide)
private def m42 : Value sourceTheory.sig := .app "pair" [m21, m41] (by decide)
private def m43 : Value sourceTheory.sig := .app "pair" [m9, m42] (by decide)
private def m44 : Value sourceTheory.sig := .app "pair" [m40, m43] (by decide)
private def m45 : Value sourceTheory.sig := .pub "pi"
private def m46 : Value sourceTheory.sig := .app "select" [m44, m45] (by decide)
private def m47 : Value sourceTheory.sig := .app "h" [m46] (by decide)
private def m48 : Value sourceTheory.sig := .pub "0x01"
private def m49 : Value sourceTheory.sig := .app "pair" [m47, m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "prf" [m30, m49] (by decide)
private def m51 : Value sourceTheory.sig := .app "hmac" [m0, m50] (by decide)
private def m52 : Value sourceTheory.sig := .app "pair" [m21, m51] (by decide)
private def m53 : Value sourceTheory.sig := .app "pair" [m16, m52] (by decide)
private def m54 : Value sourceTheory.sig := .app "pair" [m36, m53] (by decide)
private def m55 : Value sourceTheory.sig := .app "h" [m54] (by decide)
private def m56 : Value sourceTheory.sig := .fresh 11
private def m57 : Value sourceTheory.sig := .pub "notify_initial_contact"
private def m58 : Value sourceTheory.sig := .pub "ppk_identity"
private def m59 : Value sourceTheory.sig := .app "pair" [m58, m29] (by decide)
private def m60 : Value sourceTheory.sig := .app "pair" [m57, m59] (by decide)
private def m61 : Value sourceTheory.sig := .app "pair" [m56, m60] (by decide)
private def m62 : Value sourceTheory.sig := .app "pair" [m55, m61] (by decide)
private def m63 : Value sourceTheory.sig := .app "pair" [m0, m62] (by decide)
private def m64 : Value sourceTheory.sig := .pub "ei"
private def m65 : Value sourceTheory.sig := .app "select" [m44, m64] (by decide)
private def m66 : Value sourceTheory.sig := .app "h" [m65] (by decide)
private def m67 : Value sourceTheory.sig := .app "senc" [m63, m66] (by decide)
private def m68 : Value sourceTheory.sig := .pub "ai"
private def m69 : Value sourceTheory.sig := .app "select" [m44, m68] (by decide)
private def m70 : Value sourceTheory.sig := .app "h" [m69] (by decide)
private def m71 : Value sourceTheory.sig := .app "hmac" [m63, m70] (by decide)
private def m72 : Value sourceTheory.sig := .app "pair" [m67, m71] (by decide)
private def m73 : Value sourceTheory.sig := .app "pair" [m5, m72] (by decide)
private def m74 : Value sourceTheory.sig := .app "pair" [m33, m73] (by decide)
private def m75 : Value sourceTheory.sig := .app "pair" [m32, m74] (by decide)
private def m76 : Value sourceTheory.sig := .app "pair" [m17, m75] (by decide)
private def m77 : Value sourceTheory.sig := .app "pair" [m2, m76] (by decide)
private def m78 : Value sourceTheory.sig := .pub "pr"
private def m79 : Value sourceTheory.sig := .app "select" [m44, m78] (by decide)
private def m80 : Value sourceTheory.sig := .app "h" [m79] (by decide)
private def m81 : Value sourceTheory.sig := .app "pair" [m80, m48] (by decide)
private def m82 : Value sourceTheory.sig := .app "prf" [m30, m81] (by decide)
private def m83 : Value sourceTheory.sig := .app "hmac" [m1, m82] (by decide)
private def m84 : Value sourceTheory.sig := .app "pair" [m9, m83] (by decide)
private def m85 : Value sourceTheory.sig := .app "pair" [m28, m84] (by decide)
private def m86 : Value sourceTheory.sig := .app "pair" [m36, m85] (by decide)
private def m87 : Value sourceTheory.sig := .app "h" [m86] (by decide)
private def m88 : Value sourceTheory.sig := .fresh 12
private def m89 : Value sourceTheory.sig := .app "pair" [m88, m58] (by decide)
private def m90 : Value sourceTheory.sig := .app "pair" [m87, m89] (by decide)
private def m91 : Value sourceTheory.sig := .app "pair" [m1, m90] (by decide)
private def m92 : Value sourceTheory.sig := .pub "er"
private def m93 : Value sourceTheory.sig := .app "select" [m44, m92] (by decide)
private def m94 : Value sourceTheory.sig := .app "h" [m93] (by decide)
private def m95 : Value sourceTheory.sig := .app "senc" [m91, m94] (by decide)
private def m96 : Value sourceTheory.sig := .pub "ar"
private def m97 : Value sourceTheory.sig := .app "select" [m44, m96] (by decide)
private def m98 : Value sourceTheory.sig := .app "h" [m97] (by decide)
private def m99 : Value sourceTheory.sig := .app "hmac" [m91, m98] (by decide)
private def m100 : Value sourceTheory.sig := .app "pair" [m95, m99] (by decide)
private def m101 : Value sourceTheory.sig := .app "pair" [m18, m100] (by decide)
private def m102 : Value sourceTheory.sig := .app "pair" [m33, m101] (by decide)
private def m103 : Value sourceTheory.sig := .app "pair" [m32, m102] (by decide)
private def m104 : Value sourceTheory.sig := .app "pair" [m17, m103] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m2, m104] (by decide)
private def m106 : Value sourceTheory.sig := .pub "d"
private def m107 : Value sourceTheory.sig := .app "select" [m44, m106] (by decide)
private def m108 : Value sourceTheory.sig := .app "h" [m107] (by decide)
private def m109 : Value sourceTheory.sig := .app "pair" [m108, m48] (by decide)
private def m110 : Value sourceTheory.sig := .app "prf" [m30, m109] (by decide)
private def m111 : Value sourceTheory.sig := .pub "CREATE_CHILD_REQUEST"
private def m112 : Value sourceTheory.sig := .pub "msg3"
private def m113 : Value sourceTheory.sig := .fresh 14
private def m114 : Value sourceTheory.sig := .fresh 13
private def m115 : Value sourceTheory.sig := .fresh 15
private def m116 : Value sourceTheory.sig := .app "exp" [m6, m115] (by decide)
private def m117 : Value sourceTheory.sig := .app "pair" [m114, m116] (by decide)
private def m118 : Value sourceTheory.sig := .app "pair" [m113, m117] (by decide)
private def m119 : Value sourceTheory.sig := .app "pair" [m111, m118] (by decide)
private def m120 : Value sourceTheory.sig := .app "senc" [m119, m66] (by decide)
private def m121 : Value sourceTheory.sig := .app "hmac" [m119, m70] (by decide)
private def m122 : Value sourceTheory.sig := .app "pair" [m120, m121] (by decide)
private def m123 : Value sourceTheory.sig := .app "pair" [m5, m122] (by decide)
private def m124 : Value sourceTheory.sig := .app "pair" [m112, m123] (by decide)
private def m125 : Value sourceTheory.sig := .app "pair" [m111, m124] (by decide)
private def m126 : Value sourceTheory.sig := .app "pair" [m17, m125] (by decide)
private def m127 : Value sourceTheory.sig := .app "pair" [m2, m126] (by decide)
private def m128 : Value sourceTheory.sig := .pub "CREATE_CHILD_RESPONSE"
private def m129 : Value sourceTheory.sig := .fresh 16
private def m130 : Value sourceTheory.sig := .fresh 17
private def m131 : Value sourceTheory.sig := .fresh 18
private def m132 : Value sourceTheory.sig := .app "exp" [m6, m131] (by decide)
private def m133 : Value sourceTheory.sig := .app "pair" [m130, m132] (by decide)
private def m134 : Value sourceTheory.sig := .app "pair" [m129, m133] (by decide)
private def m135 : Value sourceTheory.sig := .app "pair" [m128, m134] (by decide)
private def m136 : Value sourceTheory.sig := .app "senc" [m135, m94] (by decide)
private def m137 : Value sourceTheory.sig := .app "hmac" [m135, m98] (by decide)
private def m138 : Value sourceTheory.sig := .app "pair" [m136, m137] (by decide)
private def m139 : Value sourceTheory.sig := .app "pair" [m18, m138] (by decide)
private def m140 : Value sourceTheory.sig := .app "pair" [m112, m139] (by decide)
private def m141 : Value sourceTheory.sig := .app "pair" [m128, m140] (by decide)
private def m142 : Value sourceTheory.sig := .app "pair" [m17, m141] (by decide)
private def m143 : Value sourceTheory.sig := .app "pair" [m2, m142] (by decide)
private def m144 : Value sourceTheory.sig := .pub "Initiator"
private def m145 : Value sourceTheory.sig := .pub "Responder"
private def m146 : Value sourceTheory.sig := .app "exp" [m132, m115] (by decide)
private def m147 : Value sourceTheory.sig := .app "pair" [m114, m130] (by decide)
private def m148 : Value sourceTheory.sig := .app "pair" [m146, m147] (by decide)
private def m149 : Value sourceTheory.sig := .app "pair" [m110, m148] (by decide)
private def m150 : Value sourceTheory.sig := .app "exp" [m116, m131] (by decide)
private def m151 : Value sourceTheory.sig := .app "pair" [m150, m147] (by decide)
private def m152 : Value sourceTheory.sig := .app "pair" [m110, m151] (by decide)
private def m153 : Value sourceTheory.sig := .app "mult" [m115, m131] (by decide)
private def m154 : Value sourceTheory.sig := .app "exp" [m6, m153] (by decide)
private def m155 : Value sourceTheory.sig := .app "pair" [m154, m147] (by decide)
private def m156 : Value sourceTheory.sig := .app "pair" [m110, m155] (by decide)

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.powers (GroundAC.extend (RootReducer.pairing (by decide +kernel) (by decide +kernel))
    "mult" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered) (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    -- enrol_agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("ID", 0)],
      publicNames := [("A", "Initiator"), ("I", "Initiator"), ("R", "Responder")] },
    fresh sourceTheory 1,
    -- enrol_agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("ID", 1)],
      publicNames := [("A", "Responder"), ("I", "Initiator"), ("R", "Responder")] },
    fresh sourceTheory 2,
    -- generate_psk
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
      fresh := [("psk", 2)],
      messages := [("ID_init", m0), ("ID_resp", m1)],
      publicNames := [("I", "Initiator"), ("R", "Responder")] },
    fresh sourceTheory 3,
    fresh sourceTheory 4,
    -- generate_ppk
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
      fresh := [("id_ppk", 4), ("ppk", 3)],
      publicNames := [("I", "Initiator"), ("R", "Responder")] },
    fresh sourceTheory 5,
    fresh sourceTheory 6,
    fresh sourceTheory 7,
    -- IKE_SA_INIT_I
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
      fresh := [("SPI_init", 6), ("e_init", 7), ("n_init", 5)],
      publicNames := [("I", "Initiator"), ("R", "Responder")] },
    fresh sourceTheory 8,
    fresh sourceTheory 9,
    fresh sourceTheory 10,
    observe sourceTheory m16,
    send sourceTheory m16,
    -- IKE_SA_INIT_R
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
      fresh := [("SPI_resp", 9), ("e_resp", 10), ("n_resp", 8)],
      messages := [("KEi", m8), ("SPI_init", m2), ("n_init", m9)],
      publicNames := [("I", "Initiator"), ("R", "Responder")] },
    fresh sourceTheory 11,
    observe sourceTheory m28,
    send sourceTheory m28,
    -- IKE_AUTH_I
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
      fresh := [("SPIi2", 11)],
      messages := [("ID_init", m0), ("ID_resp", m1), ("KEr", m20), ("SPI_init", m2), ("SPI_resp", m17), ("e_init", m7), ("id_ppk", m29), ("msg1", m16), ("n_init", m9), ("n_resp", m21), ("ppk", m30), ("psk", m31)],
      publicNames := [("I", "Initiator"), ("R", "Responder")] },
    fresh sourceTheory 12,
    observe sourceTheory m77,
    send sourceTheory m77,
    -- IKE_AUTH_R
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
      fresh := [("SPIr2", 12)],
      messages := [("ID_init", m0), ("ID_resp", m1), ("S", m43), ("SKEYSEED", m40), ("SPI_init", m2), ("SPI_resp", m17), ("SPIi2", m56), ("id_ppk", m29), ("msg1", m16), ("msg2", m28), ("n_init", m9), ("n_resp", m21), ("ppk", m30), ("psk", m31)],
      publicNames := [("I", "Initiator"), ("R", "Responder")] },
    observe sourceTheory m105,
    send sourceTheory m105,
    -- IKE_AUTH_COMPLETE
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
      messages := [("ID_init", m0), ("ID_resp", m1), ("SK_ai", m70), ("SK_ar", m98), ("SK_d", m110), ("SK_ei", m66), ("SK_er", m94), ("SK_pi", m50), ("SK_pr", m82), ("SPI_init", m2), ("SPI_resp", m17), ("SPIi2", m56), ("SPIr2", m88), ("generatedKey", m44), ("id_ppk", m29), ("msg1", m16), ("msg2", m28), ("n_init", m9), ("n_resp", m21), ("ppk", m30), ("psk", m31)],
      publicNames := [("I", "Initiator"), ("R", "Responder")] },
    fresh sourceTheory 13,
    fresh sourceTheory 14,
    fresh sourceTheory 15,
    -- IKE_CREATE_CHILD_SA_INIT
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
      fresh := [("child_e_init", 15), ("child_ni", 13), ("child_spi_init", 14)],
      messages := [("SK_ai", m70), ("SK_ar", m98), ("SK_d", m110), ("SK_ei", m66), ("SK_er", m94), ("SK_pi", m50), ("SK_pr", m82), ("SPI_init", m2), ("SPI_resp", m17), ("generatedKey", m44)],
      publicNames := [("I", "Initiator"), ("R", "Responder")] },
    fresh sourceTheory 16,
    fresh sourceTheory 17,
    fresh sourceTheory 18,
    observe sourceTheory m127,
    send sourceTheory m127,
    -- IKE_CREATE_CHILD_SA_RESP
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
      fresh := [("child_e_resp", 18), ("child_nr", 17), ("child_spi_resp", 16)],
      messages := [("KEi", m116), ("SK_ai", m70), ("SK_ar", m98), ("SK_d", m110), ("SK_ei", m66), ("SK_er", m94), ("SK_pi", m50), ("SK_pr", m82), ("SPI_init", m2), ("SPI_resp", m17), ("child_ni", m114), ("child_spi_init", m113), ("generatedKey", m44)],
      publicNames := [("I", "Initiator"), ("R", "Responder")] },
    observe sourceTheory m143,
    send sourceTheory m143,
    -- IKE_CREATE_CHILD_SA_INIT_COMPLETE
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
      messages := [("KEr", m132), ("SK_ai", m70), ("SK_ar", m98), ("SK_d", m110), ("SK_ei", m66), ("SK_er", m94), ("SK_pi", m50), ("SK_pr", m82), ("SPI_init", m2), ("SPI_resp", m17), ("child_e_init", m115), ("child_ni", m114), ("child_nr", m130), ("child_spi_init", m113), ("child_spi_resp", m129), ("generatedKey", m44)],
      publicNames := [("I", "Initiator"), ("R", "Responder")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_CreateChildSAI {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CreateChildSAI" xs q) :
    (q = 43 ∧ xs = [cls m144.term, cls m145.term, cls m44.term, cls m113.term, cls m129.term, cls m149.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(43, [m144.term, m145.term, m44.term, m113.term, m129.term, m149.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_CreateChildSAR {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CreateChildSAR" xs q) :
    (q = 40 ∧ xs = [cls m144.term, cls m145.term, cls m44.term, cls m113.term, cls m129.term, cls m152.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(40, [m144.term, m145.term, m44.term, m113.term, m129.term, m152.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_IKE_SA_CompletedTightI {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "IKE_SA_CompletedTightI" xs q) :
    (q = 30 ∧ xs = [cls m2.term, cls m17.term, cls m9.term, cls m21.term, cls m144.term, cls m145.term, cls m44.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(30, [m2.term, m17.term, m9.term, m21.term, m144.term, m145.term, m44.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_IKE_SA_CompletedTightR {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "IKE_SA_CompletedTightR" xs q) :
    (q = 27 ∧ xs = [cls m2.term, cls m17.term, cls m9.term, cls m21.term, cls m144.term, cls m145.term, cls m44.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(27, [m2.term, m17.term, m9.term, m21.term, m144.term, m145.term, m44.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_UniqueID {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UniqueID" xs q) :
    (q = 2 ∧ xs = [cls m144.term, cls m0.term]) ∨
    (q = 4 ∧ xs = [cls m145.term, cls m1.term]) ∨
    (q = 9 ∧ xs = [cls m29.term, cls m30.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(2, [m144.term, m0.term]), (4, [m145.term, m1.term]), (9, [m29.term, m30.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

private theorem possibilities_UniquePSK {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UniquePSK" xs q) :
    (q = 6 ∧ xs = [cls m144.term, cls m145.term, cls m31.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(6, [m144.term, m145.term, m31.term])] at hr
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
  have apart0 : cls m0.term ≠ cls m1.term :=
    distinctFreeMessages m0.term m1.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls m0.term ≠ cls m30.term :=
    distinctFreeMessages m0.term m30.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart2 : cls m1.term ≠ cls m30.term :=
    distinctFreeMessages m1.term m30.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart3 : cls m29.term ≠ cls m144.term :=
    distinctFreeMessages m29.term m144.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart4 : cls m29.term ≠ cls m145.term :=
    distinctFreeMessages m29.term m145.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart5 : cls m144.term ≠ cls m145.term :=
    distinctFreeMessages m144.term m145.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
  have apart0 : cls m0.term ≠ cls m1.term :=
    distinctFreeMessages m0.term m1.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls m0.term ≠ cls m30.term :=
    distinctFreeMessages m0.term m30.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart2 : cls m1.term ≠ cls m30.term :=
    distinctFreeMessages m1.term m30.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart3 : cls m29.term ≠ cls m144.term :=
    distinctFreeMessages m29.term m144.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart4 : cls m29.term ≠ cls m145.term :=
    distinctFreeMessages m29.term m145.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart5 : cls m144.term ≠ cls m145.term :=
    distinctFreeMessages m144.term m145.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

theorem proof : IKEv2PSK_main.CreateChild_exists := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m2.term, m2.built, m17.term, m17.built, m113.term, m113.built, m129.term, m129.built, m9.term, m9.built, m21.term, m21.built, m144.term, m144.built, m145.term, m145.built, m44.term, m44.built, m156.term, m156.built, 27, 30, 40, 43,
    ⟨(hasAction_sound (i := 26) (rep := rep) («as» := witness) (name := "IKE_SA_CompletedTightR") (args := [m2.term, m17.term, m9.term, m21.term, m144.term, m145.term, m44.term]) (by decide +kernel)), ⟨(hasAction_sound (i := 29) (rep := rep) («as» := witness) (name := "IKE_SA_CompletedTightI") (args := [m2.term, m17.term, m9.term, m21.term, m144.term, m145.term, m44.term]) (by decide +kernel)), ⟨(by decide : (27 : Rat) < 30), ⟨(hasAction_sound (i := 39) (rep := rep) («as» := witness) (name := "CreateChildSAR") (args := [m144.term, m145.term, m44.term, m113.term, m129.term, m156.term]) (by decide +kernel)), ⟨(hasAction_sound (i := 42) (rep := rep) («as» := witness) (name := "CreateChildSAI") (args := [m144.term, m145.term, m44.term, m113.term, m129.term, m156.term]) (by decide +kernel)), ⟨(by decide : (30 : Rat) < 40), (by decide : (40 : Rat) < 43)⟩⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end IKEv2PSK_main.CreateChild_exists
