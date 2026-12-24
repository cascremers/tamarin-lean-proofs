import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.ReplaySetup
import TamarinDyLean.ProtocolProofs.GroundRows
import TamarinDyLean.ProtocolProofs.GroundFreshness
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.GroundSingle
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace UP_5G_Prose_authentication_protocol.HonestRun
open Tamarin.Semantics GroundExecution
open UP_5G_Prose_authentication_protocol

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := UP_5G_Prose_authentication_protocol.deep

private def m0 : Value sourceTheory.sig := .fresh 1
private def m1 : Value sourceTheory.sig := .app "pk" [m0] (by decide)
private def m2 : Value sourceTheory.sig := .fresh 6
private def m3 : Value sourceTheory.sig := .fresh 15
private def m4 : Value sourceTheory.sig := .app "pair" [m2, m3] (by decide)
private def m5 : Value sourceTheory.sig := .app "aenc" [m4, m1] (by decide)
private def m6 : Value sourceTheory.sig := .fresh 2
private def m7 : Value sourceTheory.sig := .app "pair" [m5, m6] (by decide)
private def m8 : Value sourceTheory.sig := .fresh 9
private def m9 : Value sourceTheory.sig := .fresh 10
private def m10 : Value sourceTheory.sig := .fresh 4
private def m11 : Value sourceTheory.sig := .fresh 17
private def m12 : Value sourceTheory.sig := .fresh 3
private def m13 : Value sourceTheory.sig := .app "pair" [m11, m12] (by decide)
private def m14 : Value sourceTheory.sig := .app "KDF" [m10, m13] (by decide)
private def m15 : Value sourceTheory.sig := .app "xor" [m14, m12] (by decide)
private def m16 : Value sourceTheory.sig := .fresh 12
private def m17 : Value sourceTheory.sig := .fresh 13
private def m18 : Value sourceTheory.sig := .fresh 16
private def m19 : Value sourceTheory.sig := .fresh 5
private def m20 : Value sourceTheory.sig := .app "pair" [m17, m18] (by decide)
private def m21 : Value sourceTheory.sig := .app "pair" [m16, m20] (by decide)
private def m22 : Value sourceTheory.sig := .app "pair" [m11, m21] (by decide)
private def m23 : Value sourceTheory.sig := .app "pair" [m15, m22] (by decide)
private def m24 : Value sourceTheory.sig := .app "pair" [m9, m23] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m8, m24] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m7, m25] (by decide)
private def m27 : Value sourceTheory.sig := .app "KDF" [m19, m26] (by decide)
private def m28 : Value sourceTheory.sig := .app "pair" [m18, m27] (by decide)
private def m29 : Value sourceTheory.sig := .app "pair" [m17, m28] (by decide)
private def m30 : Value sourceTheory.sig := .app "pair" [m16, m29] (by decide)
private def m31 : Value sourceTheory.sig := .app "pair" [m11, m30] (by decide)
private def m32 : Value sourceTheory.sig := .app "pair" [m15, m31] (by decide)
private def m33 : Value sourceTheory.sig := .app "pair" [m9, m32] (by decide)
private def m34 : Value sourceTheory.sig := .app "pair" [m8, m33] (by decide)
private def m35 : Value sourceTheory.sig := .app "pair" [m7, m34] (by decide)
private def m36 : Value sourceTheory.sig := .fresh 11
private def m37 : Value sourceTheory.sig := .fresh 0
private def m38 : Value sourceTheory.sig := .pub "relaykeyrequest"
private def m39 : Value sourceTheory.sig := .fresh 18
private def m40 : Value sourceTheory.sig := .fresh 19
private def m41 : Value sourceTheory.sig := .app "pair" [m11, m40] (by decide)
private def m42 : Value sourceTheory.sig := .app "pair" [m12, m41] (by decide)
private def m43 : Value sourceTheory.sig := .app "pair" [m7, m42] (by decide)
private def m44 : Value sourceTheory.sig := .app "pair" [m39, m43] (by decide)
private def m45 : Value sourceTheory.sig := .app "pair" [m38, m44] (by decide)
private def m46 : Value sourceTheory.sig := .pub "ProseAuthenticateRequest"
private def m47 : Value sourceTheory.sig := .app "pair" [m36, m40] (by decide)
private def m48 : Value sourceTheory.sig := .app "pair" [m11, m47] (by decide)
private def m49 : Value sourceTheory.sig := .app "pair" [m12, m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "pair" [m7, m49] (by decide)
private def m51 : Value sourceTheory.sig := .app "pair" [m46, m50] (by decide)
private def m52 : Value sourceTheory.sig := .pub "1"
private def m53 : Value sourceTheory.sig := .fresh 8
private def m54 : Value sourceTheory.sig := .app "union" [m53, m52] (by decide)
private def m55 : Value sourceTheory.sig := .fresh 22
private def m56 : Value sourceTheory.sig := .pub "ProseAuthenticateResponse"
private def m57 : Value sourceTheory.sig := .fresh 7
private def m58 : Value sourceTheory.sig := .fresh 21
private def m59 : Value sourceTheory.sig := .app "f3" [m57, m58] (by decide)
private def m60 : Value sourceTheory.sig := .app "f4" [m57, m58] (by decide)
private def m61 : Value sourceTheory.sig := .app "pair" [m59, m60] (by decide)
private def m62 : Value sourceTheory.sig := .app "pair" [m2, m6] (by decide)
private def m63 : Value sourceTheory.sig := .app "pair" [m58, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "KDF" [m61, m63] (by decide)
private def m65 : Value sourceTheory.sig := .fresh 23
private def m66 : Value sourceTheory.sig := .app "pair" [m11, m65] (by decide)
private def m67 : Value sourceTheory.sig := .app "pair" [m12, m66] (by decide)
private def m68 : Value sourceTheory.sig := .app "KDF" [m64, m67] (by decide)
private def m69 : Value sourceTheory.sig := .app "f5" [m57, m58] (by decide)
private def m70 : Value sourceTheory.sig := .app "union" [m52, m52] (by decide)
private def m71 : Value sourceTheory.sig := .app "union" [m53, m70] (by decide)
private def m72 : Value sourceTheory.sig := .app "xor" [m69, m71] (by decide)
private def m73 : Value sourceTheory.sig := .app "pair" [m71, m58] (by decide)
private def m74 : Value sourceTheory.sig := .app "f1" [m57, m73] (by decide)
private def m75 : Value sourceTheory.sig := .app "pair" [m72, m74] (by decide)
private def m76 : Value sourceTheory.sig := .pub "GPI_confidentiality"
private def m77 : Value sourceTheory.sig := .app "pair" [m2, m76] (by decide)
private def m78 : Value sourceTheory.sig := .app "pair" [m58, m77] (by decide)
private def m79 : Value sourceTheory.sig := .app "KDF" [m61, m78] (by decide)
private def m80 : Value sourceTheory.sig := .app "senc" [m55, m79] (by decide)
private def m81 : Value sourceTheory.sig := .pub "GPI_integrity"
private def m82 : Value sourceTheory.sig := .app "pair" [m2, m81] (by decide)
private def m83 : Value sourceTheory.sig := .app "pair" [m58, m82] (by decide)
private def m84 : Value sourceTheory.sig := .app "KDF" [m61, m83] (by decide)
private def m85 : Value sourceTheory.sig := .app "pair" [m75, m80] (by decide)
private def m86 : Value sourceTheory.sig := .app "pair" [m58, m85] (by decide)
private def m87 : Value sourceTheory.sig := .app "Int" [m84, m86] (by decide)
private def m88 : Value sourceTheory.sig := .app "pair" [m80, m87] (by decide)
private def m89 : Value sourceTheory.sig := .app "pair" [m75, m88] (by decide)
private def m90 : Value sourceTheory.sig := .app "pair" [m58, m89] (by decide)
private def m91 : Value sourceTheory.sig := .app "pair" [m55, m90] (by decide)
private def m92 : Value sourceTheory.sig := .app "pair" [m65, m91] (by decide)
private def m93 : Value sourceTheory.sig := .app "pair" [m68, m92] (by decide)
private def m94 : Value sourceTheory.sig := .app "pair" [m56, m93] (by decide)
private def m95 : Value sourceTheory.sig := .pub "relay_auth_request"
private def m96 : Value sourceTheory.sig := .app "pair" [m95, m93] (by decide)
private def m97 : Value sourceTheory.sig := .pub "DSMCommand"
private def m98 : Value sourceTheory.sig := .fresh 24
private def m99 : Value sourceTheory.sig := .app "KDF" [m68, m66] (by decide)
private def m100 : Value sourceTheory.sig := .pub "0x01"
private def m101 : Value sourceTheory.sig := .pub "integrity_algorithm"
private def m102 : Value sourceTheory.sig := .app "pair" [m100, m101] (by decide)
private def m103 : Value sourceTheory.sig := .app "KDF" [m99, m102] (by decide)
private def m104 : Value sourceTheory.sig := .app "pair" [m98, m90] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m16, m104] (by decide)
private def m106 : Value sourceTheory.sig := .app "pair" [m65, m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "pair" [m40, m106] (by decide)
private def m108 : Value sourceTheory.sig := .app "pair" [m9, m107] (by decide)
private def m109 : Value sourceTheory.sig := .app "pair" [m17, m108] (by decide)
private def m110 : Value sourceTheory.sig := .app "KDF" [m103, m109] (by decide)
private def m111 : Value sourceTheory.sig := .app "pair" [m90, m110] (by decide)
private def m112 : Value sourceTheory.sig := .app "pair" [m98, m111] (by decide)
private def m113 : Value sourceTheory.sig := .app "pair" [m16, m112] (by decide)
private def m114 : Value sourceTheory.sig := .app "pair" [m17, m113] (by decide)
private def m115 : Value sourceTheory.sig := .app "pair" [m65, m114] (by decide)
private def m116 : Value sourceTheory.sig := .app "pair" [m40, m115] (by decide)
private def m117 : Value sourceTheory.sig := .app "pair" [m9, m116] (by decide)
private def m118 : Value sourceTheory.sig := .app "pair" [m97, m117] (by decide)
private def m119 : Value sourceTheory.sig := .pub "DSMComplete"
private def m120 : Value sourceTheory.sig := .app "pair" [m98, m18] (by decide)
private def m121 : Value sourceTheory.sig := .fresh 14
private def m122 : Value sourceTheory.sig := .app "pair" [m121, m120] (by decide)
private def m123 : Value sourceTheory.sig := .app "Int" [m103, m122] (by decide)
private def m124 : Value sourceTheory.sig := .app "pair" [m121, m123] (by decide)
private def m125 : Value sourceTheory.sig := .pub "0x00"
private def m126 : Value sourceTheory.sig := .pub "confidential_algorithm"
private def m127 : Value sourceTheory.sig := .app "pair" [m125, m126] (by decide)
private def m128 : Value sourceTheory.sig := .app "KDF" [m99, m127] (by decide)
private def m129 : Value sourceTheory.sig := .app "senc" [m124, m128] (by decide)
private def m130 : Value sourceTheory.sig := .app "pair" [m120, m129] (by decide)
private def m131 : Value sourceTheory.sig := .app "pair" [m119, m130] (by decide)
private def m132 : Value sourceTheory.sig := .pub "ProSe_access_success"
private def m133 : Value sourceTheory.sig := .pub "DCA"
private def m134 : Value sourceTheory.sig := .app "pair" [m9, m120] (by decide)
private def m135 : Value sourceTheory.sig := .app "Int" [m103, m134] (by decide)
private def m136 : Value sourceTheory.sig := .app "pair" [m9, m135] (by decide)
private def m137 : Value sourceTheory.sig := .app "senc" [m136, m128] (by decide)
private def m138 : Value sourceTheory.sig := .app "pair" [m120, m137] (by decide)
private def m139 : Value sourceTheory.sig := .app "pair" [m133, m138] (by decide)

private def rep : Representatives sourceTheory.sig.equations :=
  (GroundAC.extend (GroundAC.extend (RootReducer.pairing (by decide +kernel) (by decide +kernel))
    "union" (by decide +kernel) (by decide +kernel) 24 GroundAC.ordered)
    "xor" (by decide +kernel) (by decide +kernel) 24 GroundAC.ordered).representatives

def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    -- init_PKMF_relay
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
      fresh := [("idPKMF", 0)] },
    fresh sourceTheory 1,
    fresh sourceTheory 2,
    -- init_homeNet
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
      fresh := [("idHN", 2), ("sk_HN", 1)] },
    fresh sourceTheory 3,
    fresh sourceTheory 4,
    fresh sourceTheory 5,
    -- add_RSC
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
      fresh := [("DUCK", 4), ("DUIK", 5), ("RSC", 3)] },
    fresh sourceTheory 6,
    fresh sourceTheory 7,
    fresh sourceTheory 8,
    fresh sourceTheory 9,
    -- add_subscription
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
      fresh := [("User_info_remote", 9), ("idHN", 2), ("k", 7), ("sk_HN", 1), ("sqn_root", 8), ("supi", 6)] },
    fresh sourceTheory 10,
    fresh sourceTheory 11,
    -- init_Relay
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
      fresh := [("User_info_relay", 10), ("idPKMF", 0), ("supi_relay", 11)] },
    fresh sourceTheory 12,
    fresh sourceTheory 13,
    fresh sourceTheory 14,
    fresh sourceTheory 15,
    fresh sourceTheory 16,
    fresh sourceTheory 17,
    -- ue_send_DCR_step1
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
      fresh := [("CP_Se_Po", 13), ("DUCK", 4), ("DUIK", 5), ("MSB_KsessID", 16), ("Nonce1", 17), ("R", 15), ("RSC", 3), ("SeCap", 12), ("UP_Se_Po", 14), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("idPKMF", 0), ("k", 7), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("pk_HN", m1)] },
    fresh sourceTheory 18,
    fresh sourceTheory 19,
    observe sourceTheory m35,
    send sourceTheory m35,
    -- relay_send_relaykeyrequest_step2
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
      fresh := [("CP_Se_Po", 13), ("DUCK", 4), ("DUIK", 5), ("MSB_KsessID", 16), ("PLMNID", 19), ("R", 15), ("RSC", 3), ("SeCap", 12), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("idPKMF", 0), ("supi", 6), ("supi_relay", 11), ("transactionid", 18)],
      messages := [("Nonce1", m11), ("pk_HN", m1)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m36), ("B", m37), ("m", m45)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m36), ("B", m37), ("m", m45)] },
    fresh sourceTheory 20,
    -- PKMF_receive_relaykeyrequest_step3
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
      fresh := [("PLMNID", 19), ("R", 15), ("User_info_relay", 10), ("cid", 20), ("idPKMF", 0), ("supi", 6)],
      messages := [("Nonce1", m11), ("RSC", m12), ("idHN", m6), ("pk_HN", m1), ("supi_relay", m36), ("transactionid", m39)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 20)],
      messages := [("A", m37), ("B", m6), ("m", m51)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 20)],
      messages := [("A", m37), ("B", m6), ("m", m51)] },
    fresh sourceTheory 21,
    fresh sourceTheory 22,
    fresh sourceTheory 23,
    publicName sourceTheory "1",
    send sourceTheory m52,
    -- HN_receive_Nausf_UE_PAR_step4
    GroundBindings.protocolStep sourceTheory 21 (by decide) {
      fresh := [("Nonce2", 23), ("PLMNID", 19), ("R", 15), ("RAND", 21), ("RSC", 3), ("User_info_relay", 10), ("User_info_remote", 9), ("cid", 20), ("idHN", 2), ("k", 7), ("sk_HN", 1), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("Nonce1", m11), ("SqnHN", m54), ("UP_PRUKID", m55), ("count", m52), ("idPKMF", m37)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 20)],
      messages := [("A", m6), ("B", m37), ("m", m94)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 20)],
      messages := [("A", m6), ("B", m37), ("m", m94)] },
    -- PKMF_receive_Nausf_UE_PAResponse_step5
    GroundBindings.protocolStep sourceTheory 22 (by decide) {
      fresh := [("Nonce2", 23), ("PLMNID", 19), ("cid", 20), ("idPKMF", 0), ("supi", 6)],
      messages := [("AUTN", m75), ("GPI_MAC", m87), ("K_NRp", m68), ("Nonce1", m11), ("P_TID", m80), ("RAND", m58), ("RSC", m12), ("UP_PRUKID", m55), ("User_info_relay", m9), ("idHN", m6), ("suci", m7), ("supi_relay", m36), ("transactionid", m39)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m37), ("B", m36), ("m", m96)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m37), ("B", m36), ("m", m96)] },
    fresh sourceTheory 24,
    -- relay_receive_relay_auth_request_step6
    GroundBindings.protocolStep sourceTheory 23 (by decide) {
      fresh := [("CP_Se_Po", 13), ("LSB_KsessID", 24), ("MSB_KsessID", 16), ("Nonce2", 23), ("PLMNID", 19), ("RSC", 3), ("SeCap", 12), ("User_info_relay", 10), ("idPKMF", 0), ("supi", 6), ("supi_relay", 11), ("transactionid", 18)],
      messages := [("AUTN", m75), ("GPI_MAC", m87), ("K_NRp", m68), ("Nonce1", m11), ("P_TID", m80), ("RAND", m58), ("UP_PRUKID", m55), ("idHN", m6), ("suci", m7)] },
    observe sourceTheory m118,
    send sourceTheory m118,
    -- ue_receive_DSMCommand_step7a
    GroundBindings.protocolStep sourceTheory 24 (by decide) {
      fresh := [("CP_Se_Po", 13), ("DUCK", 4), ("DUIK", 5), ("LSB_KsessID", 24), ("MSB_KsessID", 16), ("Nonce2", 23), ("PLMNID", 19), ("RSC", 3), ("SeCap", 12), ("UP_Se_Po", 14), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("k", 7), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("Nonce1", m11), ("RAND", m58), ("SqnUE", m54), ("UP_PRUKID", m55), ("count", m52), ("dif", m52), ("idPKMF", m37)] },
    observe sourceTheory m131,
    send sourceTheory m131,
    -- relay_receive_DSMComplete_step8a
    GroundBindings.protocolStep sourceTheory 25 (by decide) {
      fresh := [("CP_Se_Po", 13), ("MSB_KsessID", 16), ("Nonce2", 23), ("PLMNID", 19), ("RSC", 3), ("SeCap", 12), ("UP_Se_Po", 14), ("User_info_relay", 10), ("idPKMF", 0), ("supi", 6), ("supi_relay", 11), ("transactionid", 18)],
      messages := [("K_NRp", m68), ("K_relay_enc", m128), ("K_relay_int", m103), ("K_relay_sess", m99), ("KsessID", m120), ("Nonce1", m11), ("RAND", m58), ("UP_PRUKID", m55), ("idHN", m6), ("suci", m7)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m36), ("B", m37), ("m", m132)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m36), ("B", m37), ("m", m132)] },
    observe sourceTheory m139,
    send sourceTheory m139,
    -- ue_receive_DCA_step9
    GroundBindings.protocolStep sourceTheory 26 (by decide) {
      fresh := [("CP_Se_Po", 13), ("DUCK", 4), ("DUIK", 5), ("MSB_KsessID", 16), ("Nonce1", 17), ("Nonce2", 23), ("PLMNID", 19), ("RSC", 3), ("SeCap", 12), ("UP_Se_Po", 14), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("k", 7), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("K_NRp", m68), ("K_relay_enc", m128), ("K_relay_int", m103), ("K_relay_sess", m99), ("KsessID", m120), ("UP_PRUK", m64), ("UP_PRUKID", m55), ("idPKMF", m37)] },
    -- PKMF_receive_access_success_step10
    GroundBindings.protocolStep sourceTheory 27 (by decide) {
      fresh := [("PLMNID", 19), ("cid", 20), ("idPKMF", 0), ("supi", 6)],
      messages := [("Nonce1", m11), ("RAND", m58), ("RSC", m12), ("User_info_relay", m9), ("idHN", m6), ("suci", m7), ("supi_relay", m36), ("transactionid", m39)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 20)],
      messages := [("A", m37), ("B", m6), ("m", m132)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 20)],
      messages := [("A", m37), ("B", m6), ("m", m132)] },
    -- HN_receive_access__success_step11
    GroundBindings.protocolStep sourceTheory 28 (by decide) {
      fresh := [("PLMNID", 19), ("RAND", 21), ("RSC", 3), ("User_info_relay", 10), ("cid", 20), ("idHN", 2), ("k", 7), ("sk_HN", 1), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("Nonce1", m11), ("SqnNext", m71), ("UP_PRUK", m64), ("UP_PRUKID", m55), ("idPKMF", m37), ("suci", m7)] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

theorem possibilities_CreateRelay {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CreateRelay" xs q) :
    (q = 17 ∧ xs = [cls m36.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(17, [m36.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_HN_End {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "HN_End" xs q) :
    (q = 63 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(63, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_HomeNet {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "HomeNet" xs q) :
    (q = 5 ∧ xs = [cls m6.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(5, [m6.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_PKMF_relay {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "PKMF_relay" xs q) :
    (q = 2 ∧ xs = [cls m37.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(2, [m37.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Remote_EndConf {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Remote_EndConf" xs q) :
    (q = 59 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(59, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Start_HN_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_HN_Session" xs q) :
    (q = 41 ∧ xs = [cls m6.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(41, [m6.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Start_PKMF_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_PKMF_Session" xs q) :
    (q = 33 ∧ xs = [cls m37.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(33, [m37.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Start_UE_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_UE_Session" xs q) :
    (q = 24 ∧ xs = [cls m2.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(24, [m2.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Start_relay_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_relay_Session" xs q) :
    (q = 29 ∧ xs = [cls m36.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(29, [m36.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Subscribe {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Subscribe" xs q) :
    (q = 14 ∧ xs = [cls m2.term, cls m6.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(14, [m2.term, m6.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem law_subscribe_once : Models sourceTheory.sig (actionsTrace witness) UP_5G_Prose_authentication_protocol.subscribe_once.deep := by
  intro θ _
  change (∀ (msg_HN1 : Message), InDomain sourceTheory.sig .msg msg_HN1 → (∀ (msg_HN2 : Message), InDomain sourceTheory.sig .msg msg_HN2 → (∀ (msg_supi : Message), InDomain sourceTheory.sig .msg msg_supi → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Subscribe" [cls msg_supi, cls msg_HN1] time_i) ∧ (observed "Subscribe" [cls msg_supi, cls msg_HN2] time_j)) → ((time_i = time_j) ∧ (EqE sourceTheory.sig.equations msg_HN1 msg_HN2))))))))
  intro msg_HN1 _ msg_HN2 _ msg_supi _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_Subscribe h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Subscribe h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_greater_or_equal_than : Models sourceTheory.sig (actionsTrace witness) UP_5G_Prose_authentication_protocol.greater_or_equal_than.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Greater_Or_Equal_Than" [cls msg_x, cls msg_y] time_i) → (¬ (∃ (msg_z : Message), InDomain sourceTheory.sig .msg msg_z ∧ (EqE sourceTheory.sig.equations (.app "union" [msg_x, msg_z]) msg_y)))))))
  intro msg_x _ msg_y _ time_i
  rintro h0
  rintro ⟨msg_z, _, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨isTraceWith_distinctFresh (rep := rep) («as» := witness) (by decide +kernel) (by decide +kernel) (fun h => TamarinDyLean.fresh_cls_inj (TamarinDyLean.SigOK.of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1) h), ?_⟩
  intro r hr
  change r ∈ [UP_5G_Prose_authentication_protocol.subscribe_once.deep, UP_5G_Prose_authentication_protocol.greater_or_equal_than.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact law_subscribe_once
  · exact law_greater_or_equal_than

end UP_5G_Prose_authentication_protocol.HonestRun
