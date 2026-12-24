import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.ReplaySetup
import TamarinDyLean.ProtocolProofs.GroundRows
import TamarinDyLean.ProtocolProofs.GroundFreshness
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.GroundSingle
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace CP_5G_Prose_authentication_protocol.HonestRun
open Tamarin.Semantics GroundExecution
open CP_5G_Prose_authentication_protocol

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := CP_5G_Prose_authentication_protocol.deep

private def m0 : Value sourceTheory.sig := .pub "5G"
private def m1 : Value sourceTheory.sig := .fresh 0
private def m2 : Value sourceTheory.sig := .app "pair" [m0, m1] (by decide)
private def m3 : Value sourceTheory.sig := .fresh 1
private def m4 : Value sourceTheory.sig := .app "pk" [m3] (by decide)
private def m5 : Value sourceTheory.sig := .fresh 6
private def m6 : Value sourceTheory.sig := .fresh 15
private def m7 : Value sourceTheory.sig := .app "pair" [m5, m6] (by decide)
private def m8 : Value sourceTheory.sig := .app "aenc" [m7, m4] (by decide)
private def m9 : Value sourceTheory.sig := .fresh 2
private def m10 : Value sourceTheory.sig := .app "pair" [m8, m9] (by decide)
private def m11 : Value sourceTheory.sig := .fresh 9
private def m12 : Value sourceTheory.sig := .fresh 10
private def m13 : Value sourceTheory.sig := .fresh 4
private def m14 : Value sourceTheory.sig := .fresh 17
private def m15 : Value sourceTheory.sig := .fresh 3
private def m16 : Value sourceTheory.sig := .app "pair" [m14, m15] (by decide)
private def m17 : Value sourceTheory.sig := .app "KDF" [m13, m16] (by decide)
private def m18 : Value sourceTheory.sig := .app "xor" [m17, m15] (by decide)
private def m19 : Value sourceTheory.sig := .fresh 12
private def m20 : Value sourceTheory.sig := .fresh 13
private def m21 : Value sourceTheory.sig := .fresh 16
private def m22 : Value sourceTheory.sig := .fresh 5
private def m23 : Value sourceTheory.sig := .app "pair" [m20, m21] (by decide)
private def m24 : Value sourceTheory.sig := .app "pair" [m19, m23] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m14, m24] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m18, m25] (by decide)
private def m27 : Value sourceTheory.sig := .app "pair" [m12, m26] (by decide)
private def m28 : Value sourceTheory.sig := .app "pair" [m11, m27] (by decide)
private def m29 : Value sourceTheory.sig := .app "pair" [m10, m28] (by decide)
private def m30 : Value sourceTheory.sig := .app "KDF" [m22, m29] (by decide)
private def m31 : Value sourceTheory.sig := .app "pair" [m21, m30] (by decide)
private def m32 : Value sourceTheory.sig := .app "pair" [m20, m31] (by decide)
private def m33 : Value sourceTheory.sig := .app "pair" [m19, m32] (by decide)
private def m34 : Value sourceTheory.sig := .app "pair" [m14, m33] (by decide)
private def m35 : Value sourceTheory.sig := .app "pair" [m18, m34] (by decide)
private def m36 : Value sourceTheory.sig := .app "pair" [m12, m35] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m11, m36] (by decide)
private def m38 : Value sourceTheory.sig := .app "pair" [m10, m37] (by decide)
private def m39 : Value sourceTheory.sig := .fresh 11
private def m40 : Value sourceTheory.sig := .pub "relaykeyrequest"
private def m41 : Value sourceTheory.sig := .fresh 18
private def m42 : Value sourceTheory.sig := .app "pair" [m15, m14] (by decide)
private def m43 : Value sourceTheory.sig := .app "pair" [m10, m42] (by decide)
private def m44 : Value sourceTheory.sig := .app "pair" [m41, m43] (by decide)
private def m45 : Value sourceTheory.sig := .app "pair" [m40, m44] (by decide)
private def m46 : Value sourceTheory.sig := .pub "ProseAuthenticateRequest"
private def m47 : Value sourceTheory.sig := .app "pair" [m2, m39] (by decide)
private def m48 : Value sourceTheory.sig := .app "pair" [m14, m47] (by decide)
private def m49 : Value sourceTheory.sig := .app "pair" [m15, m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "pair" [m10, m49] (by decide)
private def m51 : Value sourceTheory.sig := .app "pair" [m46, m50] (by decide)
private def m52 : Value sourceTheory.sig := .pub "1"
private def m53 : Value sourceTheory.sig := .fresh 8
private def m54 : Value sourceTheory.sig := .app "union" [m53, m52] (by decide)
private def m55 : Value sourceTheory.sig := .pub "ProseAuthenticateResponse"
private def m56 : Value sourceTheory.sig := .fresh 20
private def m57 : Value sourceTheory.sig := .fresh 7
private def m58 : Value sourceTheory.sig := .app "f5" [m57, m56] (by decide)
private def m59 : Value sourceTheory.sig := .app "union" [m52, m52] (by decide)
private def m60 : Value sourceTheory.sig := .app "union" [m53, m59] (by decide)
private def m61 : Value sourceTheory.sig := .app "xor" [m58, m60] (by decide)
private def m62 : Value sourceTheory.sig := .app "pair" [m60, m56] (by decide)
private def m63 : Value sourceTheory.sig := .app "f1" [m57, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "pair" [m61, m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "f3" [m57, m56] (by decide)
private def m66 : Value sourceTheory.sig := .app "f4" [m57, m56] (by decide)
private def m67 : Value sourceTheory.sig := .app "pair" [m65, m66] (by decide)
private def m68 : Value sourceTheory.sig := .app "pair" [m2, m61] (by decide)
private def m69 : Value sourceTheory.sig := .app "KDF" [m67, m68] (by decide)
private def m70 : Value sourceTheory.sig := .pub "EAPAKA"
private def m71 : Value sourceTheory.sig := .pub "K_aut"
private def m72 : Value sourceTheory.sig := .app "pair" [m5, m71] (by decide)
private def m73 : Value sourceTheory.sig := .app "pair" [m70, m72] (by decide)
private def m74 : Value sourceTheory.sig := .app "KDF" [m69, m73] (by decide)
private def m75 : Value sourceTheory.sig := .app "pair" [m2, m14] (by decide)
private def m76 : Value sourceTheory.sig := .app "pair" [m64, m75] (by decide)
private def m77 : Value sourceTheory.sig := .app "pair" [m56, m76] (by decide)
private def m78 : Value sourceTheory.sig := .app "KDF" [m74, m77] (by decide)
private def m79 : Value sourceTheory.sig := .app "pair" [m2, m78] (by decide)
private def m80 : Value sourceTheory.sig := .app "pair" [m64, m79] (by decide)
private def m81 : Value sourceTheory.sig := .app "pair" [m56, m80] (by decide)
private def m82 : Value sourceTheory.sig := .app "pair" [m55, m81] (by decide)
private def m83 : Value sourceTheory.sig := .pub "relay_auth_request"
private def m84 : Value sourceTheory.sig := .app "pair" [m41, m81] (by decide)
private def m85 : Value sourceTheory.sig := .app "pair" [m83, m84] (by decide)
private def m86 : Value sourceTheory.sig := .app "f2" [m57, m56] (by decide)
private def m87 : Value sourceTheory.sig := .app "KDF" [m74, m86] (by decide)
private def m88 : Value sourceTheory.sig := .app "pair" [m86, m87] (by decide)
private def m89 : Value sourceTheory.sig := .pub "relayauthresponse"
private def m90 : Value sourceTheory.sig := .app "pair" [m89, m88] (by decide)
private def m91 : Value sourceTheory.sig := .pub "ProseAuthenticateRequest2"
private def m92 : Value sourceTheory.sig := .app "pair" [m91, m88] (by decide)
private def m93 : Value sourceTheory.sig := .pub "ProseAuthenticateResponse2"
private def m94 : Value sourceTheory.sig := .pub "K_ausf"
private def m95 : Value sourceTheory.sig := .app "pair" [m5, m94] (by decide)
private def m96 : Value sourceTheory.sig := .app "pair" [m70, m95] (by decide)
private def m97 : Value sourceTheory.sig := .app "KDF" [m69, m96] (by decide)
private def m98 : Value sourceTheory.sig := .pub "CP_PRUKID"
private def m99 : Value sourceTheory.sig := .app "pair" [m15, m5] (by decide)
private def m100 : Value sourceTheory.sig := .app "pair" [m98, m99] (by decide)
private def m101 : Value sourceTheory.sig := .app "KDF" [m97, m100] (by decide)
private def m102 : Value sourceTheory.sig := .app "pair" [m5, m15] (by decide)
private def m103 : Value sourceTheory.sig := .app "KDF" [m97, m102] (by decide)
private def m104 : Value sourceTheory.sig := .fresh 21
private def m105 : Value sourceTheory.sig := .app "pair" [m14, m104] (by decide)
private def m106 : Value sourceTheory.sig := .app "KDF" [m103, m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "pair" [m106, m104] (by decide)
private def m108 : Value sourceTheory.sig := .app "pair" [m101, m107] (by decide)
private def m109 : Value sourceTheory.sig := .app "pair" [m93, m108] (by decide)
private def m110 : Value sourceTheory.sig := .pub "relaykeyresponse"
private def m111 : Value sourceTheory.sig := .app "pair" [m110, m108] (by decide)
private def m112 : Value sourceTheory.sig := .pub "DSMCommand"
private def m113 : Value sourceTheory.sig := .fresh 22
private def m114 : Value sourceTheory.sig := .app "KDF" [m106, m105] (by decide)
private def m115 : Value sourceTheory.sig := .pub "0x01"
private def m116 : Value sourceTheory.sig := .pub "integrity_algorithm"
private def m117 : Value sourceTheory.sig := .app "pair" [m115, m116] (by decide)
private def m118 : Value sourceTheory.sig := .app "KDF" [m114, m117] (by decide)
private def m119 : Value sourceTheory.sig := .app "pair" [m12, m113] (by decide)
private def m120 : Value sourceTheory.sig := .app "pair" [m19, m119] (by decide)
private def m121 : Value sourceTheory.sig := .app "pair" [m104, m120] (by decide)
private def m122 : Value sourceTheory.sig := .app "pair" [m20, m121] (by decide)
private def m123 : Value sourceTheory.sig := .app "KDF" [m118, m122] (by decide)
private def m124 : Value sourceTheory.sig := .app "pair" [m113, m123] (by decide)
private def m125 : Value sourceTheory.sig := .app "pair" [m12, m124] (by decide)
private def m126 : Value sourceTheory.sig := .app "pair" [m19, m125] (by decide)
private def m127 : Value sourceTheory.sig := .app "pair" [m20, m126] (by decide)
private def m128 : Value sourceTheory.sig := .app "pair" [m104, m127] (by decide)
private def m129 : Value sourceTheory.sig := .app "pair" [m112, m128] (by decide)
private def m130 : Value sourceTheory.sig := .pub "DSMComplete"
private def m131 : Value sourceTheory.sig := .app "pair" [m113, m21] (by decide)
private def m132 : Value sourceTheory.sig := .fresh 14
private def m133 : Value sourceTheory.sig := .app "pair" [m132, m131] (by decide)
private def m134 : Value sourceTheory.sig := .app "Int" [m118, m133] (by decide)
private def m135 : Value sourceTheory.sig := .app "pair" [m132, m134] (by decide)
private def m136 : Value sourceTheory.sig := .pub "0x00"
private def m137 : Value sourceTheory.sig := .pub "confidential_algorithm"
private def m138 : Value sourceTheory.sig := .app "pair" [m136, m137] (by decide)
private def m139 : Value sourceTheory.sig := .app "KDF" [m114, m138] (by decide)
private def m140 : Value sourceTheory.sig := .app "senc" [m135, m139] (by decide)
private def m141 : Value sourceTheory.sig := .app "pair" [m131, m140] (by decide)
private def m142 : Value sourceTheory.sig := .app "pair" [m130, m141] (by decide)
private def m143 : Value sourceTheory.sig := .pub "ProSe_access_success"
private def m144 : Value sourceTheory.sig := .pub "DCA"
private def m145 : Value sourceTheory.sig := .app "pair" [m12, m131] (by decide)
private def m146 : Value sourceTheory.sig := .app "Int" [m118, m145] (by decide)
private def m147 : Value sourceTheory.sig := .app "pair" [m12, m146] (by decide)
private def m148 : Value sourceTheory.sig := .app "senc" [m147, m139] (by decide)
private def m149 : Value sourceTheory.sig := .app "pair" [m131, m148] (by decide)
private def m150 : Value sourceTheory.sig := .app "pair" [m144, m149] (by decide)

private def rep : Representatives sourceTheory.sig.equations :=
  (GroundAC.extend (GroundAC.extend (RootReducer.pairing (by decide +kernel) (by decide +kernel))
    "union" (by decide +kernel) (by decide +kernel) 24 GroundAC.ordered)
    "xor" (by decide +kernel) (by decide +kernel) 24 GroundAC.ordered).representatives

def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    -- init_servNet
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
      fresh := [("idSN", 0)] },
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
      fresh := [("User_info_relay", 10), ("idSN", 0), ("supi_relay", 11)],
      messages := [("SNID", m2)] },
    fresh sourceTheory 12,
    fresh sourceTheory 13,
    fresh sourceTheory 14,
    fresh sourceTheory 15,
    fresh sourceTheory 16,
    fresh sourceTheory 17,
    -- ue_send_DCR_step1
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
      fresh := [("CP_Se_Po", 13), ("DUCK", 4), ("DUIK", 5), ("MSB_KsessID", 16), ("Nonce1", 17), ("R", 15), ("RSC", 3), ("SeCap", 12), ("UP_Se_Po", 14), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("idSN", 0), ("k", 7), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("pk_HN", m4)] },
    fresh sourceTheory 18,
    observe sourceTheory m38,
    send sourceTheory m38,
    -- relay_send_relaykeyrequest_step2
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
      fresh := [("CP_Se_Po", 13), ("DUCK", 4), ("DUIK", 5), ("MSB_KsessID", 16), ("R", 15), ("RSC", 3), ("SeCap", 12), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("idSN", 0), ("supi", 6), ("supi_relay", 11), ("transactionid", 18)],
      messages := [("Nonce1", m14), ("pk_HN", m4)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m39), ("B", m1), ("m", m45)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m39), ("B", m1), ("m", m45)] },
    fresh sourceTheory 19,
    -- AMF_receive_relaykeyrequest_step3
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
      fresh := [("R", 15), ("cid", 19), ("idHN", 2), ("idSN", 0), ("supi", 6)],
      messages := [("Nonce1", m14), ("RSC", m15), ("SNID", m2), ("User_info_relay", m12), ("pk_HN", m4), ("supi_relay", m39), ("transactionid", m41)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 19)],
      messages := [("A", m1), ("B", m9), ("m", m51)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 19)],
      messages := [("A", m1), ("B", m9), ("m", m51)] },
    fresh sourceTheory 20,
    publicName sourceTheory "1",
    send sourceTheory m52,
    -- HN_receive_Nausf_UE_PAR_step4
    GroundBindings.protocolStep sourceTheory 21 (by decide) {
      fresh := [("R", 15), ("RAND", 20), ("RSC", 3), ("User_info_relay", 10), ("User_info_remote", 9), ("cid", 19), ("idHN", 2), ("k", 7), ("sk_HN", 1), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("Nonce1", m14), ("SqnHN", m54), ("count", m52), ("idSN", m1)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 19)],
      messages := [("A", m9), ("B", m1), ("m", m82)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 19)],
      messages := [("A", m9), ("B", m1), ("m", m82)] },
    -- AMF_receive_Nausf_UE_PAResponse_step5
    GroundBindings.protocolStep sourceTheory 22 (by decide) {
      fresh := [("cid", 19), ("idSN", 0), ("supi", 6)],
      messages := [("AT_MAC", m78), ("AUTN", m64), ("Nonce1", m14), ("RAND", m56), ("RSC", m15), ("SNID", m2), ("idHN", m9), ("supi_relay", m39), ("transactionid", m41)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m1), ("B", m39), ("m", m85)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m1), ("B", m39), ("m", m85)] },
    -- relay_receive_relay_auth_request_step6
    GroundBindings.protocolStep sourceTheory 23 (by decide) {
      fresh := [("CP_Se_Po", 13), ("MSB_KsessID", 16), ("RSC", 3), ("SeCap", 12), ("User_info_relay", 10), ("User_info_remote", 9), ("idSN", 0), ("supi", 6), ("supi_relay", 11), ("transactionid", 18)],
      messages := [("AT_MAC", m78), ("AUTN", m64), ("Nonce1", m14), ("RAND", m56), ("SNID", m2), ("idHN", m9)] },
    observe sourceTheory m81,
    send sourceTheory m81,
    -- ue_receive_EAPReq_freshness_success_send_EAPResp_step7a
    GroundBindings.protocolStep sourceTheory 24 (by decide) {
      fresh := [("CP_Se_Po", 13), ("DUCK", 4), ("DUIK", 5), ("MSB_KsessID", 16), ("Nonce1", 17), ("RSC", 3), ("SeCap", 12), ("UP_Se_Po", 14), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("k", 7), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("RAND", m56), ("SqnUE", m54), ("count", m52), ("dif", m52), ("idSN", m1)] },
    observe sourceTheory m88,
    send sourceTheory m88,
    -- relay_receive_EAPResp_step8a
    GroundBindings.protocolStep sourceTheory 26 (by decide) {
      fresh := [("CP_Se_Po", 13), ("MSB_KsessID", 16), ("RSC", 3), ("SeCap", 12), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("idSN", 0), ("supi", 6), ("supi_relay", 11), ("transactionid", 18)],
      messages := [("AT_MAC_UE", m87), ("Nonce1", m14), ("RAND", m56), ("XRES", m86)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m39), ("B", m1), ("m", m90)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m39), ("B", m1), ("m", m90)] },
    -- AMF_receive_relayauthResponse_step9a
    GroundBindings.protocolStep sourceTheory 28 (by decide) {
      fresh := [("cid", 19), ("idSN", 0), ("supi", 6)],
      messages := [("AT_MAC_UE", m87), ("Nonce1", m14), ("RAND", m56), ("RSC", m15), ("XRES", m86), ("idHN", m9), ("supi_relay", m39), ("transactionid", m41)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 19)],
      messages := [("A", m1), ("B", m9), ("m", m92)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 19)],
      messages := [("A", m1), ("B", m9), ("m", m92)] },
    fresh sourceTheory 21,
    -- HN_receive_Nausf_UE_PAR2_step10a
    GroundBindings.protocolStep sourceTheory 30 (by decide) {
      fresh := [("Nonce2", 21), ("RAND", 20), ("cid", 19), ("idHN", 2), ("k", 7), ("sk_HN", 1), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("Nonce1", m14), ("RSC", m15), ("SqnNext", m60), ("XRES", m86), ("idSN", m1)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 19)],
      messages := [("A", m9), ("B", m1), ("m", m109)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 19)],
      messages := [("A", m9), ("B", m1), ("m", m109)] },
    -- AMF_receive_Nausf_UE_PAResponse2_step11
    GroundBindings.protocolStep sourceTheory 31 (by decide) {
      fresh := [("Nonce2", 21), ("cid", 19), ("idSN", 0), ("supi", 6)],
      messages := [("CP_PRUKID", m101), ("K_NRprose", m106), ("Nonce1", m14), ("RAND", m56), ("RSC", m15), ("idHN", m9), ("supi_relay", m39), ("transactionid", m41)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m1), ("B", m39), ("m", m111)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m1), ("B", m39), ("m", m111)] },
    fresh sourceTheory 22,
    -- relay_receive_relaykeyresponse_step12
    GroundBindings.protocolStep sourceTheory 32 (by decide) {
      fresh := [("CP_Se_Po", 13), ("LSB_KsessID", 22), ("MSB_KsessID", 16), ("Nonce2", 21), ("RSC", 3), ("SeCap", 12), ("User_info_relay", 10), ("User_info_remote", 9), ("idSN", 0), ("supi", 6), ("supi_relay", 11), ("transactionid", 18)],
      messages := [("CP_PRUKID", m101), ("K_NRprose", m106), ("Nonce1", m14), ("RAND", m56), ("idHN", m9)] },
    observe sourceTheory m129,
    send sourceTheory m129,
    -- ue_receive_DSMCommand_step13
    GroundBindings.protocolStep sourceTheory 34 (by decide) {
      fresh := [("CP_Se_Po", 13), ("DUCK", 4), ("DUIK", 5), ("LSB_KsessID", 22), ("MSB_KsessID", 16), ("Nonce1", 17), ("Nonce2", 21), ("RSC", 3), ("SeCap", 12), ("UP_Se_Po", 14), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("k", 7), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("CP_PRUK", m103), ("CP_PRUKID", m101), ("idSN", m1)] },
    observe sourceTheory m142,
    send sourceTheory m142,
    -- relay_receive_DSMComplete_step14
    GroundBindings.protocolStep sourceTheory 35 (by decide) {
      fresh := [("CP_Se_Po", 13), ("MSB_KsessID", 16), ("Nonce2", 21), ("RSC", 3), ("SeCap", 12), ("UP_Se_Po", 14), ("User_info_relay", 10), ("User_info_remote", 9), ("idSN", 0), ("supi", 6), ("supi_relay", 11), ("transactionid", 18)],
      messages := [("CP_PRUKID", m101), ("K_NRprose", m106), ("K_relay_enc", m139), ("K_relay_int", m118), ("K_relay_sess", m114), ("KsessID", m131), ("Nonce1", m14), ("RAND", m56), ("idHN", m9)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m39), ("B", m1), ("m", m143)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m39), ("B", m1), ("m", m143)] },
    observe sourceTheory m150,
    send sourceTheory m150,
    -- ue_receive_DCA_step15
    GroundBindings.protocolStep sourceTheory 36 (by decide) {
      fresh := [("CP_Se_Po", 13), ("DUCK", 4), ("DUIK", 5), ("MSB_KsessID", 16), ("Nonce1", 17), ("RSC", 3), ("SeCap", 12), ("UP_Se_Po", 14), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("k", 7), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("CP_PRUK", m103), ("CP_PRUKID", m101), ("K_NRprose", m106), ("K_relay_enc", m139), ("K_relay_int", m118), ("K_relay_sess", m114), ("KsessID", m131), ("idSN", m1)] },
    -- AMF_receive_access_success_step16
    GroundBindings.protocolStep sourceTheory 37 (by decide) {
      fresh := [("Nonce2", 21), ("cid", 19), ("idSN", 0), ("supi", 6)],
      messages := [("CP_PRUKID", m101), ("K_NRprose", m106), ("Nonce1", m14), ("RAND", m56), ("RSC", m15), ("idHN", m9), ("supi_relay", m39), ("transactionid", m41)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 19)],
      messages := [("A", m1), ("B", m9), ("m", m143)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 19)],
      messages := [("A", m1), ("B", m9), ("m", m143)] },
    -- HN_receive_access__success_step17
    GroundBindings.protocolStep sourceTheory 38 (by decide) {
      fresh := [("RAND", 20), ("cid", 19), ("idHN", 2), ("k", 7), ("sk_HN", 1), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("CP_PRUK", m103), ("CP_PRUKID", m101), ("K_NRprose", m106), ("Nonce1", m14), ("RSC", m15), ("SqnNext", m60), ("XRES", m86), ("idSN", m1)] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

theorem possibilities_CreateRelay {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CreateRelay" xs q) :
    (q = 17 ∧ xs = [cls m39.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(17, [m39.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_HN_End {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "HN_End" xs q) :
    (q = 79 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(79, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_HomeNet {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "HomeNet" xs q) :
    (q = 5 ∧ xs = [cls m9.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(5, [m9.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Remote_EndConf {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Remote_EndConf" xs q) :
    (q = 75 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(75, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_ServNet {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ServNet" xs q) :
    (q = 2 ∧ xs = [cls m1.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(2, [m1.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Start_AMF_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_AMF_Session" xs q) :
    (q = 32 ∧ xs = [cls m1.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(32, [m1.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Start_HN_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_HN_Session" xs q) :
    (q = 38 ∧ xs = [cls m9.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(38, [m9.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Start_UE_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_UE_Session" xs q) :
    (q = 24 ∧ xs = [cls m5.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(24, [m5.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Start_relay_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_relay_Session" xs q) :
    (q = 28 ∧ xs = [cls m39.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(28, [m39.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Subscribe {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Subscribe" xs q) :
    (q = 14 ∧ xs = [cls m5.term, cls m9.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(14, [m5.term, m9.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem law_subscribe_once : Models sourceTheory.sig (actionsTrace witness) CP_5G_Prose_authentication_protocol.subscribe_once.deep := by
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

private theorem law_greater_or_equal_than : Models sourceTheory.sig (actionsTrace witness) CP_5G_Prose_authentication_protocol.greater_or_equal_than.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Greater_Or_Equal_Than" [cls msg_x, cls msg_y] time_i) → (¬ (∃ (msg_z : Message), InDomain sourceTheory.sig .msg msg_z ∧ (EqE sourceTheory.sig.equations (.app "union" [msg_x, msg_z]) msg_y)))))))
  intro msg_x _ msg_y _ time_i
  rintro h0
  rintro ⟨msg_z, _, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨isTraceWith_distinctFresh (rep := rep) («as» := witness) (by decide +kernel) (by decide +kernel) (fun h => TamarinDyLean.fresh_cls_inj (TamarinDyLean.SigOK.of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1) h), ?_⟩
  intro r hr
  change r ∈ [CP_5G_Prose_authentication_protocol.subscribe_once.deep, CP_5G_Prose_authentication_protocol.greater_or_equal_than.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact law_subscribe_once
  · exact law_greater_or_equal_than

end CP_5G_Prose_authentication_protocol.HonestRun
