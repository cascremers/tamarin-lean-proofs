import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.ReplaySetup
import TamarinDyLean.ProtocolProofs.UnionSize
import TamarinDyLean.ProtocolProofs.GroundRows
import TamarinDyLean.ProtocolProofs.GroundFreshness
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.GroundSingle
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace CP_5G_Prose_authentication_protocol.RecoveryRun
open Tamarin.Semantics GroundExecution
open CP_5G_Prose_authentication_protocol

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := CP_5G_Prose_authentication_protocol.deep

private def m0 : Value sourceTheory.sig := .pub "5G"
private def m1 : Value sourceTheory.sig := .fresh 0
private def m2 : Value sourceTheory.sig := .app "pair" [m0, m1] (by decide)
private def m3 : Value sourceTheory.sig := .pub "1"
private def m4 : Value sourceTheory.sig := .app "union" [m3, m3] (by decide)
private def m5 : Value sourceTheory.sig := .app "union" [m3, m4] (by decide)
private def m6 : Value sourceTheory.sig := .fresh 8
private def m7 : Value sourceTheory.sig := .app "union" [m6, m3] (by decide)
private def m8 : Value sourceTheory.sig := .fresh 1
private def m9 : Value sourceTheory.sig := .app "pk" [m8] (by decide)
private def m10 : Value sourceTheory.sig := .fresh 6
private def m11 : Value sourceTheory.sig := .fresh 15
private def m12 : Value sourceTheory.sig := .app "pair" [m10, m11] (by decide)
private def m13 : Value sourceTheory.sig := .app "aenc" [m12, m9] (by decide)
def m14 : Value sourceTheory.sig := .fresh 2
private def m15 : Value sourceTheory.sig := .app "pair" [m13, m14] (by decide)
private def m16 : Value sourceTheory.sig := .fresh 9
private def m17 : Value sourceTheory.sig := .fresh 10
private def m18 : Value sourceTheory.sig := .fresh 4
private def m19 : Value sourceTheory.sig := .fresh 17
private def m20 : Value sourceTheory.sig := .fresh 3
private def m21 : Value sourceTheory.sig := .app "pair" [m19, m20] (by decide)
private def m22 : Value sourceTheory.sig := .app "KDF" [m18, m21] (by decide)
private def m23 : Value sourceTheory.sig := .app "xor" [m22, m20] (by decide)
private def m24 : Value sourceTheory.sig := .fresh 12
private def m25 : Value sourceTheory.sig := .fresh 13
private def m26 : Value sourceTheory.sig := .fresh 16
private def m27 : Value sourceTheory.sig := .fresh 5
private def m28 : Value sourceTheory.sig := .app "pair" [m25, m26] (by decide)
private def m29 : Value sourceTheory.sig := .app "pair" [m24, m28] (by decide)
private def m30 : Value sourceTheory.sig := .app "pair" [m19, m29] (by decide)
private def m31 : Value sourceTheory.sig := .app "pair" [m23, m30] (by decide)
private def m32 : Value sourceTheory.sig := .app "pair" [m17, m31] (by decide)
private def m33 : Value sourceTheory.sig := .app "pair" [m16, m32] (by decide)
private def m34 : Value sourceTheory.sig := .app "pair" [m15, m33] (by decide)
private def m35 : Value sourceTheory.sig := .app "KDF" [m27, m34] (by decide)
private def m36 : Value sourceTheory.sig := .app "pair" [m26, m35] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m25, m36] (by decide)
private def m38 : Value sourceTheory.sig := .app "pair" [m24, m37] (by decide)
private def m39 : Value sourceTheory.sig := .app "pair" [m19, m38] (by decide)
private def m40 : Value sourceTheory.sig := .app "pair" [m23, m39] (by decide)
private def m41 : Value sourceTheory.sig := .app "pair" [m17, m40] (by decide)
private def m42 : Value sourceTheory.sig := .app "pair" [m16, m41] (by decide)
private def m43 : Value sourceTheory.sig := .app "pair" [m15, m42] (by decide)
private def m44 : Value sourceTheory.sig := .fresh 11
private def m45 : Value sourceTheory.sig := .pub "relaykeyrequest"
private def m46 : Value sourceTheory.sig := .fresh 18
private def m47 : Value sourceTheory.sig := .app "pair" [m20, m19] (by decide)
private def m48 : Value sourceTheory.sig := .app "pair" [m15, m47] (by decide)
private def m49 : Value sourceTheory.sig := .app "pair" [m46, m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "pair" [m45, m49] (by decide)
private def m51 : Value sourceTheory.sig := .pub "ProseAuthenticateRequest"
private def m52 : Value sourceTheory.sig := .app "pair" [m2, m44] (by decide)
private def m53 : Value sourceTheory.sig := .app "pair" [m19, m52] (by decide)
private def m54 : Value sourceTheory.sig := .app "pair" [m20, m53] (by decide)
private def m55 : Value sourceTheory.sig := .app "pair" [m15, m54] (by decide)
private def m56 : Value sourceTheory.sig := .app "pair" [m51, m55] (by decide)
private def m57 : Value sourceTheory.sig := .pub "ProseAuthenticateResponse"
private def m58 : Value sourceTheory.sig := .fresh 20
private def m59 : Value sourceTheory.sig := .fresh 7
private def m60 : Value sourceTheory.sig := .app "f5" [m59, m58] (by decide)
private def m61 : Value sourceTheory.sig := .app "union" [m6, m4] (by decide)
private def m62 : Value sourceTheory.sig := .app "xor" [m60, m61] (by decide)
private def m63 : Value sourceTheory.sig := .app "pair" [m61, m58] (by decide)
private def m64 : Value sourceTheory.sig := .app "f1" [m59, m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "pair" [m62, m64] (by decide)
private def m66 : Value sourceTheory.sig := .app "f3" [m59, m58] (by decide)
private def m67 : Value sourceTheory.sig := .app "f4" [m59, m58] (by decide)
private def m68 : Value sourceTheory.sig := .app "pair" [m66, m67] (by decide)
private def m69 : Value sourceTheory.sig := .app "pair" [m2, m62] (by decide)
private def m70 : Value sourceTheory.sig := .app "KDF" [m68, m69] (by decide)
private def m71 : Value sourceTheory.sig := .pub "EAPAKA"
private def m72 : Value sourceTheory.sig := .pub "K_aut"
private def m73 : Value sourceTheory.sig := .app "pair" [m10, m72] (by decide)
private def m74 : Value sourceTheory.sig := .app "pair" [m71, m73] (by decide)
private def m75 : Value sourceTheory.sig := .app "KDF" [m70, m74] (by decide)
private def m76 : Value sourceTheory.sig := .app "pair" [m2, m19] (by decide)
private def m77 : Value sourceTheory.sig := .app "pair" [m65, m76] (by decide)
private def m78 : Value sourceTheory.sig := .app "pair" [m58, m77] (by decide)
private def m79 : Value sourceTheory.sig := .app "KDF" [m75, m78] (by decide)
private def m80 : Value sourceTheory.sig := .app "pair" [m2, m79] (by decide)
private def m81 : Value sourceTheory.sig := .app "pair" [m65, m80] (by decide)
private def m82 : Value sourceTheory.sig := .app "pair" [m58, m81] (by decide)
private def m83 : Value sourceTheory.sig := .app "pair" [m57, m82] (by decide)
private def m84 : Value sourceTheory.sig := .pub "relay_auth_request"
private def m85 : Value sourceTheory.sig := .app "pair" [m46, m82] (by decide)
private def m86 : Value sourceTheory.sig := .app "pair" [m84, m85] (by decide)
def m87 : Value sourceTheory.sig := .app "union" [m3, m5] (by decide)
private def m88 : Value sourceTheory.sig := .app "union" [m6, m87] (by decide)
private def m89 : Value sourceTheory.sig := .app "f5_star" [m59, m58] (by decide)
private def m90 : Value sourceTheory.sig := .app "xor" [m89, m88] (by decide)
private def m91 : Value sourceTheory.sig := .app "pair" [m88, m58] (by decide)
private def m92 : Value sourceTheory.sig := .app "f1_star" [m59, m91] (by decide)
private def m93 : Value sourceTheory.sig := .app "pair" [m90, m92] (by decide)
private def m94 : Value sourceTheory.sig := .pub "resync"
private def m95 : Value sourceTheory.sig := .app "pair" [m94, m93] (by decide)
private def m96 : Value sourceTheory.sig := .app "pair" [m58, m93] (by decide)
private def m97 : Value sourceTheory.sig := .app "pair" [m94, m96] (by decide)
private def m98 : Value sourceTheory.sig := .app "f2" [m59, m58] (by decide)
private def m99 : Value sourceTheory.sig := .fresh 24
private def m100 : Value sourceTheory.sig := .app "pair" [m10, m99] (by decide)
private def m101 : Value sourceTheory.sig := .app "aenc" [m100, m9] (by decide)
private def m102 : Value sourceTheory.sig := .app "pair" [m101, m14] (by decide)
private def m103 : Value sourceTheory.sig := .fresh 26
private def m104 : Value sourceTheory.sig := .app "pair" [m103, m20] (by decide)
private def m105 : Value sourceTheory.sig := .app "KDF" [m18, m104] (by decide)
private def m106 : Value sourceTheory.sig := .app "xor" [m105, m20] (by decide)
private def m107 : Value sourceTheory.sig := .fresh 21
private def m108 : Value sourceTheory.sig := .fresh 22
private def m109 : Value sourceTheory.sig := .fresh 25
private def m110 : Value sourceTheory.sig := .app "pair" [m108, m109] (by decide)
private def m111 : Value sourceTheory.sig := .app "pair" [m107, m110] (by decide)
private def m112 : Value sourceTheory.sig := .app "pair" [m103, m111] (by decide)
private def m113 : Value sourceTheory.sig := .app "pair" [m106, m112] (by decide)
private def m114 : Value sourceTheory.sig := .app "pair" [m17, m113] (by decide)
private def m115 : Value sourceTheory.sig := .app "pair" [m16, m114] (by decide)
private def m116 : Value sourceTheory.sig := .app "pair" [m102, m115] (by decide)
private def m117 : Value sourceTheory.sig := .app "KDF" [m27, m116] (by decide)
private def m118 : Value sourceTheory.sig := .app "pair" [m109, m117] (by decide)
private def m119 : Value sourceTheory.sig := .app "pair" [m108, m118] (by decide)
private def m120 : Value sourceTheory.sig := .app "pair" [m107, m119] (by decide)
private def m121 : Value sourceTheory.sig := .app "pair" [m103, m120] (by decide)
private def m122 : Value sourceTheory.sig := .app "pair" [m106, m121] (by decide)
private def m123 : Value sourceTheory.sig := .app "pair" [m17, m122] (by decide)
private def m124 : Value sourceTheory.sig := .app "pair" [m16, m123] (by decide)
private def m125 : Value sourceTheory.sig := .app "pair" [m102, m124] (by decide)
private def m126 : Value sourceTheory.sig := .fresh 27
private def m127 : Value sourceTheory.sig := .app "pair" [m20, m103] (by decide)
private def m128 : Value sourceTheory.sig := .app "pair" [m102, m127] (by decide)
private def m129 : Value sourceTheory.sig := .app "pair" [m126, m128] (by decide)
private def m130 : Value sourceTheory.sig := .app "pair" [m45, m129] (by decide)
private def m131 : Value sourceTheory.sig := .app "pair" [m103, m52] (by decide)
private def m132 : Value sourceTheory.sig := .app "pair" [m20, m131] (by decide)
private def m133 : Value sourceTheory.sig := .app "pair" [m102, m132] (by decide)
private def m134 : Value sourceTheory.sig := .app "pair" [m51, m133] (by decide)
private def m135 : Value sourceTheory.sig := .fresh 29
private def m136 : Value sourceTheory.sig := .app "f5" [m59, m135] (by decide)
private def m137 : Value sourceTheory.sig := .app "union" [m3, m87] (by decide)
private def m138 : Value sourceTheory.sig := .app "union" [m6, m137] (by decide)
private def m139 : Value sourceTheory.sig := .app "xor" [m136, m138] (by decide)
private def m140 : Value sourceTheory.sig := .app "pair" [m138, m135] (by decide)
private def m141 : Value sourceTheory.sig := .app "f1" [m59, m140] (by decide)
private def m142 : Value sourceTheory.sig := .app "pair" [m139, m141] (by decide)
private def m143 : Value sourceTheory.sig := .app "f3" [m59, m135] (by decide)
private def m144 : Value sourceTheory.sig := .app "f4" [m59, m135] (by decide)
private def m145 : Value sourceTheory.sig := .app "pair" [m143, m144] (by decide)
private def m146 : Value sourceTheory.sig := .app "pair" [m2, m139] (by decide)
private def m147 : Value sourceTheory.sig := .app "KDF" [m145, m146] (by decide)
private def m148 : Value sourceTheory.sig := .app "KDF" [m147, m74] (by decide)
private def m149 : Value sourceTheory.sig := .app "pair" [m2, m103] (by decide)
private def m150 : Value sourceTheory.sig := .app "pair" [m142, m149] (by decide)
private def m151 : Value sourceTheory.sig := .app "pair" [m135, m150] (by decide)
private def m152 : Value sourceTheory.sig := .app "KDF" [m148, m151] (by decide)
private def m153 : Value sourceTheory.sig := .app "pair" [m2, m152] (by decide)
private def m154 : Value sourceTheory.sig := .app "pair" [m142, m153] (by decide)
private def m155 : Value sourceTheory.sig := .app "pair" [m135, m154] (by decide)
private def m156 : Value sourceTheory.sig := .app "pair" [m57, m155] (by decide)
private def m157 : Value sourceTheory.sig := .app "pair" [m126, m155] (by decide)
private def m158 : Value sourceTheory.sig := .app "pair" [m84, m157] (by decide)
private def m159 : Value sourceTheory.sig := .app "f2" [m59, m135] (by decide)
private def m160 : Value sourceTheory.sig := .app "KDF" [m148, m159] (by decide)
private def m161 : Value sourceTheory.sig := .app "pair" [m159, m160] (by decide)
private def m162 : Value sourceTheory.sig := .pub "relayauthresponse"
private def m163 : Value sourceTheory.sig := .app "pair" [m162, m161] (by decide)
private def m164 : Value sourceTheory.sig := .pub "ProseAuthenticateRequest2"
private def m165 : Value sourceTheory.sig := .app "pair" [m164, m161] (by decide)
private def m166 : Value sourceTheory.sig := .pub "ProseAuthenticateResponse2"
private def m167 : Value sourceTheory.sig := .pub "K_ausf"
private def m168 : Value sourceTheory.sig := .app "pair" [m10, m167] (by decide)
private def m169 : Value sourceTheory.sig := .app "pair" [m71, m168] (by decide)
private def m170 : Value sourceTheory.sig := .app "KDF" [m147, m169] (by decide)
private def m171 : Value sourceTheory.sig := .pub "CP_PRUKID"
private def m172 : Value sourceTheory.sig := .app "pair" [m20, m10] (by decide)
private def m173 : Value sourceTheory.sig := .app "pair" [m171, m172] (by decide)
private def m174 : Value sourceTheory.sig := .app "KDF" [m170, m173] (by decide)
private def m175 : Value sourceTheory.sig := .app "pair" [m10, m20] (by decide)
private def m176 : Value sourceTheory.sig := .app "KDF" [m170, m175] (by decide)
private def m177 : Value sourceTheory.sig := .fresh 30
private def m178 : Value sourceTheory.sig := .app "pair" [m103, m177] (by decide)
private def m179 : Value sourceTheory.sig := .app "KDF" [m176, m178] (by decide)
private def m180 : Value sourceTheory.sig := .app "pair" [m179, m177] (by decide)
private def m181 : Value sourceTheory.sig := .app "pair" [m174, m180] (by decide)
private def m182 : Value sourceTheory.sig := .app "pair" [m166, m181] (by decide)
private def m183 : Value sourceTheory.sig := .pub "relaykeyresponse"
private def m184 : Value sourceTheory.sig := .app "pair" [m183, m181] (by decide)
private def m185 : Value sourceTheory.sig := .pub "DSMCommand"
private def m186 : Value sourceTheory.sig := .fresh 31
private def m187 : Value sourceTheory.sig := .app "KDF" [m179, m178] (by decide)
private def m188 : Value sourceTheory.sig := .pub "0x01"
private def m189 : Value sourceTheory.sig := .pub "integrity_algorithm"
private def m190 : Value sourceTheory.sig := .app "pair" [m188, m189] (by decide)
private def m191 : Value sourceTheory.sig := .app "KDF" [m187, m190] (by decide)
private def m192 : Value sourceTheory.sig := .app "pair" [m17, m186] (by decide)
private def m193 : Value sourceTheory.sig := .app "pair" [m107, m192] (by decide)
private def m194 : Value sourceTheory.sig := .app "pair" [m177, m193] (by decide)
private def m195 : Value sourceTheory.sig := .app "pair" [m108, m194] (by decide)
private def m196 : Value sourceTheory.sig := .app "KDF" [m191, m195] (by decide)
private def m197 : Value sourceTheory.sig := .app "pair" [m186, m196] (by decide)
private def m198 : Value sourceTheory.sig := .app "pair" [m17, m197] (by decide)
private def m199 : Value sourceTheory.sig := .app "pair" [m107, m198] (by decide)
private def m200 : Value sourceTheory.sig := .app "pair" [m108, m199] (by decide)
private def m201 : Value sourceTheory.sig := .app "pair" [m177, m200] (by decide)
private def m202 : Value sourceTheory.sig := .app "pair" [m185, m201] (by decide)
private def m203 : Value sourceTheory.sig := .pub "DSMComplete"
private def m204 : Value sourceTheory.sig := .app "pair" [m186, m109] (by decide)
private def m205 : Value sourceTheory.sig := .fresh 23
private def m206 : Value sourceTheory.sig := .app "pair" [m205, m204] (by decide)
private def m207 : Value sourceTheory.sig := .app "Int" [m191, m206] (by decide)
private def m208 : Value sourceTheory.sig := .app "pair" [m205, m207] (by decide)
private def m209 : Value sourceTheory.sig := .pub "0x00"
private def m210 : Value sourceTheory.sig := .pub "confidential_algorithm"
private def m211 : Value sourceTheory.sig := .app "pair" [m209, m210] (by decide)
private def m212 : Value sourceTheory.sig := .app "KDF" [m187, m211] (by decide)
private def m213 : Value sourceTheory.sig := .app "senc" [m208, m212] (by decide)
private def m214 : Value sourceTheory.sig := .app "pair" [m204, m213] (by decide)
private def m215 : Value sourceTheory.sig := .app "pair" [m203, m214] (by decide)
private def m216 : Value sourceTheory.sig := .pub "ProSe_access_success"
private def m217 : Value sourceTheory.sig := .pub "DCA"
private def m218 : Value sourceTheory.sig := .app "pair" [m17, m204] (by decide)
private def m219 : Value sourceTheory.sig := .app "Int" [m191, m218] (by decide)
private def m220 : Value sourceTheory.sig := .app "pair" [m17, m219] (by decide)
private def m221 : Value sourceTheory.sig := .app "senc" [m220, m212] (by decide)
private def m222 : Value sourceTheory.sig := .app "pair" [m204, m221] (by decide)
private def m223 : Value sourceTheory.sig := .app "pair" [m217, m222] (by decide)
private def m224 : Value sourceTheory.sig := .app "union" [m4, m4] (by decide)

def rep : Representatives sourceTheory.sig.equations :=
  (GroundAC.extend (GroundAC.extend (RootReducer.pairing (by decide +kernel) (by decide +kernel))
    "union" (by decide +kernel) (by decide +kernel) 24 GroundAC.ordered)
    "xor" (by decide +kernel) (by decide +kernel) 24 GroundAC.ordered).representatives

def fullRun : List (Application sourceTheory) :=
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
    publicName sourceTheory "1",
    construct sourceTheory "union" [m3, m3] (by decide +kernel),
    construct sourceTheory "union" [m3, m4] (by decide +kernel),
    send sourceTheory m5,
    -- ue_sqn_increase
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
      fresh := [("idHN", 2), ("sqn_root", 8), ("supi", 6)],
      messages := [("Sqn", m7), ("count", m3), ("m", m5)] },
    fresh sourceTheory 12,
    fresh sourceTheory 13,
    fresh sourceTheory 14,
    fresh sourceTheory 15,
    fresh sourceTheory 16,
    fresh sourceTheory 17,
    -- ue_send_DCR_step1
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
      fresh := [("CP_Se_Po", 13), ("DUCK", 4), ("DUIK", 5), ("MSB_KsessID", 16), ("Nonce1", 17), ("R", 15), ("RSC", 3), ("SeCap", 12), ("UP_Se_Po", 14), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("idSN", 0), ("k", 7), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("pk_HN", m9)] },
    fresh sourceTheory 18,
    observe sourceTheory m43,
    send sourceTheory m43,
    -- relay_send_relaykeyrequest_step2
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
      fresh := [("CP_Se_Po", 13), ("DUCK", 4), ("DUIK", 5), ("MSB_KsessID", 16), ("R", 15), ("RSC", 3), ("SeCap", 12), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("idSN", 0), ("supi", 6), ("supi_relay", 11), ("transactionid", 18)],
      messages := [("Nonce1", m19), ("pk_HN", m9)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m44), ("B", m1), ("m", m50)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m44), ("B", m1), ("m", m50)] },
    fresh sourceTheory 19,
    -- AMF_receive_relaykeyrequest_step3
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
      fresh := [("R", 15), ("cid", 19), ("idHN", 2), ("idSN", 0), ("supi", 6)],
      messages := [("Nonce1", m19), ("RSC", m20), ("SNID", m2), ("User_info_relay", m17), ("pk_HN", m9), ("supi_relay", m44), ("transactionid", m46)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 19)],
      messages := [("A", m1), ("B", m14), ("m", m56)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 19)],
      messages := [("A", m1), ("B", m14), ("m", m56)] },
    fresh sourceTheory 20,
    send sourceTheory m3,
    -- HN_receive_Nausf_UE_PAR_step4
    GroundBindings.protocolStep sourceTheory 21 (by decide) {
      fresh := [("R", 15), ("RAND", 20), ("RSC", 3), ("User_info_relay", 10), ("User_info_remote", 9), ("cid", 19), ("idHN", 2), ("k", 7), ("sk_HN", 1), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("Nonce1", m19), ("SqnHN", m7), ("count", m3), ("idSN", m1)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 19)],
      messages := [("A", m14), ("B", m1), ("m", m83)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 19)],
      messages := [("A", m14), ("B", m1), ("m", m83)] },
    -- AMF_receive_Nausf_UE_PAResponse_step5
    GroundBindings.protocolStep sourceTheory 22 (by decide) {
      fresh := [("cid", 19), ("idSN", 0), ("supi", 6)],
      messages := [("AT_MAC", m79), ("AUTN", m65), ("Nonce1", m19), ("RAND", m58), ("RSC", m20), ("SNID", m2), ("idHN", m14), ("supi_relay", m44), ("transactionid", m46)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m1), ("B", m44), ("m", m86)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m1), ("B", m44), ("m", m86)] },
    -- relay_receive_relay_auth_request_step6
    GroundBindings.protocolStep sourceTheory 23 (by decide) {
      fresh := [("CP_Se_Po", 13), ("MSB_KsessID", 16), ("RSC", 3), ("SeCap", 12), ("User_info_relay", 10), ("User_info_remote", 9), ("idSN", 0), ("supi", 6), ("supi_relay", 11), ("transactionid", 18)],
      messages := [("AT_MAC", m79), ("AUTN", m65), ("Nonce1", m19), ("RAND", m58), ("SNID", m2), ("idHN", m14)] },
    observe sourceTheory m82,
    send sourceTheory m82,
    construct sourceTheory "union" [m3, m4] (by decide +kernel),
    construct sourceTheory "union" [m3, m5] (by decide +kernel),
    send sourceTheory m87,
    -- ue_receive_EAPReq_fail_freshness_send_sync_failure_step7b
    GroundBindings.protocolStep sourceTheory 25 (by decide) {
      fresh := [("CP_Se_Po", 13), ("DUCK", 4), ("DUIK", 5), ("MSB_KsessID", 16), ("Nonce1", 17), ("RSC", 3), ("SeCap", 12), ("UP_Se_Po", 14), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("k", 7), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("RAND", m58), ("SqnHN", m61), ("SqnUE", m88), ("count", m87), ("idSN", m1)] },
    observe sourceTheory m93,
    send sourceTheory m93,
    -- relay_receive_syncFailure_authResp_step8b
    GroundBindings.protocolStep sourceTheory 27 (by decide) {
      fresh := [("CP_Se_Po", 13), ("MSB_KsessID", 16), ("RSC", 3), ("SeCap", 12), ("User_info_relay", 10), ("User_info_remote", 9), ("idSN", 0), ("supi", 6), ("supi_relay", 11), ("transactionid", 18)],
      messages := [("AUTS", m93), ("Nonce1", m19), ("RAND", m58), ("idHN", m14)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m44), ("B", m1), ("m", m95)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m44), ("B", m1), ("m", m95)] },
    -- AMF_receive_syncFailure_send_authSync_step9b
    GroundBindings.protocolStep sourceTheory 29 (by decide) {
      fresh := [("cid", 19), ("idSN", 0), ("supi", 6)],
      messages := [("AUTS", m93), ("Nonce1", m19), ("RAND", m58), ("RSC", m20), ("idHN", m14), ("supi_relay", m44), ("transactionid", m46)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 19)],
      messages := [("A", m1), ("B", m14), ("m", m97)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 19)],
      messages := [("A", m1), ("B", m14), ("m", m97)] },
    send sourceTheory m87,
    -- HN_receive_authSync_step10b
    GroundBindings.protocolStep sourceTheory 33 (by decide) {
      fresh := [("RAND", 20), ("cid", 19), ("idHN", 2), ("k", 7), ("sk_HN", 1), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("Nonce1", m19), ("RSC", m20), ("SqnHN", m61), ("SqnNext", m61), ("XRES", m98), ("count", m4), ("dif", m4), ("idSN", m1)] },
    fresh sourceTheory 21,
    fresh sourceTheory 22,
    fresh sourceTheory 23,
    fresh sourceTheory 24,
    fresh sourceTheory 25,
    fresh sourceTheory 26,
    -- ue_send_DCR_step1
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
      fresh := [("CP_Se_Po", 22), ("DUCK", 4), ("DUIK", 5), ("MSB_KsessID", 25), ("Nonce1", 26), ("R", 24), ("RSC", 3), ("SeCap", 21), ("UP_Se_Po", 23), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("idSN", 0), ("k", 7), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("pk_HN", m9)] },
    fresh sourceTheory 27,
    observe sourceTheory m125,
    send sourceTheory m125,
    -- relay_send_relaykeyrequest_step2
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
      fresh := [("CP_Se_Po", 22), ("DUCK", 4), ("DUIK", 5), ("MSB_KsessID", 25), ("R", 24), ("RSC", 3), ("SeCap", 21), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("idSN", 0), ("supi", 6), ("supi_relay", 11), ("transactionid", 27)],
      messages := [("Nonce1", m103), ("pk_HN", m9)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 27)],
      messages := [("A", m44), ("B", m1), ("m", m130)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 27)],
      messages := [("A", m44), ("B", m1), ("m", m130)] },
    fresh sourceTheory 28,
    -- AMF_receive_relaykeyrequest_step3
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
      fresh := [("R", 24), ("cid", 28), ("idHN", 2), ("idSN", 0), ("supi", 6)],
      messages := [("Nonce1", m103), ("RSC", m20), ("SNID", m2), ("User_info_relay", m17), ("pk_HN", m9), ("supi_relay", m44), ("transactionid", m126)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 28)],
      messages := [("A", m1), ("B", m14), ("m", m134)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 28)],
      messages := [("A", m1), ("B", m14), ("m", m134)] },
    fresh sourceTheory 29,
    send sourceTheory m87,
    -- HN_receive_Nausf_UE_PAR_step4
    GroundBindings.protocolStep sourceTheory 21 (by decide) {
      fresh := [("R", 24), ("RAND", 29), ("RSC", 3), ("User_info_relay", 10), ("User_info_remote", 9), ("cid", 28), ("idHN", 2), ("k", 7), ("sk_HN", 1), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("Nonce1", m103), ("SqnHN", m88), ("count", m87), ("idSN", m1)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 28)],
      messages := [("A", m14), ("B", m1), ("m", m156)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 28)],
      messages := [("A", m14), ("B", m1), ("m", m156)] },
    -- AMF_receive_Nausf_UE_PAResponse_step5
    GroundBindings.protocolStep sourceTheory 22 (by decide) {
      fresh := [("cid", 28), ("idSN", 0), ("supi", 6)],
      messages := [("AT_MAC", m152), ("AUTN", m142), ("Nonce1", m103), ("RAND", m135), ("RSC", m20), ("SNID", m2), ("idHN", m14), ("supi_relay", m44), ("transactionid", m126)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 27)],
      messages := [("A", m1), ("B", m44), ("m", m158)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 27)],
      messages := [("A", m1), ("B", m44), ("m", m158)] },
    -- relay_receive_relay_auth_request_step6
    GroundBindings.protocolStep sourceTheory 23 (by decide) {
      fresh := [("CP_Se_Po", 22), ("MSB_KsessID", 25), ("RSC", 3), ("SeCap", 21), ("User_info_relay", 10), ("User_info_remote", 9), ("idSN", 0), ("supi", 6), ("supi_relay", 11), ("transactionid", 27)],
      messages := [("AT_MAC", m152), ("AUTN", m142), ("Nonce1", m103), ("RAND", m135), ("SNID", m2), ("idHN", m14)] },
    observe sourceTheory m155,
    send sourceTheory m155,
    -- ue_receive_EAPReq_freshness_success_send_EAPResp_step7a
    GroundBindings.protocolStep sourceTheory 24 (by decide) {
      fresh := [("CP_Se_Po", 22), ("DUCK", 4), ("DUIK", 5), ("MSB_KsessID", 25), ("Nonce1", 26), ("RSC", 3), ("SeCap", 21), ("UP_Se_Po", 23), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("k", 7), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("RAND", m135), ("SqnUE", m88), ("count", m87), ("dif", m3), ("idSN", m1)] },
    observe sourceTheory m161,
    send sourceTheory m161,
    -- relay_receive_EAPResp_step8a
    GroundBindings.protocolStep sourceTheory 26 (by decide) {
      fresh := [("CP_Se_Po", 22), ("MSB_KsessID", 25), ("RSC", 3), ("SeCap", 21), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("idSN", 0), ("supi", 6), ("supi_relay", 11), ("transactionid", 27)],
      messages := [("AT_MAC_UE", m160), ("Nonce1", m103), ("RAND", m135), ("XRES", m159)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 27)],
      messages := [("A", m44), ("B", m1), ("m", m163)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 27)],
      messages := [("A", m44), ("B", m1), ("m", m163)] },
    -- AMF_receive_relayauthResponse_step9a
    GroundBindings.protocolStep sourceTheory 28 (by decide) {
      fresh := [("cid", 28), ("idSN", 0), ("supi", 6)],
      messages := [("AT_MAC_UE", m160), ("Nonce1", m103), ("RAND", m135), ("RSC", m20), ("XRES", m159), ("idHN", m14), ("supi_relay", m44), ("transactionid", m126)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 28)],
      messages := [("A", m1), ("B", m14), ("m", m165)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 28)],
      messages := [("A", m1), ("B", m14), ("m", m165)] },
    fresh sourceTheory 30,
    -- HN_receive_Nausf_UE_PAR2_step10a
    GroundBindings.protocolStep sourceTheory 30 (by decide) {
      fresh := [("Nonce2", 30), ("RAND", 29), ("cid", 28), ("idHN", 2), ("k", 7), ("sk_HN", 1), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("Nonce1", m103), ("RSC", m20), ("SqnNext", m138), ("XRES", m159), ("idSN", m1)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 28)],
      messages := [("A", m14), ("B", m1), ("m", m182)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 28)],
      messages := [("A", m14), ("B", m1), ("m", m182)] },
    -- AMF_receive_Nausf_UE_PAResponse2_step11
    GroundBindings.protocolStep sourceTheory 31 (by decide) {
      fresh := [("Nonce2", 30), ("cid", 28), ("idSN", 0), ("supi", 6)],
      messages := [("CP_PRUKID", m174), ("K_NRprose", m179), ("Nonce1", m103), ("RAND", m135), ("RSC", m20), ("idHN", m14), ("supi_relay", m44), ("transactionid", m126)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 27)],
      messages := [("A", m1), ("B", m44), ("m", m184)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 27)],
      messages := [("A", m1), ("B", m44), ("m", m184)] },
    fresh sourceTheory 31,
    -- relay_receive_relaykeyresponse_step12
    GroundBindings.protocolStep sourceTheory 32 (by decide) {
      fresh := [("CP_Se_Po", 22), ("LSB_KsessID", 31), ("MSB_KsessID", 25), ("Nonce2", 30), ("RSC", 3), ("SeCap", 21), ("User_info_relay", 10), ("User_info_remote", 9), ("idSN", 0), ("supi", 6), ("supi_relay", 11), ("transactionid", 27)],
      messages := [("CP_PRUKID", m174), ("K_NRprose", m179), ("Nonce1", m103), ("RAND", m135), ("idHN", m14)] },
    observe sourceTheory m202,
    send sourceTheory m202,
    -- ue_receive_DSMCommand_step13
    GroundBindings.protocolStep sourceTheory 34 (by decide) {
      fresh := [("CP_Se_Po", 22), ("DUCK", 4), ("DUIK", 5), ("LSB_KsessID", 31), ("MSB_KsessID", 25), ("Nonce1", 26), ("Nonce2", 30), ("RSC", 3), ("SeCap", 21), ("UP_Se_Po", 23), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("k", 7), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("CP_PRUK", m176), ("CP_PRUKID", m174), ("idSN", m1)] },
    observe sourceTheory m215,
    send sourceTheory m215,
    -- relay_receive_DSMComplete_step14
    GroundBindings.protocolStep sourceTheory 35 (by decide) {
      fresh := [("CP_Se_Po", 22), ("MSB_KsessID", 25), ("Nonce2", 30), ("RSC", 3), ("SeCap", 21), ("UP_Se_Po", 23), ("User_info_relay", 10), ("User_info_remote", 9), ("idSN", 0), ("supi", 6), ("supi_relay", 11), ("transactionid", 27)],
      messages := [("CP_PRUKID", m174), ("K_NRprose", m179), ("K_relay_enc", m212), ("K_relay_int", m191), ("K_relay_sess", m187), ("KsessID", m204), ("Nonce1", m103), ("RAND", m135), ("idHN", m14)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 27)],
      messages := [("A", m44), ("B", m1), ("m", m216)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 27)],
      messages := [("A", m44), ("B", m1), ("m", m216)] },
    observe sourceTheory m223,
    send sourceTheory m223,
    -- ue_receive_DCA_step15
    GroundBindings.protocolStep sourceTheory 36 (by decide) {
      fresh := [("CP_Se_Po", 22), ("DUCK", 4), ("DUIK", 5), ("MSB_KsessID", 25), ("Nonce1", 26), ("RSC", 3), ("SeCap", 21), ("UP_Se_Po", 23), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("k", 7), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("CP_PRUK", m176), ("CP_PRUKID", m174), ("K_NRprose", m179), ("K_relay_enc", m212), ("K_relay_int", m191), ("K_relay_sess", m187), ("KsessID", m204), ("idSN", m1)] },
    -- AMF_receive_access_success_step16
    GroundBindings.protocolStep sourceTheory 37 (by decide) {
      fresh := [("Nonce2", 30), ("cid", 28), ("idSN", 0), ("supi", 6)],
      messages := [("CP_PRUKID", m174), ("K_NRprose", m179), ("Nonce1", m103), ("RAND", m135), ("RSC", m20), ("idHN", m14), ("supi_relay", m44), ("transactionid", m126)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 28)],
      messages := [("A", m1), ("B", m14), ("m", m216)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 28)],
      messages := [("A", m1), ("B", m14), ("m", m216)] },
    -- HN_receive_access__success_step17
    GroundBindings.protocolStep sourceTheory 38 (by decide) {
      fresh := [("RAND", 29), ("cid", 28), ("idHN", 2), ("k", 7), ("sk_HN", 1), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("CP_PRUK", m176), ("CP_PRUKID", m174), ("K_NRprose", m179), ("Nonce1", m103), ("RSC", m20), ("SqnNext", m138), ("XRES", m159), ("idSN", m1)] } ]

private theorem signatureOK : TamarinDyLean.SigOK sourceTheory.sig :=
  TamarinDyLean.SigOK.of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

private theorem traceOfRun (rep : Representatives sourceTheory.sig.equations) (steps : List (Application sourceTheory))
    (run : executableWith rep [] steps = true) (distinct : freshCheck steps) :
    IsTrace sourceTheory.sig sourceTheory.protocolAndDeductionRules (actionsTrace steps) :=
  isTraceWith_distinctFresh run distinct (TamarinDyLean.fresh_cls_inj signatureOK)

namespace First

abbrev witness := (fullRun.take 64)

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

theorem possibilities_CreateRelay {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CreateRelay" xs q) :
    (q = 17 ∧ xs = [cls m44.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(17, [m44.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Greater_Or_Equal_Than {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Greater_Or_Equal_Than" xs q) :
    (q = 54 ∧ xs = [cls m88.term, cls m61.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(54, [m88.term, m61.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_HN_Resync_End {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "HN_Resync_End" xs q) :
    (q = 64 ∧ xs = [cls m224.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(64, [m224.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_HomeNet {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "HomeNet" xs q) :
    (q = 5 ∧ xs = [cls m14.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(5, [m14.term])] at hr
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

theorem possibilities_Sqn_UE_Desync {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Sqn_UE_Desync" xs q) :
    (q = 22 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(22, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Start_AMF_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_AMF_Session" xs q) :
    (q = 37 ∧ xs = [cls m1.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(37, [m1.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Start_HN_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_HN_Session" xs q) :
    (q = 42 ∧ xs = [cls m14.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(42, [m14.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Start_UE_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_UE_Session" xs q) :
    (q = 29 ∧ xs = [cls m10.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(29, [m10.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Start_relay_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_relay_Session" xs q) :
    (q = 33 ∧ xs = [cls m44.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(33, [m44.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Subscribe {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Subscribe" xs q) :
    (q = 14 ∧ xs = [cls m10.term, cls m14.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(14, [m10.term, m14.term])] at hr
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
  intro θ _ a _ b _ t seen
  obtain ⟨_,fields⟩ := possibilities_Greater_Or_Equal_Than seen
  change [cls a,cls b] = [cls m88.term,cls m61.term] at fields
  simp only [List.cons.injEq,and_true] at fields
  rintro ⟨z,_,eq⟩
  have unionEq := Msg.cls_eq_iff.mpr eq
  change cls (.app "union" [a,z]) = cls b at unionEq
  have same : cls (.app "union" [m88.term,z]) = cls m61.term :=
    (Msg.cls_eq_iff.mpr (EqE.cong "union" [] [z] (Msg.cls_eq_iff.mp fields.1))).symm.trans (unionEq.trans fields.2)
  have lhs := TamarinDyLean.GroundBag.cardinality signatureOK rfl rfl
    (show TamarinDyLean.GroundBag m88.term 5 from (.join (.fresh _) (.join (.pub _) (.join (.pub _) (.join (.pub _) (.pub _))))))
  have rhs := TamarinDyLean.GroundBag.cardinality signatureOK rfl rfl
    (show TamarinDyLean.GroundBag m61.term 3 from (.join (.fresh _) (.join (.pub _) (.pub _))))
  exact TamarinDyLean.cls_union_ne_smaller signatureOK rfl rfl m88.term m61.term z
    (by rw [lhs.1]; decide) (by rw [lhs.1,rhs.1]; decide) same

theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨traceOfRun rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [CP_5G_Prose_authentication_protocol.subscribe_once.deep, CP_5G_Prose_authentication_protocol.greater_or_equal_than.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact law_subscribe_once
  · exact law_greater_or_equal_than

end First

namespace Both

abbrev witness := fullRun

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

theorem possibilities_CreateRelay {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CreateRelay" xs q) :
    (q = 17 ∧ xs = [cls m44.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(17, [m44.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Greater_Or_Equal_Than {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Greater_Or_Equal_Than" xs q) :
    (q = 54 ∧ xs = [cls m88.term, cls m61.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(54, [m88.term, m61.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_HN_End {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "HN_End" xs q) :
    (q = 125 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(125, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_HN_Resync_End {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "HN_Resync_End" xs q) :
    (q = 64 ∧ xs = [cls m224.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(64, [m224.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_HomeNet {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "HomeNet" xs q) :
    (q = 5 ∧ xs = [cls m14.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(5, [m14.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Remote_EndConf {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Remote_EndConf" xs q) :
    (q = 121 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(121, [])] at hr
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

theorem possibilities_Sqn_Create {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Sqn_Create" xs q) :
    (q = 14 ∧ xs = [cls m10.term, cls m14.term, cls m6.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(14, [m10.term, m14.term, m6.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Sqn_UE_Desync {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Sqn_UE_Desync" xs q) :
    (q = 22 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(22, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Start_AMF_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_AMF_Session" xs q) :
    (q = 37 ∧ xs = [cls m1.term]) ∨
    (q = 79 ∧ xs = [cls m1.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(37, [m1.term]), (79, [m1.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

theorem possibilities_Start_HN_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_HN_Session" xs q) :
    (q = 42 ∧ xs = [cls m14.term]) ∨
    (q = 84 ∧ xs = [cls m14.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(42, [m14.term]), (84, [m14.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

theorem possibilities_Start_UE_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_UE_Session" xs q) :
    (q = 29 ∧ xs = [cls m10.term]) ∨
    (q = 71 ∧ xs = [cls m10.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(29, [m10.term]), (71, [m10.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

theorem possibilities_Start_relay_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_relay_Session" xs q) :
    (q = 33 ∧ xs = [cls m44.term]) ∨
    (q = 75 ∧ xs = [cls m44.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(33, [m44.term]), (75, [m44.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

theorem possibilities_Subscribe {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Subscribe" xs q) :
    (q = 14 ∧ xs = [cls m10.term, cls m14.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(14, [m10.term, m14.term])] at hr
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
  intro θ _ a _ b _ t seen
  obtain ⟨_,fields⟩ := possibilities_Greater_Or_Equal_Than seen
  change [cls a,cls b] = [cls m88.term,cls m61.term] at fields
  simp only [List.cons.injEq,and_true] at fields
  rintro ⟨z,_,eq⟩
  have unionEq := Msg.cls_eq_iff.mpr eq
  change cls (.app "union" [a,z]) = cls b at unionEq
  have same : cls (.app "union" [m88.term,z]) = cls m61.term :=
    (Msg.cls_eq_iff.mpr (EqE.cong "union" [] [z] (Msg.cls_eq_iff.mp fields.1))).symm.trans (unionEq.trans fields.2)
  have lhs := TamarinDyLean.GroundBag.cardinality signatureOK rfl rfl
    (show TamarinDyLean.GroundBag m88.term 5 from (.join (.fresh _) (.join (.pub _) (.join (.pub _) (.join (.pub _) (.pub _))))))
  have rhs := TamarinDyLean.GroundBag.cardinality signatureOK rfl rfl
    (show TamarinDyLean.GroundBag m61.term 3 from (.join (.fresh _) (.join (.pub _) (.pub _))))
  exact TamarinDyLean.cls_union_ne_smaller signatureOK rfl rfl m88.term m61.term z
    (by rw [lhs.1]; decide) (by rw [lhs.1,rhs.1]; decide) same

theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨traceOfRun rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [CP_5G_Prose_authentication_protocol.subscribe_once.deep, CP_5G_Prose_authentication_protocol.greater_or_equal_than.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact law_subscribe_once
  · exact law_greater_or_equal_than

end Both

end CP_5G_Prose_authentication_protocol.RecoveryRun
