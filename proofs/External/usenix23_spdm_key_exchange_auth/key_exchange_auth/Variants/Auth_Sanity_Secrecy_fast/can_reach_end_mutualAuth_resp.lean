import TamarinDyLean.ProtocolProofs.GroundSingle
import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.Trace
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace spdm_kex.can_reach_end_mutualAuth_resp
open Tamarin.Semantics GroundExecution
open spdm_kex

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := spdm_kex.deep

private def m0 : Value sourceTheory.sig := .pub "?version"
private def m1 : Value sourceTheory.sig := .pub "?ax"
private def m2 : Value sourceTheory.sig := .pub "Algorithms"
private def m3 : Value sourceTheory.sig := .app "pair" [m0, m1] (by decide)
private def m4 : Value sourceTheory.sig := .app "pair" [m2, m3] (by decide)
private def m5 : Value sourceTheory.sig := .pub "Encap_Ack_GetCertificate"
private def m6 : Value sourceTheory.sig := .app "pair" [m5, m0] (by decide)
private def m7 : Value sourceTheory.sig := .pub "Encap_Ack"
private def m8 : Value sourceTheory.sig := .app "pair" [m7, m0] (by decide)
private def m9 : Value sourceTheory.sig := .pub "?CR"
private def m10 : Value sourceTheory.sig := .pub "Capabilities"
private def m11 : Value sourceTheory.sig := .app "pair" [m0, m9] (by decide)
private def m12 : Value sourceTheory.sig := .app "pair" [m10, m11] (by decide)
private def m13 : Value sourceTheory.sig := .pub "?C"
private def m14 : Value sourceTheory.sig := .pub "?v1"
private def m15 : Value sourceTheory.sig := .pub "?v2"
private def m16 : Value sourceTheory.sig := .app "pair" [m14, m15] (by decide)
private def m17 : Value sourceTheory.sig := .pub "?a1"
private def m18 : Value sourceTheory.sig := .pub "?a2"
private def m19 : Value sourceTheory.sig := .app "pair" [m17, m18] (by decide)
private def m20 : Value sourceTheory.sig := .pub "?v1.1"
private def m21 : Value sourceTheory.sig := .pub "?v2.1"
private def m22 : Value sourceTheory.sig := .app "pair" [m20, m21] (by decide)
private def m23 : Value sourceTheory.sig := .pub "Version"
private def m24 : Value sourceTheory.sig := .app "pair" [m23, m22] (by decide)
private def m25 : Value sourceTheory.sig := .pub "?a1.1"
private def m26 : Value sourceTheory.sig := .pub "?a2.1"
private def m27 : Value sourceTheory.sig := .app "pair" [m25, m26] (by decide)
private def m28 : Value sourceTheory.sig := .pub "Negotiate_Algorithms"
private def m29 : Value sourceTheory.sig := .app "pair" [m0, m19] (by decide)
private def m30 : Value sourceTheory.sig := .app "pair" [m28, m29] (by decide)
private def m31 : Value sourceTheory.sig := .pub "Get_Capabilities"
private def m32 : Value sourceTheory.sig := .app "pair" [m0, m13] (by decide)
private def m33 : Value sourceTheory.sig := .app "pair" [m31, m32] (by decide)
private def m34 : Value sourceTheory.sig := .pub "Get_Version"
private def m35 : Value sourceTheory.sig := .pub "1"
private def m36 : Value sourceTheory.sig := .app "pair" [m34, m35] (by decide)
private def m37 : Value sourceTheory.sig := .pub "NULL"
private def m38 : Value sourceTheory.sig := .app "pair" [m2, m37] (by decide)
private def m39 : Value sourceTheory.sig := .app "pair" [m10, m37] (by decide)
private def m40 : Value sourceTheory.sig := .app "pair" [m34, m36] (by decide)
private def m41 : Value sourceTheory.sig := .app "pair" [m28, m37] (by decide)
private def m42 : Value sourceTheory.sig := .app "union" [m40, m41] (by decide)
private def m43 : Value sourceTheory.sig := .app "union" [m39, m42] (by decide)
private def m44 : Value sourceTheory.sig := .app "union" [m38, m43] (by decide)
private def m45 : Value sourceTheory.sig := .app "pair" [m31, m33] (by decide)
private def m46 : Value sourceTheory.sig := .app "pair" [m23, m24] (by decide)
private def m47 : Value sourceTheory.sig := .app "union" [m40, m46] (by decide)
private def m48 : Value sourceTheory.sig := .app "union" [m45, m47] (by decide)
private def m49 : Value sourceTheory.sig := .app "union" [m38, m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "pair" [m10, m12] (by decide)
private def m51 : Value sourceTheory.sig := .app "pair" [m28, m30] (by decide)
private def m52 : Value sourceTheory.sig := .app "union" [m51, m46] (by decide)
private def m53 : Value sourceTheory.sig := .app "union" [m40, m52] (by decide)
private def m54 : Value sourceTheory.sig := .app "union" [m45, m53] (by decide)
private def m55 : Value sourceTheory.sig := .app "union" [m50, m54] (by decide)
private def m56 : Value sourceTheory.sig := .app "union" [m41, m46] (by decide)
private def m57 : Value sourceTheory.sig := .app "union" [m40, m56] (by decide)
private def m58 : Value sourceTheory.sig := .app "union" [m38, m57] (by decide)
private def m59 : Value sourceTheory.sig := .app "union" [m50, m48] (by decide)
private def m60 : Value sourceTheory.sig := .app "pair" [m2, m4] (by decide)
private def m61 : Value sourceTheory.sig := .app "union" [m60, m55] (by decide)
private def m62 : Value sourceTheory.sig := .fresh 75
private def m63 : Value sourceTheory.sig := .app "pk" [m62] (by decide)
private def m64 : Value sourceTheory.sig := .fresh 38
private def m65 : Value sourceTheory.sig := .app "pair" [m64, m63] (by decide)
private def m66 : Value sourceTheory.sig := .fresh 70
private def m67 : Value sourceTheory.sig := .app "sign" [m65, m66] (by decide)
private def m68 : Value sourceTheory.sig := .app "pair" [m63, m67] (by decide)
private def m69 : Value sourceTheory.sig := .app "h" [m67] (by decide)
private def m70 : Value sourceTheory.sig := .pub "Finish"
private def m71 : Value sourceTheory.sig := .app "pair" [m70, m37] (by decide)
private def m72 : Value sourceTheory.sig := .pub "Finish_Rsp"
private def m73 : Value sourceTheory.sig := .app "pair" [m72, m37] (by decide)
private def m74 : Value sourceTheory.sig := .pub "Key_Exchange_Resp"
private def m75 : Value sourceTheory.sig := .app "pair" [m74, m37] (by decide)
private def m76 : Value sourceTheory.sig := .app "union" [m73, m75] (by decide)
private def m77 : Value sourceTheory.sig := .app "union" [m71, m76] (by decide)
private def m78 : Value sourceTheory.sig := .pub "Get_Key_Exchange"
private def m79 : Value sourceTheory.sig := .fresh 89
private def m80 : Value sourceTheory.sig := .fresh 87
private def m81 : Value sourceTheory.sig := .pub "g"
private def m82 : Value sourceTheory.sig := .fresh 88
private def m83 : Value sourceTheory.sig := .app "exp" [m81, m82] (by decide)
private def m84 : Value sourceTheory.sig := .app "pair" [m80, m83] (by decide)
private def m85 : Value sourceTheory.sig := .app "pair" [m79, m84] (by decide)
private def m86 : Value sourceTheory.sig := .app "pair" [m0, m85] (by decide)
private def m87 : Value sourceTheory.sig := .app "pair" [m78, m86] (by decide)
private def m88 : Value sourceTheory.sig := .fresh 95
private def m89 : Value sourceTheory.sig := .app "pk" [m88] (by decide)
private def m90 : Value sourceTheory.sig := .fresh 32
private def m91 : Value sourceTheory.sig := .app "pair" [m90, m89] (by decide)
private def m92 : Value sourceTheory.sig := .app "sign" [m91, m66] (by decide)
private def m93 : Value sourceTheory.sig := .app "pair" [m89, m92] (by decide)
private def m94 : Value sourceTheory.sig := .pub "Deliver_Encap_Digest"
private def m95 : Value sourceTheory.sig := .app "pair" [m0, m92] (by decide)
private def m96 : Value sourceTheory.sig := .app "pair" [m94, m95] (by decide)
private def m97 : Value sourceTheory.sig := .app "union" [m71, m73] (by decide)
private def m98 : Value sourceTheory.sig := .fresh 104
private def m99 : Value sourceTheory.sig := .pub "No_Mutual_auth"
private def m100 : Value sourceTheory.sig := .fresh 103
private def m101 : Value sourceTheory.sig := .fresh 105
private def m102 : Value sourceTheory.sig := .app "exp" [m81, m101] (by decide)
private def m103 : Value sourceTheory.sig := .pub "Key_Exchange_Resp_Signing"
private def m104 : Value sourceTheory.sig := .app "pair" [m78, m87] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m37, m37] (by decide)
private def m106 : Value sourceTheory.sig := .app "pair" [m102, m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "pair" [m100, m106] (by decide)
private def m108 : Value sourceTheory.sig := .app "pair" [m99, m107] (by decide)
private def m109 : Value sourceTheory.sig := .app "pair" [m98, m108] (by decide)
private def m110 : Value sourceTheory.sig := .app "pair" [m0, m109] (by decide)
private def m111 : Value sourceTheory.sig := .app "pair" [m74, m110] (by decide)
private def m112 : Value sourceTheory.sig := .app "pair" [m74, m111] (by decide)
private def m113 : Value sourceTheory.sig := .app "union" [m112, m97] (by decide)
private def m114 : Value sourceTheory.sig := .app "union" [m104, m113] (by decide)
private def m115 : Value sourceTheory.sig := .app "pair" [m69, m114] (by decide)
private def m116 : Value sourceTheory.sig := .app "pair" [m61, m115] (by decide)
private def m117 : Value sourceTheory.sig := .app "pair" [m103, m116] (by decide)
private def m118 : Value sourceTheory.sig := .app "pair" [m0, m117] (by decide)
private def m119 : Value sourceTheory.sig := .app "h" [m118] (by decide)
private def m120 : Value sourceTheory.sig := .app "sign" [m119, m62] (by decide)
private def m121 : Value sourceTheory.sig := .app "pair" [m120, m37] (by decide)
private def m122 : Value sourceTheory.sig := .app "pair" [m102, m121] (by decide)
private def m123 : Value sourceTheory.sig := .app "pair" [m100, m122] (by decide)
private def m124 : Value sourceTheory.sig := .app "pair" [m99, m123] (by decide)
private def m125 : Value sourceTheory.sig := .app "pair" [m98, m124] (by decide)
private def m126 : Value sourceTheory.sig := .app "pair" [m0, m125] (by decide)
private def m127 : Value sourceTheory.sig := .app "pair" [m74, m126] (by decide)
private def m128 : Value sourceTheory.sig := .app "pair" [m74, m127] (by decide)
private def m129 : Value sourceTheory.sig := .app "union" [m128, m97] (by decide)
private def m130 : Value sourceTheory.sig := .app "union" [m104, m129] (by decide)
private def m131 : Value sourceTheory.sig := .app "pair" [m69, m130] (by decide)
private def m132 : Value sourceTheory.sig := .app "pair" [m61, m131] (by decide)
private def m133 : Value sourceTheory.sig := .app "h" [m132] (by decide)
private def m134 : Value sourceTheory.sig := .app "exp" [m83, m101] (by decide)
private def m135 : Value sourceTheory.sig := .pub "salt_o"
private def m136 : Value sourceTheory.sig := .app "hmac" [m134, m135] (by decide)
private def m137 : Value sourceTheory.sig := .pub "resp_hs_data"
private def m138 : Value sourceTheory.sig := .app "hkdf" [m136, m133, m137] (by decide)
private def m139 : Value sourceTheory.sig := .pub "finished"
private def m140 : Value sourceTheory.sig := .app "hkdf" [m138, m0, m139] (by decide)
private def m141 : Value sourceTheory.sig := .app "hmac" [m133, m140] (by decide)
private def m142 : Value sourceTheory.sig := .app "pair" [m120, m141] (by decide)
private def m143 : Value sourceTheory.sig := .app "pair" [m102, m142] (by decide)
private def m144 : Value sourceTheory.sig := .app "pair" [m100, m143] (by decide)
private def m145 : Value sourceTheory.sig := .app "pair" [m99, m144] (by decide)
private def m146 : Value sourceTheory.sig := .app "pair" [m98, m145] (by decide)
private def m147 : Value sourceTheory.sig := .app "pair" [m0, m146] (by decide)
private def m148 : Value sourceTheory.sig := .app "pair" [m74, m147] (by decide)
private def m149 : Value sourceTheory.sig := .app "union" [m104, m112] (by decide)
private def m150 : Value sourceTheory.sig := .app "union" [m73, m149] (by decide)
private def m151 : Value sourceTheory.sig := .app "union" [m71, m150] (by decide)
private def m152 : Value sourceTheory.sig := .app "pair" [m69, m151] (by decide)
private def m153 : Value sourceTheory.sig := .app "pair" [m61, m152] (by decide)
private def m154 : Value sourceTheory.sig := .app "pair" [m103, m153] (by decide)
private def m155 : Value sourceTheory.sig := .app "pair" [m0, m154] (by decide)
private def m156 : Value sourceTheory.sig := .app "h" [m155] (by decide)
private def m157 : Value sourceTheory.sig := .app "sign" [m156, m62] (by decide)
private def m158 : Value sourceTheory.sig := .app "pair" [m157, m37] (by decide)
private def m159 : Value sourceTheory.sig := .app "pair" [m102, m158] (by decide)
private def m160 : Value sourceTheory.sig := .app "pair" [m100, m159] (by decide)
private def m161 : Value sourceTheory.sig := .app "pair" [m99, m160] (by decide)
private def m162 : Value sourceTheory.sig := .app "pair" [m98, m161] (by decide)
private def m163 : Value sourceTheory.sig := .app "pair" [m0, m162] (by decide)
private def m164 : Value sourceTheory.sig := .app "pair" [m74, m163] (by decide)
private def m165 : Value sourceTheory.sig := .app "pair" [m74, m164] (by decide)
private def m166 : Value sourceTheory.sig := .app "union" [m104, m165] (by decide)
private def m167 : Value sourceTheory.sig := .app "union" [m73, m166] (by decide)
private def m168 : Value sourceTheory.sig := .app "union" [m71, m167] (by decide)
private def m169 : Value sourceTheory.sig := .app "pair" [m69, m168] (by decide)
private def m170 : Value sourceTheory.sig := .app "pair" [m61, m169] (by decide)
private def m171 : Value sourceTheory.sig := .app "h" [m170] (by decide)
private def m172 : Value sourceTheory.sig := .app "mult" [m82, m101] (by decide)
private def m173 : Value sourceTheory.sig := .app "exp" [m81, m172] (by decide)
private def m174 : Value sourceTheory.sig := .app "hmac" [m173, m135] (by decide)
private def m175 : Value sourceTheory.sig := .app "hkdf" [m174, m171, m137] (by decide)
private def m176 : Value sourceTheory.sig := .app "hkdf" [m175, m0, m139] (by decide)
private def m177 : Value sourceTheory.sig := .app "hmac" [m171, m176] (by decide)
private def m178 : Value sourceTheory.sig := .app "pair" [m157, m177] (by decide)
private def m179 : Value sourceTheory.sig := .app "pair" [m102, m178] (by decide)
private def m180 : Value sourceTheory.sig := .app "pair" [m100, m179] (by decide)
private def m181 : Value sourceTheory.sig := .app "pair" [m99, m180] (by decide)
private def m182 : Value sourceTheory.sig := .app "pair" [m98, m181] (by decide)
private def m183 : Value sourceTheory.sig := .app "pair" [m0, m182] (by decide)
private def m184 : Value sourceTheory.sig := .app "pair" [m74, m183] (by decide)
private def m185 : Value sourceTheory.sig := .app "union" [m73, m104] (by decide)
private def m186 : Value sourceTheory.sig := .app "union" [m71, m185] (by decide)
private def m187 : Value sourceTheory.sig := .app "sid" [m79, m98] (by decide)
private def m188 : Value sourceTheory.sig := .pub "init_hs_data"
private def m189 : Value sourceTheory.sig := .app "hkdf" [m174, m171, m188] (by decide)
private def m190 : Value sourceTheory.sig := .app "hkdf" [m189, m0, m139] (by decide)
private def m191 : Value sourceTheory.sig := .app "pair" [m74, m184] (by decide)
private def m192 : Value sourceTheory.sig := .app "union" [m104, m191] (by decide)
private def m193 : Value sourceTheory.sig := .app "union" [m73, m192] (by decide)
private def m194 : Value sourceTheory.sig := .app "union" [m71, m193] (by decide)
private def m195 : Value sourceTheory.sig := .app "pair" [m0, m37] (by decide)
private def m196 : Value sourceTheory.sig := .app "pair" [m70, m195] (by decide)
private def m197 : Value sourceTheory.sig := .app "pair" [m70, m196] (by decide)
private def m198 : Value sourceTheory.sig := .app "union" [m197, m193] (by decide)
private def m199 : Value sourceTheory.sig := .app "h" [m92] (by decide)
private def m200 : Value sourceTheory.sig := .app "pair" [m198, m199] (by decide)
private def m201 : Value sourceTheory.sig := .app "pair" [m69, m200] (by decide)
private def m202 : Value sourceTheory.sig := .app "pair" [m61, m201] (by decide)
private def m203 : Value sourceTheory.sig := .app "h" [m202] (by decide)
private def m204 : Value sourceTheory.sig := .app "sign" [m203, m88] (by decide)
private def m205 : Value sourceTheory.sig := .app "pair" [m199, m204] (by decide)
private def m206 : Value sourceTheory.sig := .app "pair" [m198, m205] (by decide)
private def m207 : Value sourceTheory.sig := .app "pair" [m69, m206] (by decide)
private def m208 : Value sourceTheory.sig := .app "pair" [m61, m207] (by decide)
private def m209 : Value sourceTheory.sig := .app "h" [m208] (by decide)
private def m210 : Value sourceTheory.sig := .app "hmac" [m209, m190] (by decide)
private def m211 : Value sourceTheory.sig := .app "pair" [m204, m210] (by decide)
private def m212 : Value sourceTheory.sig := .app "pair" [m0, m211] (by decide)
private def m213 : Value sourceTheory.sig := .app "pair" [m70, m212] (by decide)
private def m214 : Value sourceTheory.sig := .app "pair" [m0, m199] (by decide)
private def m215 : Value sourceTheory.sig := .app "pair" [m94, m214] (by decide)
private def m216 : Value sourceTheory.sig := .app "pair" [m70, m213] (by decide)
private def m217 : Value sourceTheory.sig := .app "pair" [m72, m195] (by decide)
private def m218 : Value sourceTheory.sig := .app "pair" [m72, m217] (by decide)
private def m219 : Value sourceTheory.sig := .app "union" [m218, m192] (by decide)
private def m220 : Value sourceTheory.sig := .app "union" [m216, m219] (by decide)
private def m221 : Value sourceTheory.sig := .app "pair" [m220, m199] (by decide)
private def m222 : Value sourceTheory.sig := .app "pair" [m69, m221] (by decide)
private def m223 : Value sourceTheory.sig := .app "pair" [m61, m222] (by decide)
private def m224 : Value sourceTheory.sig := .app "h" [m223] (by decide)
private def m225 : Value sourceTheory.sig := .app "hmac" [m224, m176] (by decide)
private def m226 : Value sourceTheory.sig := .app "pair" [m0, m225] (by decide)
private def m227 : Value sourceTheory.sig := .app "pair" [m72, m226] (by decide)
private def m228 : Value sourceTheory.sig := .app "union" [m216, m192] (by decide)
private def m229 : Value sourceTheory.sig := .fresh 44
private def m230 : Value sourceTheory.sig := .fresh 56
private def m231 : Value sourceTheory.sig := .fresh 83
private def m232 : Value sourceTheory.sig := .fresh 66
private def m233 : Value sourceTheory.sig := .fresh 133
private def m234 : Value sourceTheory.sig := .fresh 139

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.signatures (RootReducer.powers
    (GroundAC.extend (GroundAC.extend (RootReducer.pairing (by decide +kernel) (by decide +kernel))
      "union" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered)
      "mult" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered)
    (by decide +kernel)) (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "?version",
    send sourceTheory m0,
    publicName sourceTheory "?ax",
    send sourceTheory m1,
    publicName sourceTheory "Algorithms",
    construct sourceTheory "pair" [m0, m1] (by decide +kernel),
    construct sourceTheory "pair" [m2, m3] (by decide +kernel),
    send sourceTheory m4,
    publicName sourceTheory "Encap_Ack_GetCertificate",
    construct sourceTheory "pair" [m5, m0] (by decide +kernel),
    send sourceTheory m6,
    publicName sourceTheory "Encap_Ack",
    construct sourceTheory "pair" [m7, m0] (by decide +kernel),
    send sourceTheory m8,
    publicName sourceTheory "?CR",
    send sourceTheory m9,
    publicName sourceTheory "Capabilities",
    construct sourceTheory "pair" [m0, m9] (by decide +kernel),
    construct sourceTheory "pair" [m10, m11] (by decide +kernel),
    send sourceTheory m12,
    publicName sourceTheory "?C",
    send sourceTheory m13,
    publicName sourceTheory "?v1",
    publicName sourceTheory "?v2",
    construct sourceTheory "pair" [m14, m15] (by decide +kernel),
    send sourceTheory m16,
    publicName sourceTheory "?a1",
    publicName sourceTheory "?a2",
    construct sourceTheory "pair" [m17, m18] (by decide +kernel),
    send sourceTheory m19,
    publicName sourceTheory "?v1.1",
    publicName sourceTheory "?v2.1",
    construct sourceTheory "pair" [m20, m21] (by decide +kernel),
    send sourceTheory m22,
    publicName sourceTheory "Version",
    construct sourceTheory "pair" [m23, m22] (by decide +kernel),
    send sourceTheory m24,
    publicName sourceTheory "?a1.1",
    publicName sourceTheory "?a2.1",
    construct sourceTheory "pair" [m25, m26] (by decide +kernel),
    send sourceTheory m27,
    publicName sourceTheory "Negotiate_Algorithms",
    construct sourceTheory "pair" [m0, m19] (by decide +kernel),
    construct sourceTheory "pair" [m28, m29] (by decide +kernel),
    send sourceTheory m30,
    publicName sourceTheory "Get_Capabilities",
    construct sourceTheory "pair" [m0, m13] (by decide +kernel),
    construct sourceTheory "pair" [m31, m32] (by decide +kernel),
    send sourceTheory m33,
    publicName sourceTheory "Get_Version",
    publicName sourceTheory "1",
    construct sourceTheory "pair" [m34, m35] (by decide +kernel),
    send sourceTheory m36,
    fresh sourceTheory 32,
    fresh sourceTheory 33,
    -- createDevice
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("measure", 33), ("oid", 32)],
        messages := [("a1", m17), ("a2", m18), ("capabilities", m13), ("v1", m14), ("v2", m15)] },
    fresh sourceTheory 38,
    fresh sourceTheory 39,
    -- createDevice
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("measure", 39), ("oid", 38)],
        messages := [("a1", m25), ("a2", m26), ("capabilities", m9), ("v1", m20), ("v2", m21)] },
    fresh sourceTheory 44,
    -- I_Version_FirstRequest
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("oid", 32), ("oidR", 38), ("tid", 44)],
        messages := [("A", m19), ("AR", m27), ("C", m13), ("CR", m9), ("V", m16), ("VR", m22)] },
    -- I_Capabilities_Request
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("oid", 32), ("oidR", 38), ("tid", 44)],
        messages := [("A", m19), ("C", m13), ("V", m16), ("VCATranscript", m44), ("VR", m22), ("optionsTranscript", m37), ("trash1", m37), ("trash2", m37), ("vx", m0)] },
    -- I_Algorithms_Request
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("oid", 32), ("oidR", 38), ("tid", 44)],
        messages := [("A", m19), ("C", m13), ("CR", m9), ("V", m16), ("VCATranscript", m49), ("optionsTranscript", m37), ("vx", m0)] },
    -- I_Algorithms_ProcessResponse
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("oid", 32), ("oidR", 38), ("tid", 44)],
        messages := [("A", m19), ("C", m13), ("V", m16), ("VCATranscript", m55), ("ax", m1), ("optionsTranscript", m37), ("vx", m0)] },
    fresh sourceTheory 56,
    -- R_Version_FirstResponse
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("oid", 38), ("oidI", 32), ("tid", 56)],
        messages := [("A", m27), ("AI", m19), ("C", m9), ("CI", m13), ("V", m22), ("VI", m16)] },
    -- R_Capabilities_Response
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("oid", 38), ("oidI", 32), ("tid", 56)],
        messages := [("A", m27), ("C", m9), ("CI", m13), ("V", m22), ("VCATranscript", m58), ("optionsTranscript", m37), ("vx", m0)] },
    -- R_Algorithms_Response
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("oid", 38), ("oidI", 32), ("tid", 56)],
        messages := [("A", m27), ("AI", m19), ("C", m9), ("V", m22), ("VCATranscript", m59), ("ax", m1), ("optionsTranscript", m37), ("vx", m0)] },
    fresh sourceTheory 66,
    -- R_Spawn_new_PK_Session
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("oidI", 32), ("oidR", 38), ("sid", 66), ("tidR", 56)],
        messages := [("AR", m27), ("CR", m9), ("VCATranscriptR", m61), ("VR", m22), ("axR", m1), ("digestI", m37), ("optionsTranscriptR", m37), ("pubKI", m37), ("version", m0)] },
    fresh sourceTheory 70,
    -- CreateRootCert
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 70)] },
    fresh sourceTheory 75,
    -- A_getCertHonest
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("ltk", 75), ("oid", 38), ("rootkey", 70)],
        messages := [("A", m27), ("C", m9), ("V", m22)] },
    observe sourceTheory m68,
    send sourceTheory m68,
    fresh sourceTheory 83,
    -- I_Spawn_new_PK_Session
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("oidI", 32), ("oidR", 38), ("rootkey", 70), ("sid", 83), ("tidI", 44)],
        messages := [("AI", m19), ("CI", m13), ("VCATranscriptI", m61), ("VI", m16), ("axI", m1), ("digestR", m37), ("in_pkR", m63), ("optionsTranscriptI", m37), ("somePKR", m37), ("version", m0)] },
    fresh sourceTheory 87,
    fresh sourceTheory 88,
    fresh sourceTheory 89,
    -- I_KE_Request
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
        fresh := [("initSessionId", 89), ("newPrivKey", 88), ("nonce", 87), ("oidI", 32), ("oidR", 38), ("sid", 83), ("tid", 44)],
        messages := [("VCATrancriptI", m61), ("digestR", m69), ("gke", m37), ("messageTranscript", m77), ("pkR", m63), ("version", m0)] },
    observe sourceTheory m87,
    send sourceTheory m87,
    fresh sourceTheory 95,
    -- A_getCertHonest
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("ltk", 95), ("oid", 32), ("rootkey", 70)],
        messages := [("A", m19), ("C", m13), ("V", m16)] },
    publicName sourceTheory "Deliver_Encap_Digest",
    observe sourceTheory m93,
    construct sourceTheory "snd" [m93] (by decide +kernel),
    construct sourceTheory "pair" [m0, m92] (by decide +kernel),
    construct sourceTheory "pair" [m94, m95] (by decide +kernel),
    send sourceTheory m96,
    fresh sourceTheory 103,
    fresh sourceTheory 104,
    fresh sourceTheory 105,
    -- R_KE_Response
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("ltkR", 75), ("oidI", 32), ("oidR", 38), ("respNonce", 103), ("respPrivKey", 105), ("respSessionId", 104), ("sid", 66), ("tidR", 56)],
        messages := [("VCATrancript", m61), ("certR", m67), ("gke", m37), ("initSessionId", m79), ("ker", m37), ("messageTranscript", m97), ("nonce", m80), ("publicKey", m83), ("somedigestI", m37), ("somepkI", m37), ("version", m0)] },
    observe sourceTheory m148,
    send sourceTheory m184,
    -- I_KE_ProcessAndVerify
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("initSessionId", 89), ("ltkR", 75), ("oidI", 32), ("oidR", 38), ("privKey", 88), ("sid", 83), ("tid", 44)],
        messages := [("K1_Transcript_HMAC", m170), ("K1_Transcript_Sign", m155), ("VCATrancriptI", m61), ("digest", m69), ("in_finished_key", m176), ("messageTranscript", m186), ("respNonce", m100), ("respPublicKey", m102), ("respSessionId", m98), ("rsp", m37), ("somepkR", m63), ("version", m0)] },
    -- I_DeliverEncap_SendDigest
    GroundBindings.protocolStep sourceTheory 21 (by decide) {
        fresh := [("initSessionId", 89), ("ltkI", 95), ("oidI", 32), ("oidR", 38), ("privKey", 88), ("sid", 83), ("tid", 44)],
        messages := [("VCATranscript", m61), ("bindSid", m187), ("certI", m92), ("digest", m69), ("handshake_secret", m174), ("init_finished_key", m190), ("messageTranscript", m194), ("resp_finished_key", m176), ("somepkR", m63), ("version", m0)] },
    -- I_DeliverEncap_SendCertificate
    GroundBindings.protocolStep sourceTheory 23 (by decide) {
        fresh := [("initSessionId", 89), ("ltkI", 95), ("oidI", 32), ("oidR", 38), ("privKey", 88), ("sid", 83), ("tid", 44)],
        messages := [("VCATranscript", m61), ("bindSid", m187), ("certI", m92), ("digest", m69), ("handshake_secret", m174), ("init_finished_key", m190), ("messageTranscript", m194), ("resp_finished_key", m176), ("somepkR", m63), ("version", m0)] },
    -- I_FinishMutualAuth_Request
    GroundBindings.protocolStep sourceTheory 27 (by decide) {
        fresh := [("initSessionId", 89), ("ltkI", 95), ("oidI", 32), ("oidR", 38), ("privKey", 88), ("sid", 83), ("tid", 44)],
        messages := [("VCATranscript", m61), ("bindSid", m187), ("certI", m92), ("digest", m69), ("handshake_secret", m174), ("init_finished_key", m190), ("messageTranscript", m192), ("resp_finished_key", m176), ("somepkR", m63), ("version", m0)] },
    observe sourceTheory m213,
    send sourceTheory m213,
    observe sourceTheory m215,
    send sourceTheory m215,
    -- R_EncapsResponseAck_RecvDigestGetCertificate
    GroundBindings.protocolStep sourceTheory 22 (by decide) {
        fresh := [("oidI", 32), ("oidR", 38), ("sid", 66), ("tidR", 56)],
        messages := [("VCATrancript", m61), ("bindSid", m187), ("digest_init", m199), ("handshake_secret", m174), ("init_finished_key", m190), ("messageTranscript", m194), ("resp_finished_key", m176), ("somedigestI", m37), ("somepkI", m37), ("version", m0)] },
    -- R_EncapsResponseAck_RecvCertificate
    GroundBindings.protocolStep sourceTheory 24 (by decide) {
        fresh := [("ltkI", 95), ("oidI", 32), ("oidR", 38), ("rootKey", 70), ("sid", 66), ("tidR", 56)],
        messages := [("AR", m27), ("CR", m9), ("VCATrancript", m61), ("VR", m22), ("bindSid", m187), ("digest_init", m199), ("handshake_secret", m174), ("init_finished_key", m190), ("messageTranscript", m194), ("resp_finished_key", m176), ("someVCATranscriptR", m61), ("somealg", m1), ("somedigestI", m37), ("someoptionsTranscriptR", m37), ("somepkI", m37), ("somepubKI", m37), ("version", m0)] },
    fresh sourceTheory 133,
    -- R_FinishMutualAuth_Response
    GroundBindings.protocolStep sourceTheory 28 (by decide) {
        fresh := [("kuid", 133), ("ltkI", 95), ("ltkR", 75), ("oidI", 32), ("oidR", 38), ("sid", 66), ("tidR", 56)],
        messages := [("K2_Transcript_HMAC", m208), ("K2_Transcript_sign", m202), ("VCATrancript", m61), ("bindSid", m187), ("certR", m67), ("digest_init", m199), ("handshake_secret", m174), ("in_finished_key", m190), ("init_finished_key", m190), ("messageTranscript", m192), ("resp_finished_key", m176), ("somepkI", m89), ("version", m0)] },
    observe sourceTheory m227,
    send sourceTheory m227,
    fresh sourceTheory 139,
    -- I_FinishMutualAuth_ProcessAndVerify
    GroundBindings.protocolStep sourceTheory 29 (by decide) {
        fresh := [("initSessionId", 89), ("kuid", 139), ("ltkI", 95), ("oidI", 32), ("oidR", 38), ("privKey", 88), ("sid", 83), ("tid", 44)],
        messages := [("K1_Transcript_HMAC", m223), ("VCATranscript", m61), ("bindSid", m187), ("certI", m92), ("digestR", m69), ("handshake_secret", m174), ("in_finished_key", m176), ("init_finished_key", m190), ("messageTranscript", m228), ("resp_finished_key", m176), ("somepkR", m63), ("version", m0)] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_CurrentThreadI {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CurrentThreadI" xs q) :
    (q = 61 ∧ xs = [cls m229.term, cls m90.term, cls m64.term]) ∨
    (q = 62 ∧ xs = [cls m229.term, cls m90.term, cls m64.term]) ∨
    (q = 63 ∧ xs = [cls m229.term, cls m90.term, cls m64.term]) ∨
    (q = 64 ∧ xs = [cls m229.term, cls m90.term, cls m64.term]) ∨
    (q = 78 ∧ xs = [cls m229.term, cls m90.term, cls m64.term]) ∨
    (q = 82 ∧ xs = [cls m229.term, cls m90.term, cls m64.term]) ∨
    (q = 99 ∧ xs = [cls m229.term, cls m90.term, cls m64.term]) ∨
    (q = 100 ∧ xs = [cls m229.term, cls m90.term, cls m64.term]) ∨
    (q = 101 ∧ xs = [cls m229.term, cls m90.term, cls m64.term]) ∨
    (q = 102 ∧ xs = [cls m229.term, cls m90.term, cls m64.term]) ∨
    (q = 114 ∧ xs = [cls m229.term, cls m90.term, cls m64.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(61, [m229.term, m90.term, m64.term]), (62, [m229.term, m90.term, m64.term]), (63, [m229.term, m90.term, m64.term]), (64, [m229.term, m90.term, m64.term]), (78, [m229.term, m90.term, m64.term]), (82, [m229.term, m90.term, m64.term]), (99, [m229.term, m90.term, m64.term]), (100, [m229.term, m90.term, m64.term]), (101, [m229.term, m90.term, m64.term]), (102, [m229.term, m90.term, m64.term]), (114, [m229.term, m90.term, m64.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))))))))

private theorem possibilities_CurrentThreadR {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CurrentThreadR" xs q) :
    (q = 66 ∧ xs = [cls m230.term, cls m90.term, cls m64.term]) ∨
    (q = 67 ∧ xs = [cls m230.term, cls m90.term, cls m64.term]) ∨
    (q = 68 ∧ xs = [cls m230.term, cls m90.term, cls m64.term]) ∨
    (q = 70 ∧ xs = [cls m230.term, cls m90.term, cls m64.term]) ∨
    (q = 96 ∧ xs = [cls m230.term, cls m90.term, cls m64.term]) ∨
    (q = 107 ∧ xs = [cls m230.term, cls m90.term, cls m64.term]) ∨
    (q = 108 ∧ xs = [cls m230.term, cls m90.term, cls m64.term]) ∨
    (q = 110 ∧ xs = [cls m230.term, cls m90.term, cls m64.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(66, [m230.term, m90.term, m64.term]), (67, [m230.term, m90.term, m64.term]), (68, [m230.term, m90.term, m64.term]), (70, [m230.term, m90.term, m64.term]), (96, [m230.term, m90.term, m64.term]), (107, [m230.term, m90.term, m64.term]), (108, [m230.term, m90.term, m64.term]), (110, [m230.term, m90.term, m64.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))))

private theorem possibilities_IStartKEX {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "IStartKEX" xs q) :
    (q = 78 ∧ xs = [cls m231.term, cls m229.term, cls m90.term, cls m64.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(78, [m231.term, m229.term, m90.term, m64.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_InitReachVCA {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "InitReachVCA" xs q) :
    (q = 64 ∧ xs = [cls m229.term, cls m90.term, cls m64.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(64, [m229.term, m90.term, m64.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_KeyUpdate {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "KeyUpdate" xs q) :
    (q = 110 ∧ xs = [cls m230.term, cls m232.term, cls m233.term]) ∨
    (q = 114 ∧ xs = [cls m229.term, cls m231.term, cls m234.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(110, [m230.term, m232.term, m233.term]), (114, [m229.term, m231.term, m234.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_OneCert {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OneCert" xs q) :
    (q = 74 ∧ xs = [cls m64.term]) ∨
    (q = 86 ∧ xs = [cls m90.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(74, [m64.term]), (86, [m90.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_RStartKEX {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RStartKEX" xs q) :
    (q = 70 ∧ xs = [cls m232.term, cls m230.term, cls m90.term, cls m64.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(70, [m232.term, m230.term, m90.term, m64.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ReceiveInitCertificate {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ReceiveInitCertificate" xs q) :
    (q = 108 ∧ xs = [cls m232.term, cls m230.term, cls m90.term, cls m64.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(108, [m232.term, m230.term, m90.term, m64.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ReceiveKeyExchange {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ReceiveKeyExchange" xs q) :
    (q = 99 ∧ xs = [cls m231.term, cls m229.term, cls m90.term, cls m64.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(99, [m231.term, m229.term, m90.term, m64.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ReceivedEncapsulatedDigest {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ReceivedEncapsulatedDigest" xs q) :
    (q = 107 ∧ xs = [cls m232.term, cls m230.term, cls m90.term, cls m64.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(107, [m232.term, m230.term, m90.term, m64.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RespFinishMutualAuth1 {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RespFinishMutualAuth1" xs q) :
    (q = 110 ∧ xs = [cls m232.term, cls m230.term, cls m90.term, cls m64.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(110, [m232.term, m230.term, m90.term, m64.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RespReachVCA {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RespReachVCA" xs q) :
    (q = 68 ∧ xs = [cls m230.term, cls m90.term, cls m64.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(68, [m230.term, m90.term, m64.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RootOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RootOnce" xs q) :
    (q = 72 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(72, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_SendEncapsulatedCertificate {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "SendEncapsulatedCertificate" xs q) :
    (q = 101 ∧ xs = [cls m231.term, cls m229.term, cls m90.term, cls m64.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(101, [m231.term, m229.term, m90.term, m64.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_SendKEResponse {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "SendKEResponse" xs q) :
    (q = 96 ∧ xs = [cls m232.term, cls m230.term, cls m90.term, cls m64.term, cls m98.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(96, [m232.term, m230.term, m90.term, m64.term, m98.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_StartKeyExchange {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "StartKeyExchange" xs q) :
    (q = 82 ∧ xs = [cls m231.term, cls m229.term, cls m90.term, cls m64.term, cls m79.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(82, [m231.term, m229.term, m90.term, m64.term, m79.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_StartThreadI {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "StartThreadI" xs q) :
    (q = 61 ∧ xs = [cls m229.term, cls m90.term, cls m64.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(61, [m229.term, m90.term, m64.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem law_OneSharedPK : Models sourceTheory.sig (actionsTrace witness) spdm_kex.OneSharedPK.deep := by
  intro θ _
  change (∀ (msg_idI : Message), InDomain sourceTheory.sig .msg msg_idI → (∀ (msg_idR : Message), InDomain sourceTheory.sig .msg msg_idR → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OneSharePK" [cls msg_idI, cls msg_idR] time_i) ∧ (observed "OneSharePK" [cls msg_idI, cls msg_idR] time_j)) → (time_i = time_j))))))
  intro msg_idI _ msg_idR _ time_i time_j
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_OneCertificate : Models sourceTheory.sig (actionsTrace witness) spdm_kex.OneCertificate.deep := by
  intro θ _
  change (∀ (msg_id : Message), InDomain sourceTheory.sig .msg msg_id → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OneCert" [cls msg_id] time_i) ∧ (observed "OneCert" [cls msg_id] time_j)) → (time_i = time_j)))))
  intro msg_id _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_OneCert h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_OneCert h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m90.term ≠ cls m64.term :=
    distinctFreeMessages m90.term m64.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_SingleRootCert : Models sourceTheory.sig (actionsTrace witness) spdm_kex.SingleRootCert.deep := by
  intro θ _
  change (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "RootOnce" [] time_i) ∧ (observed "RootOnce" [] time_j)) → (time_i = time_j))))
  intro time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_RootOnce h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_RootOnce h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_ResUniqueThreadsInit : Models sourceTheory.sig (actionsTrace witness) spdm_kex.ResUniqueThreadsInit.deep := by
  intro θ _
  change (∀ (msg_tid : Message), InDomain sourceTheory.sig .msg msg_tid → (∀ (msg_oidI : Message), InDomain sourceTheory.sig .msg msg_oidI → (∀ (msg_oidR : Message), InDomain sourceTheory.sig .msg msg_oidR → (∀ (msg_oidI2 : Message), InDomain sourceTheory.sig .msg msg_oidI2 → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "CurrentThreadI" [cls msg_tid, cls msg_oidI, cls msg_oidR] time_i) ∧ (observed "CurrentThreadI" [cls msg_tid, cls msg_oidI2, cls msg_oidR2] time_j)) → ((EqE sourceTheory.sig.equations msg_oidI msg_oidI2) ∧ (EqE sourceTheory.sig.equations msg_oidR msg_oidR2))))))))))
  intro msg_tid _ msg_oidI _ msg_oidR _ msg_oidI2 _ msg_oidR2 _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_CurrentThreadI h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_CurrentThreadI h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_ResUniqueThreadsResp : Models sourceTheory.sig (actionsTrace witness) spdm_kex.ResUniqueThreadsResp.deep := by
  intro θ _
  change (∀ (msg_tid : Message), InDomain sourceTheory.sig .msg msg_tid → (∀ (msg_oidI : Message), InDomain sourceTheory.sig .msg msg_oidI → (∀ (msg_oidI2 : Message), InDomain sourceTheory.sig .msg msg_oidI2 → (∀ (msg_oidR : Message), InDomain sourceTheory.sig .msg msg_oidR → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "CurrentThreadR" [cls msg_tid, cls msg_oidI, cls msg_oidR] time_i) ∧ (observed "CurrentThreadR" [cls msg_tid, cls msg_oidI2, cls msg_oidR2] time_j)) → ((EqE sourceTheory.sig.equations msg_oidR msg_oidR2) ∧ (EqE sourceTheory.sig.equations msg_oidI msg_oidI2))))))))))
  intro msg_tid _ msg_oidI _ msg_oidI2 _ msg_oidR _ msg_oidR2 _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_CurrentThreadR h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_CurrentThreadR h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_resetGetVersionInit : Models sourceTheory.sig (actionsTrace witness) spdm_kex.resetGetVersionInit.deep := by
  intro θ _
  change (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_oidI : Message), InDomain sourceTheory.sig .msg msg_oidI → (∀ (msg_oidR : Message), InDomain sourceTheory.sig .msg msg_oidR → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "StartThreadI" [cls msg_tid1, cls msg_oidI, cls msg_oidR] time_i) ∧ ((observed "StartThreadI" [cls msg_tid2, cls msg_oidI, cls msg_oidR] time_j) ∧ (time_i < time_j))) → (∀ (time_k : Rat), (((observed "CurrentThreadI" [cls msg_tid1, cls msg_oidI, cls msg_oidR] time_k) ∧ (time_j < time_k)) → False)))))))))
  intro msg_tid1 _ msg_tid2 _ msg_oidI _ msg_oidR _ time_i time_j
  rintro ⟨h0, ⟨h1, h2⟩⟩
  intro time_k
  rintro ⟨h3, h4⟩
  have rows_h0 := possibilities_StartThreadI h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_StartThreadI h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have rows_h3 := possibilities_CurrentThreadI h3
  simp only [List.cons.injEq, and_true] at rows_h3
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_updateKey : Models sourceTheory.sig (actionsTrace witness) spdm_kex.updateKey.deep := by
  intro θ _
  change (∀ (msg_tid : Message), InDomain sourceTheory.sig .msg msg_tid → (∀ (msg_sid : Message), InDomain sourceTheory.sig .msg msg_sid → (∀ (msg_kuid1 : Message), InDomain sourceTheory.sig .msg msg_kuid1 → (∀ (msg_kuid2 : Message), InDomain sourceTheory.sig .msg msg_kuid2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "KeyUpdate" [cls msg_tid, cls msg_sid, cls msg_kuid1] time_i) ∧ ((observed "KeyUpdate" [cls msg_tid, cls msg_sid, cls msg_kuid2] time_j) ∧ (time_i < time_j))) → (∀ (time_k : Rat), (((observed "CurrentKey" [cls msg_tid, cls msg_sid, cls msg_kuid1] time_k) ∧ (time_j < time_k)) → False)))))))))
  intro msg_tid _ msg_sid _ msg_kuid1 _ msg_kuid2 _ time_i time_j
  rintro ⟨h0, ⟨h1, h2⟩⟩
  intro time_k
  rintro ⟨h3, h4⟩
  exact (absent (steps := witness) (f := _) (by rfl) h3).elim

private theorem law_singleKeyUpdate : Models sourceTheory.sig (actionsTrace witness) spdm_kex.singleKeyUpdate.deep := by
  intro θ _
  change (∀ (msg_tid : Message), InDomain sourceTheory.sig .msg msg_tid → (∀ (msg_sid : Message), InDomain sourceTheory.sig .msg msg_sid → (∀ (msg_kuid : Message), InDomain sourceTheory.sig .msg msg_kuid → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyOnce" [cls msg_tid, cls msg_sid, cls msg_kuid] time_i) ∧ (observed "OnlyOnce" [cls msg_tid, cls msg_sid, cls msg_kuid] time_j)) → (time_i = time_j)))))))
  intro msg_tid _ msg_sid _ msg_kuid _ time_i time_j
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_rep_endSession : Models sourceTheory.sig (actionsTrace witness) spdm_kex.rep_endSession.deep := by
  intro θ _
  change (∀ (msg_tid : Message), InDomain sourceTheory.sig .msg msg_tid → (∀ (msg_sid : Message), InDomain sourceTheory.sig .msg msg_sid → (∀ (msg_oidI : Message), InDomain sourceTheory.sig .msg msg_oidI → (∀ (msg_oidR : Message), InDomain sourceTheory.sig .msg msg_oidR → (∀ (time_i : Rat), ((observed "RespEndSession" [cls msg_sid, cls msg_tid, cls msg_oidI, cls msg_oidR] time_i) → (¬ (∃ (time_j : Rat), ((observed "CurrentSesion" [cls msg_tid, cls msg_sid] time_j) ∧ (time_i < time_j))))))))))
  intro msg_tid _ msg_sid _ msg_oidI _ msg_oidR _ time_i
  rintro h0
  rintro ⟨time_j, ⟨h1, h2⟩⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_init_endSession : Models sourceTheory.sig (actionsTrace witness) spdm_kex.init_endSession.deep := by
  intro θ _
  change (∀ (msg_tid : Message), InDomain sourceTheory.sig .msg msg_tid → (∀ (msg_sid : Message), InDomain sourceTheory.sig .msg msg_sid → (∀ (msg_oidI : Message), InDomain sourceTheory.sig .msg msg_oidI → (∀ (msg_oidR : Message), InDomain sourceTheory.sig .msg msg_oidR → (∀ (time_i : Rat), ((observed "InitEndSession" [cls msg_sid, cls msg_tid, cls msg_oidI, cls msg_oidR] time_i) → (¬ (∃ (time_j : Rat), ((observed "CurrentSesion" [cls msg_tid, cls msg_sid] time_j) ∧ (time_i < time_j))))))))))
  intro msg_tid _ msg_sid _ msg_oidI _ msg_oidR _ time_i
  rintro h0
  rintro ⟨time_j, ⟨h1, h2⟩⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_equality : Models sourceTheory.sig (actionsTrace witness) spdm_kex.equality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Eq" [cls msg_x, cls msg_y] time_i) → (EqE sourceTheory.sig.equations msg_x msg_y)))))
  intro x _ y _ t seen
  exact equality_of_rows rep witness "Eq" (by decide +kernel) x y t seen

private theorem law_inequality : Models sourceTheory.sig (actionsTrace witness) spdm_kex.inequality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Neq" [cls msg_x, cls msg_y] time_i) → (¬ (EqE sourceTheory.sig.equations msg_x msg_y))))))
  intro msg_x _ msg_y _ time_i
  rintro h0
  rintro h1
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [spdm_kex.OneSharedPK.deep, spdm_kex.OneCertificate.deep, spdm_kex.SingleRootCert.deep, spdm_kex.ResUniqueThreadsInit.deep, spdm_kex.ResUniqueThreadsResp.deep, spdm_kex.resetGetVersionInit.deep, spdm_kex.updateKey.deep, spdm_kex.singleKeyUpdate.deep, spdm_kex.rep_endSession.deep, spdm_kex.init_endSession.deep, spdm_kex.equality.deep, spdm_kex.inequality.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact law_OneSharedPK
  · exact law_OneCertificate
  · exact law_SingleRootCert
  · exact law_ResUniqueThreadsInit
  · exact law_ResUniqueThreadsResp
  · exact law_resetGetVersionInit
  · exact law_updateKey
  · exact law_singleKeyUpdate
  · exact law_rep_endSession
  · exact law_init_endSession
  · exact law_equality
  · exact law_inequality

theorem proof : spdm_kex.can_reach_end_mutualAuth_resp := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m231.term, m231.built, m232.term, m232.built, m229.term, m229.built, m230.term, m230.built, m90.term, m90.built, m64.term, m64.built, m79.term, m79.built, m98.term, m98.built, 64, 82, 99, 68, 96, 107, 108, 110,
    ⟨⟨64, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.head _))))⟩, ⟨⟨82, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩, ⟨⟨99, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.head _))))⟩, ⟨⟨68, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩, ⟨⟨96, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩, ⟨⟨107, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.head _))))⟩, ⟨⟨108, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.head _))))⟩, ⟨⟨110, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩, ⟨(by decide : (64 : Rat) < 82), ⟨(by decide : (82 : Rat) < 99), ⟨(by decide : (68 : Rat) < 96), ⟨(by decide : (96 : Rat) < 107), ⟨(by decide : (107 : Rat) < 108), ⟨(by decide : (108 : Rat) < 110), ⟨(by rintro ⟨_, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by
      change (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_oidI1 : Message), InDomain sourceTheory.sig .msg msg_oidI1 → (∀ (msg_oidI2 : Message), InDomain sourceTheory.sig .msg msg_oidI2 → (∀ (msg_oidR1 : Message), InDomain sourceTheory.sig .msg msg_oidR1 → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "RespReachVCA" [cls msg_tid1, cls msg_oidI1, cls msg_oidR1] time_x) ∧ (observed "RespReachVCA" [cls msg_tid2, cls msg_oidI2, cls msg_oidR2] time_y)) → (time_x = time_y))))))))))
      intro msg_tid1 _ msg_tid2 _ msg_oidI1 _ msg_oidI2 _ msg_oidR1 _ msg_oidR2 _ time_x time_y
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_RespReachVCA h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_RespReachVCA h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_oid1 : Message), InDomain sourceTheory.sig .msg msg_oid1 → (∀ (msg_oid2 : Message), InDomain sourceTheory.sig .msg msg_oid2 → (∀ (msg_oidR1 : Message), InDomain sourceTheory.sig .msg msg_oidR1 → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "InitReachVCA" [cls msg_tid1, cls msg_oid1, cls msg_oidR1] time_x) ∧ (observed "InitReachVCA" [cls msg_tid2, cls msg_oid2, cls msg_oidR2] time_y)) → (time_x = time_y))))))))))
      intro msg_tid1 _ msg_tid2 _ msg_oid1 _ msg_oid2 _ msg_oidR1 _ msg_oidR2 _ time_x time_y
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_InitReachVCA h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_InitReachVCA h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_oid1 : Message), InDomain sourceTheory.sig .msg msg_oid1 → (∀ (msg_oid2 : Message), InDomain sourceTheory.sig .msg msg_oid2 → (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_oidR1 : Message), InDomain sourceTheory.sig .msg msg_oidR1 → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "RStartKEX" [cls msg_sid1, cls msg_tid1, cls msg_oid1, cls msg_oidR1] time_x) ∧ (observed "RStartKEX" [cls msg_sid2, cls msg_tid2, cls msg_oid2, cls msg_oidR2] time_y)) → (time_x = time_y))))))))))))
      intro msg_sid1 _ msg_sid2 _ msg_oid1 _ msg_oid2 _ msg_tid1 _ msg_tid2 _ msg_oidR1 _ msg_oidR2 _ time_x time_y
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_RStartKEX h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_RStartKEX h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_oid1 : Message), InDomain sourceTheory.sig .msg msg_oid1 → (∀ (msg_oid2 : Message), InDomain sourceTheory.sig .msg msg_oid2 → (∀ (msg_oidR1 : Message), InDomain sourceTheory.sig .msg msg_oidR1 → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (msg_s1 : Message), InDomain sourceTheory.sig .msg msg_s1 → (∀ (msg_s2 : Message), InDomain sourceTheory.sig .msg msg_s2 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "SendKEResponse" [cls msg_sid1, cls msg_tid1, cls msg_oid1, cls msg_oidR1, cls msg_s1] time_x) ∧ (observed "SendKEResponse" [cls msg_sid2, cls msg_tid2, cls msg_oid2, cls msg_oidR2, cls msg_s2] time_y)) → (time_x = time_y))))))))))))))
      intro msg_sid1 _ msg_sid2 _ msg_tid1 _ msg_tid2 _ msg_oid1 _ msg_oid2 _ msg_oidR1 _ msg_oidR2 _ msg_s1 _ msg_s2 _ time_x time_y
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_SendKEResponse h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_SendKEResponse h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_oid1 : Message), InDomain sourceTheory.sig .msg msg_oid1 → (∀ (msg_oid2 : Message), InDomain sourceTheory.sig .msg msg_oid2 → (∀ (msg_oidR1 : Message), InDomain sourceTheory.sig .msg msg_oidR1 → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "StartFinishKE" [cls msg_sid1, cls msg_tid1, cls msg_oid1, cls msg_oidR1] time_x) ∧ (observed "StartFinishKE" [cls msg_sid2, cls msg_tid2, cls msg_oid2, cls msg_oidR2] time_y)) → (time_x = time_y))))))))))))
      intro msg_sid1 _ msg_sid2 _ msg_tid1 _ msg_tid2 _ msg_oid1 _ msg_oid2 _ msg_oidR1 _ msg_oidR2 _ time_x time_y
      rintro ⟨h0, h1⟩
      exact (absent (steps := witness) (f := _) (by rfl) h0).elim), ⟨(by
      change (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_oid1 : Message), InDomain sourceTheory.sig .msg msg_oid1 → (∀ (msg_oid2 : Message), InDomain sourceTheory.sig .msg msg_oid2 → (∀ (msg_oidR1 : Message), InDomain sourceTheory.sig .msg msg_oidR1 → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "IStartKEX" [cls msg_sid1, cls msg_tid1, cls msg_oid1, cls msg_oidR1] time_x) ∧ (observed "IStartKEX" [cls msg_sid2, cls msg_tid2, cls msg_oid2, cls msg_oidR2] time_y)) → (time_x = time_y))))))))))))
      intro msg_sid1 _ msg_sid2 _ msg_tid1 _ msg_tid2 _ msg_oid1 _ msg_oid2 _ msg_oidR1 _ msg_oidR2 _ time_x time_y
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_IStartKEX h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_IStartKEX h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_oid1 : Message), InDomain sourceTheory.sig .msg msg_oid1 → (∀ (msg_oid2 : Message), InDomain sourceTheory.sig .msg msg_oid2 → (∀ (msg_oidR1 : Message), InDomain sourceTheory.sig .msg msg_oidR1 → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "ReceiveKeyExchange" [cls msg_sid1, cls msg_tid1, cls msg_oid1, cls msg_oidR1] time_x) ∧ (observed "ReceiveKeyExchange" [cls msg_sid2, cls msg_tid2, cls msg_oid2, cls msg_oidR2] time_y)) → (time_x = time_y))))))))))))
      intro msg_sid1 _ msg_sid2 _ msg_tid1 _ msg_tid2 _ msg_oid1 _ msg_oid2 _ msg_oidR1 _ msg_oidR2 _ time_x time_y
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_ReceiveKeyExchange h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_ReceiveKeyExchange h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_oid1 : Message), InDomain sourceTheory.sig .msg msg_oid1 → (∀ (msg_oid2 : Message), InDomain sourceTheory.sig .msg msg_oid2 → (∀ (msg_oidR1 : Message), InDomain sourceTheory.sig .msg msg_oidR1 → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "ReceivedEncapsulatedDigest" [cls msg_sid1, cls msg_tid1, cls msg_oid1, cls msg_oidR1] time_x) ∧ (observed "ReceivedEncapsulatedDigest" [cls msg_sid2, cls msg_tid2, cls msg_oid2, cls msg_oidR2] time_y)) → (time_x = time_y))))))))))))
      intro msg_sid1 _ msg_sid2 _ msg_tid1 _ msg_tid2 _ msg_oid1 _ msg_oid2 _ msg_oidR1 _ msg_oidR2 _ time_x time_y
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_ReceivedEncapsulatedDigest h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_ReceivedEncapsulatedDigest h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_oid1 : Message), InDomain sourceTheory.sig .msg msg_oid1 → (∀ (msg_oid2 : Message), InDomain sourceTheory.sig .msg msg_oid2 → (∀ (msg_oidR1 : Message), InDomain sourceTheory.sig .msg msg_oidR1 → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "ReceiveInitCertificate" [cls msg_sid1, cls msg_tid1, cls msg_oid1, cls msg_oidR1] time_x) ∧ (observed "ReceiveInitCertificate" [cls msg_sid2, cls msg_tid2, cls msg_oid2, cls msg_oidR2] time_y)) → (time_x = time_y))))))))))))
      intro msg_sid1 _ msg_sid2 _ msg_tid1 _ msg_tid2 _ msg_oid1 _ msg_oid2 _ msg_oidR1 _ msg_oidR2 _ time_x time_y
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_ReceiveInitCertificate h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_ReceiveInitCertificate h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), (by
      change (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_oid1 : Message), InDomain sourceTheory.sig .msg msg_oid1 → (∀ (msg_oid2 : Message), InDomain sourceTheory.sig .msg msg_oid2 → (∀ (msg_oidR1 : Message), InDomain sourceTheory.sig .msg msg_oidR1 → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "SendEncapsulatedCertificate" [cls msg_sid1, cls msg_tid1, cls msg_oid1, cls msg_oidR1] time_x) ∧ (observed "SendEncapsulatedCertificate" [cls msg_sid2, cls msg_tid2, cls msg_oid2, cls msg_oidR2] time_y)) → (time_x = time_y))))))))))))
      intro msg_sid1 _ msg_sid2 _ msg_tid1 _ msg_tid2 _ msg_oid1 _ msg_oid2 _ msg_oidR1 _ msg_oidR2 _ time_x time_y
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_SendEncapsulatedCertificate h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_SendEncapsulatedCertificate h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end spdm_kex.can_reach_end_mutualAuth_resp
