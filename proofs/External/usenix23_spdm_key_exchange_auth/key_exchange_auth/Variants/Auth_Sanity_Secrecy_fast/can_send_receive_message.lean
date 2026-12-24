import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.Trace
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality

namespace spdm_kex.can_send_receive_message
open Tamarin.Semantics GroundExecution
open spdm_kex

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := spdm_kex.deep

private def m0 : Value sourceTheory.sig := .pub "?version"
private def m1 : Value sourceTheory.sig := .pub "?C"
private def m2 : Value sourceTheory.sig := .pub "?v1.1"
private def m3 : Value sourceTheory.sig := .pub "?v2.1"
private def m4 : Value sourceTheory.sig := .app "pair" [m2, m3] (by decide)
private def m5 : Value sourceTheory.sig := .pub "?a1"
private def m6 : Value sourceTheory.sig := .pub "?a2"
private def m7 : Value sourceTheory.sig := .app "pair" [m5, m6] (by decide)
private def m8 : Value sourceTheory.sig := .pub "?CR"
private def m9 : Value sourceTheory.sig := .pub "?v1"
private def m10 : Value sourceTheory.sig := .pub "?v2"
private def m11 : Value sourceTheory.sig := .app "pair" [m9, m10] (by decide)
private def m12 : Value sourceTheory.sig := .pub "?a1.1"
private def m13 : Value sourceTheory.sig := .pub "?a2.1"
private def m14 : Value sourceTheory.sig := .app "pair" [m12, m13] (by decide)
private def m15 : Value sourceTheory.sig := .pub "?axI"
private def m16 : Value sourceTheory.sig := .pub "Algorithms"
private def m17 : Value sourceTheory.sig := .app "pair" [m0, m15] (by decide)
private def m18 : Value sourceTheory.sig := .app "pair" [m16, m17] (by decide)
private def m19 : Value sourceTheory.sig := .pub "Capabilities"
private def m20 : Value sourceTheory.sig := .app "pair" [m0, m8] (by decide)
private def m21 : Value sourceTheory.sig := .app "pair" [m19, m20] (by decide)
private def m22 : Value sourceTheory.sig := .pub "Version"
private def m23 : Value sourceTheory.sig := .app "pair" [m22, m11] (by decide)
private def m24 : Value sourceTheory.sig := .pub "Negotiate_Algorithms"
private def m25 : Value sourceTheory.sig := .app "pair" [m0, m7] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m24, m25] (by decide)
private def m27 : Value sourceTheory.sig := .pub "Get_Capabilities"
private def m28 : Value sourceTheory.sig := .app "pair" [m0, m1] (by decide)
private def m29 : Value sourceTheory.sig := .app "pair" [m27, m28] (by decide)
private def m30 : Value sourceTheory.sig := .pub "Get_Version"
private def m31 : Value sourceTheory.sig := .pub "1"
private def m32 : Value sourceTheory.sig := .app "pair" [m30, m31] (by decide)
private def m33 : Value sourceTheory.sig := .pub "NULL"
private def m34 : Value sourceTheory.sig := .app "pair" [m16, m33] (by decide)
private def m35 : Value sourceTheory.sig := .app "pair" [m19, m33] (by decide)
private def m36 : Value sourceTheory.sig := .app "pair" [m30, m32] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m24, m33] (by decide)
private def m38 : Value sourceTheory.sig := .app "union" [m36, m37] (by decide)
private def m39 : Value sourceTheory.sig := .app "union" [m35, m38] (by decide)
private def m40 : Value sourceTheory.sig := .app "union" [m34, m39] (by decide)
private def m41 : Value sourceTheory.sig := .app "pair" [m27, m29] (by decide)
private def m42 : Value sourceTheory.sig := .app "pair" [m22, m23] (by decide)
private def m43 : Value sourceTheory.sig := .app "union" [m36, m42] (by decide)
private def m44 : Value sourceTheory.sig := .app "union" [m41, m43] (by decide)
private def m45 : Value sourceTheory.sig := .app "union" [m34, m44] (by decide)
private def m46 : Value sourceTheory.sig := .app "pair" [m19, m21] (by decide)
private def m47 : Value sourceTheory.sig := .app "pair" [m24, m26] (by decide)
private def m48 : Value sourceTheory.sig := .app "union" [m47, m42] (by decide)
private def m49 : Value sourceTheory.sig := .app "union" [m36, m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "union" [m41, m49] (by decide)
private def m51 : Value sourceTheory.sig := .app "union" [m46, m50] (by decide)
private def m52 : Value sourceTheory.sig := .app "union" [m37, m42] (by decide)
private def m53 : Value sourceTheory.sig := .app "union" [m36, m52] (by decide)
private def m54 : Value sourceTheory.sig := .app "union" [m34, m53] (by decide)
private def m55 : Value sourceTheory.sig := .app "union" [m46, m44] (by decide)
private def m56 : Value sourceTheory.sig := .app "pair" [m16, m18] (by decide)
private def m57 : Value sourceTheory.sig := .app "union" [m56, m51] (by decide)
private def m58 : Value sourceTheory.sig := .fresh 71
private def m59 : Value sourceTheory.sig := .app "pk" [m58] (by decide)
private def m60 : Value sourceTheory.sig := .fresh 28
private def m61 : Value sourceTheory.sig := .app "pair" [m60, m59] (by decide)
private def m62 : Value sourceTheory.sig := .fresh 66
private def m63 : Value sourceTheory.sig := .app "sign" [m61, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "pair" [m59, m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "h" [m63] (by decide)
private def m66 : Value sourceTheory.sig := .pub "Finish"
private def m67 : Value sourceTheory.sig := .app "pair" [m66, m33] (by decide)
private def m68 : Value sourceTheory.sig := .pub "Finish_Rsp"
private def m69 : Value sourceTheory.sig := .app "pair" [m68, m33] (by decide)
private def m70 : Value sourceTheory.sig := .pub "Key_Exchange_Resp"
private def m71 : Value sourceTheory.sig := .app "pair" [m70, m33] (by decide)
private def m72 : Value sourceTheory.sig := .app "union" [m69, m71] (by decide)
private def m73 : Value sourceTheory.sig := .app "union" [m67, m72] (by decide)
private def m74 : Value sourceTheory.sig := .pub "Get_Key_Exchange"
private def m75 : Value sourceTheory.sig := .fresh 91
private def m76 : Value sourceTheory.sig := .fresh 89
private def m77 : Value sourceTheory.sig := .pub "g"
private def m78 : Value sourceTheory.sig := .fresh 90
private def m79 : Value sourceTheory.sig := .app "exp" [m77, m78] (by decide)
private def m80 : Value sourceTheory.sig := .app "pair" [m76, m79] (by decide)
private def m81 : Value sourceTheory.sig := .app "pair" [m75, m80] (by decide)
private def m82 : Value sourceTheory.sig := .app "pair" [m0, m81] (by decide)
private def m83 : Value sourceTheory.sig := .app "pair" [m74, m82] (by decide)
private def m84 : Value sourceTheory.sig := .app "union" [m67, m69] (by decide)
private def m85 : Value sourceTheory.sig := .fresh 98
private def m86 : Value sourceTheory.sig := .pub "No_Mutual_auth"
private def m87 : Value sourceTheory.sig := .fresh 97
private def m88 : Value sourceTheory.sig := .fresh 99
private def m89 : Value sourceTheory.sig := .app "exp" [m77, m88] (by decide)
private def m90 : Value sourceTheory.sig := .pub "Key_Exchange_Resp_Signing"
private def m91 : Value sourceTheory.sig := .app "pair" [m74, m83] (by decide)
private def m92 : Value sourceTheory.sig := .app "pair" [m33, m33] (by decide)
private def m93 : Value sourceTheory.sig := .app "pair" [m89, m92] (by decide)
private def m94 : Value sourceTheory.sig := .app "pair" [m87, m93] (by decide)
private def m95 : Value sourceTheory.sig := .app "pair" [m86, m94] (by decide)
private def m96 : Value sourceTheory.sig := .app "pair" [m85, m95] (by decide)
private def m97 : Value sourceTheory.sig := .app "pair" [m0, m96] (by decide)
private def m98 : Value sourceTheory.sig := .app "pair" [m70, m97] (by decide)
private def m99 : Value sourceTheory.sig := .app "pair" [m70, m98] (by decide)
private def m100 : Value sourceTheory.sig := .app "union" [m99, m84] (by decide)
private def m101 : Value sourceTheory.sig := .app "union" [m91, m100] (by decide)
private def m102 : Value sourceTheory.sig := .app "pair" [m65, m101] (by decide)
private def m103 : Value sourceTheory.sig := .app "pair" [m57, m102] (by decide)
private def m104 : Value sourceTheory.sig := .app "pair" [m90, m103] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m0, m104] (by decide)
private def m106 : Value sourceTheory.sig := .app "h" [m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "sign" [m106, m58] (by decide)
private def m108 : Value sourceTheory.sig := .app "pair" [m107, m33] (by decide)
private def m109 : Value sourceTheory.sig := .app "pair" [m89, m108] (by decide)
private def m110 : Value sourceTheory.sig := .app "pair" [m87, m109] (by decide)
private def m111 : Value sourceTheory.sig := .app "pair" [m86, m110] (by decide)
private def m112 : Value sourceTheory.sig := .app "pair" [m85, m111] (by decide)
private def m113 : Value sourceTheory.sig := .app "pair" [m0, m112] (by decide)
private def m114 : Value sourceTheory.sig := .app "pair" [m70, m113] (by decide)
private def m115 : Value sourceTheory.sig := .app "pair" [m70, m114] (by decide)
private def m116 : Value sourceTheory.sig := .app "union" [m115, m84] (by decide)
private def m117 : Value sourceTheory.sig := .app "union" [m91, m116] (by decide)
private def m118 : Value sourceTheory.sig := .app "pair" [m65, m117] (by decide)
private def m119 : Value sourceTheory.sig := .app "pair" [m57, m118] (by decide)
private def m120 : Value sourceTheory.sig := .app "h" [m119] (by decide)
private def m121 : Value sourceTheory.sig := .app "exp" [m79, m88] (by decide)
private def m122 : Value sourceTheory.sig := .pub "salt_o"
private def m123 : Value sourceTheory.sig := .app "hmac" [m121, m122] (by decide)
private def m124 : Value sourceTheory.sig := .pub "resp_hs_data"
private def m125 : Value sourceTheory.sig := .app "hkdf" [m123, m120, m124] (by decide)
private def m126 : Value sourceTheory.sig := .pub "finished"
private def m127 : Value sourceTheory.sig := .app "hkdf" [m125, m0, m126] (by decide)
private def m128 : Value sourceTheory.sig := .app "hmac" [m120, m127] (by decide)
private def m129 : Value sourceTheory.sig := .app "pair" [m107, m128] (by decide)
private def m130 : Value sourceTheory.sig := .app "pair" [m89, m129] (by decide)
private def m131 : Value sourceTheory.sig := .app "pair" [m87, m130] (by decide)
private def m132 : Value sourceTheory.sig := .app "pair" [m86, m131] (by decide)
private def m133 : Value sourceTheory.sig := .app "pair" [m85, m132] (by decide)
private def m134 : Value sourceTheory.sig := .app "pair" [m0, m133] (by decide)
private def m135 : Value sourceTheory.sig := .app "pair" [m70, m134] (by decide)
private def m136 : Value sourceTheory.sig := .app "union" [m91, m99] (by decide)
private def m137 : Value sourceTheory.sig := .app "union" [m69, m136] (by decide)
private def m138 : Value sourceTheory.sig := .app "union" [m67, m137] (by decide)
private def m139 : Value sourceTheory.sig := .app "pair" [m65, m138] (by decide)
private def m140 : Value sourceTheory.sig := .app "pair" [m57, m139] (by decide)
private def m141 : Value sourceTheory.sig := .app "pair" [m90, m140] (by decide)
private def m142 : Value sourceTheory.sig := .app "pair" [m0, m141] (by decide)
private def m143 : Value sourceTheory.sig := .app "h" [m142] (by decide)
private def m144 : Value sourceTheory.sig := .app "sign" [m143, m58] (by decide)
private def m145 : Value sourceTheory.sig := .app "pair" [m144, m33] (by decide)
private def m146 : Value sourceTheory.sig := .app "pair" [m89, m145] (by decide)
private def m147 : Value sourceTheory.sig := .app "pair" [m87, m146] (by decide)
private def m148 : Value sourceTheory.sig := .app "pair" [m86, m147] (by decide)
private def m149 : Value sourceTheory.sig := .app "pair" [m85, m148] (by decide)
private def m150 : Value sourceTheory.sig := .app "pair" [m0, m149] (by decide)
private def m151 : Value sourceTheory.sig := .app "pair" [m70, m150] (by decide)
private def m152 : Value sourceTheory.sig := .app "pair" [m70, m151] (by decide)
private def m153 : Value sourceTheory.sig := .app "union" [m91, m152] (by decide)
private def m154 : Value sourceTheory.sig := .app "union" [m69, m153] (by decide)
private def m155 : Value sourceTheory.sig := .app "union" [m67, m154] (by decide)
private def m156 : Value sourceTheory.sig := .app "pair" [m65, m155] (by decide)
private def m157 : Value sourceTheory.sig := .app "pair" [m57, m156] (by decide)
private def m158 : Value sourceTheory.sig := .app "h" [m157] (by decide)
private def m159 : Value sourceTheory.sig := .app "mult" [m78, m88] (by decide)
private def m160 : Value sourceTheory.sig := .app "exp" [m77, m159] (by decide)
private def m161 : Value sourceTheory.sig := .app "hmac" [m160, m122] (by decide)
private def m162 : Value sourceTheory.sig := .app "hkdf" [m161, m158, m124] (by decide)
private def m163 : Value sourceTheory.sig := .app "hkdf" [m162, m0, m126] (by decide)
private def m164 : Value sourceTheory.sig := .app "hmac" [m158, m163] (by decide)
private def m165 : Value sourceTheory.sig := .app "pair" [m144, m164] (by decide)
private def m166 : Value sourceTheory.sig := .app "pair" [m89, m165] (by decide)
private def m167 : Value sourceTheory.sig := .app "pair" [m87, m166] (by decide)
private def m168 : Value sourceTheory.sig := .app "pair" [m86, m167] (by decide)
private def m169 : Value sourceTheory.sig := .app "pair" [m85, m168] (by decide)
private def m170 : Value sourceTheory.sig := .app "pair" [m0, m169] (by decide)
private def m171 : Value sourceTheory.sig := .app "pair" [m70, m170] (by decide)
private def m172 : Value sourceTheory.sig := .app "union" [m69, m91] (by decide)
private def m173 : Value sourceTheory.sig := .app "union" [m67, m172] (by decide)
private def m174 : Value sourceTheory.sig := .app "sid" [m75, m85] (by decide)
private def m175 : Value sourceTheory.sig := .pub "init_hs_data"
private def m176 : Value sourceTheory.sig := .app "hkdf" [m161, m158, m175] (by decide)
private def m177 : Value sourceTheory.sig := .app "hkdf" [m176, m0, m126] (by decide)
private def m178 : Value sourceTheory.sig := .app "pair" [m70, m171] (by decide)
private def m179 : Value sourceTheory.sig := .app "union" [m91, m178] (by decide)
private def m180 : Value sourceTheory.sig := .app "union" [m69, m179] (by decide)
private def m181 : Value sourceTheory.sig := .app "pair" [m0, m33] (by decide)
private def m182 : Value sourceTheory.sig := .app "pair" [m66, m181] (by decide)
private def m183 : Value sourceTheory.sig := .app "pair" [m66, m182] (by decide)
private def m184 : Value sourceTheory.sig := .app "union" [m183, m180] (by decide)
private def m185 : Value sourceTheory.sig := .app "pair" [m65, m184] (by decide)
private def m186 : Value sourceTheory.sig := .app "pair" [m57, m185] (by decide)
private def m187 : Value sourceTheory.sig := .app "h" [m186] (by decide)
private def m188 : Value sourceTheory.sig := .app "hmac" [m187, m177] (by decide)
private def m189 : Value sourceTheory.sig := .app "pair" [m0, m188] (by decide)
private def m190 : Value sourceTheory.sig := .app "pair" [m66, m189] (by decide)
private def m191 : Value sourceTheory.sig := .app "pair" [m66, m190] (by decide)
private def m192 : Value sourceTheory.sig := .app "pair" [m68, m181] (by decide)
private def m193 : Value sourceTheory.sig := .app "union" [m192, m179] (by decide)
private def m194 : Value sourceTheory.sig := .app "union" [m191, m193] (by decide)
private def m195 : Value sourceTheory.sig := .app "pair" [m65, m194] (by decide)
private def m196 : Value sourceTheory.sig := .app "pair" [m57, m195] (by decide)
private def m197 : Value sourceTheory.sig := .app "h" [m196] (by decide)
private def m198 : Value sourceTheory.sig := .app "hmac" [m197, m163] (by decide)
private def m199 : Value sourceTheory.sig := .app "pair" [m0, m198] (by decide)
private def m200 : Value sourceTheory.sig := .app "pair" [m68, m199] (by decide)
private def m201 : Value sourceTheory.sig := .fresh 34
private def m202 : Value sourceTheory.sig := .fresh 77
private def m203 : Value sourceTheory.sig := .app "pk" [m202] (by decide)
private def m204 : Value sourceTheory.sig := .app "pair" [m201, m203] (by decide)
private def m205 : Value sourceTheory.sig := .app "sign" [m204, m62] (by decide)
private def m206 : Value sourceTheory.sig := .app "union" [m191, m179] (by decide)
private def m207 : Value sourceTheory.sig := .pub "derived"
private def m208 : Value sourceTheory.sig := .app "hkdf" [m161, m0, m207] (by decide)
private def m209 : Value sourceTheory.sig := .pub "0_filled"
private def m210 : Value sourceTheory.sig := .app "hmac" [m208, m209] (by decide)
private def m211 : Value sourceTheory.sig := .app "pair" [m68, m200] (by decide)
private def m212 : Value sourceTheory.sig := .app "union" [m211, m179] (by decide)
private def m213 : Value sourceTheory.sig := .app "union" [m191, m212] (by decide)
private def m214 : Value sourceTheory.sig := .pub "resp_app_data"
private def m215 : Value sourceTheory.sig := .app "hkdf" [m210, m213, m214] (by decide)
private def m216 : Value sourceTheory.sig := .pub "key"
private def m217 : Value sourceTheory.sig := .app "hkdf" [m215, m0, m216] (by decide)
private def m218 : Value sourceTheory.sig := .pub "init_app_data"
private def m219 : Value sourceTheory.sig := .app "hkdf" [m210, m213, m218] (by decide)
private def m220 : Value sourceTheory.sig := .app "hkdf" [m219, m0, m216] (by decide)
private def m221 : Value sourceTheory.sig := .pub "Init"
private def m222 : Value sourceTheory.sig := .fresh 121
private def m223 : Value sourceTheory.sig := .app "senc" [m222, m220] (by decide)
private def m224 : Value sourceTheory.sig := .pub "Resp"
private def m225 : Value sourceTheory.sig := .fresh 40
private def m226 : Value sourceTheory.sig := .fresh 85
private def m227 : Value sourceTheory.sig := .fresh 118
private def m228 : Value sourceTheory.sig := .fresh 52
private def m229 : Value sourceTheory.sig := .fresh 62
private def m230 : Value sourceTheory.sig := .fresh 112

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.signatures (RootReducer.powers
    (GroundAC.extend (GroundAC.extend (RootReducer.pairing (by decide +kernel) (by decide +kernel))
      "union" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered)
      "mult" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered)
    (by decide +kernel)) (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "?version",
    send sourceTheory m0,
    publicName sourceTheory "?C",
    send sourceTheory m1,
    publicName sourceTheory "?v1.1",
    publicName sourceTheory "?v2.1",
    construct sourceTheory "pair" [m2, m3] (by decide +kernel),
    send sourceTheory m4,
    publicName sourceTheory "?a1",
    publicName sourceTheory "?a2",
    construct sourceTheory "pair" [m5, m6] (by decide +kernel),
    send sourceTheory m7,
    publicName sourceTheory "?CR",
    send sourceTheory m8,
    publicName sourceTheory "?v1",
    publicName sourceTheory "?v2",
    construct sourceTheory "pair" [m9, m10] (by decide +kernel),
    send sourceTheory m11,
    publicName sourceTheory "?a1.1",
    publicName sourceTheory "?a2.1",
    construct sourceTheory "pair" [m12, m13] (by decide +kernel),
    send sourceTheory m14,
    publicName sourceTheory "?axI",
    send sourceTheory m15,
    publicName sourceTheory "Algorithms",
    construct sourceTheory "pair" [m0, m15] (by decide +kernel),
    construct sourceTheory "pair" [m16, m17] (by decide +kernel),
    send sourceTheory m18,
    publicName sourceTheory "Capabilities",
    construct sourceTheory "pair" [m0, m8] (by decide +kernel),
    construct sourceTheory "pair" [m19, m20] (by decide +kernel),
    send sourceTheory m21,
    publicName sourceTheory "Version",
    construct sourceTheory "pair" [m22, m11] (by decide +kernel),
    send sourceTheory m23,
    publicName sourceTheory "Negotiate_Algorithms",
    construct sourceTheory "pair" [m0, m7] (by decide +kernel),
    construct sourceTheory "pair" [m24, m25] (by decide +kernel),
    send sourceTheory m26,
    publicName sourceTheory "Get_Capabilities",
    construct sourceTheory "pair" [m0, m1] (by decide +kernel),
    construct sourceTheory "pair" [m27, m28] (by decide +kernel),
    send sourceTheory m29,
    publicName sourceTheory "Get_Version",
    publicName sourceTheory "1",
    construct sourceTheory "pair" [m30, m31] (by decide +kernel),
    send sourceTheory m32,
    fresh sourceTheory 28,
    fresh sourceTheory 29,
    -- createDevice
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("measure", 29), ("oid", 28)],
        messages := [("a1", m12), ("a2", m13), ("capabilities", m8), ("v1", m9), ("v2", m10)] },
    fresh sourceTheory 34,
    fresh sourceTheory 35,
    -- createDevice
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("measure", 35), ("oid", 34)],
        messages := [("a1", m5), ("a2", m6), ("capabilities", m1), ("v1", m2), ("v2", m3)] },
    fresh sourceTheory 40,
    -- I_Version_FirstRequest
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("oid", 34), ("oidR", 28), ("tid", 40)],
        messages := [("A", m7), ("AR", m14), ("C", m1), ("CR", m8), ("V", m4), ("VR", m11)] },
    -- I_Capabilities_Request
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("oid", 34), ("oidR", 28), ("tid", 40)],
        messages := [("A", m7), ("C", m1), ("V", m4), ("VCATranscript", m40), ("VR", m11), ("optionsTranscript", m33), ("trash1", m33), ("trash2", m33), ("vx", m0)] },
    -- I_Algorithms_Request
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("oid", 34), ("oidR", 28), ("tid", 40)],
        messages := [("A", m7), ("C", m1), ("CR", m8), ("V", m4), ("VCATranscript", m45), ("optionsTranscript", m33), ("vx", m0)] },
    -- I_Algorithms_ProcessResponse
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("oid", 34), ("oidR", 28), ("tid", 40)],
        messages := [("A", m7), ("C", m1), ("V", m4), ("VCATranscript", m51), ("ax", m15), ("optionsTranscript", m33), ("vx", m0)] },
    fresh sourceTheory 52,
    -- R_Version_FirstResponse
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("oid", 28), ("oidI", 34), ("tid", 52)],
        messages := [("A", m14), ("AI", m7), ("C", m8), ("CI", m1), ("V", m11), ("VI", m4)] },
    -- R_Capabilities_Response
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("oid", 28), ("oidI", 34), ("tid", 52)],
        messages := [("A", m14), ("C", m8), ("CI", m1), ("V", m11), ("VCATranscript", m54), ("optionsTranscript", m33), ("vx", m0)] },
    -- R_Algorithms_Response
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("oid", 28), ("oidI", 34), ("tid", 52)],
        messages := [("A", m14), ("AI", m7), ("C", m8), ("V", m11), ("VCATranscript", m55), ("ax", m15), ("optionsTranscript", m33), ("vx", m0)] },
    fresh sourceTheory 62,
    -- R_Spawn_new_PK_Session
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("oidI", 34), ("oidR", 28), ("sid", 62), ("tidR", 52)],
        messages := [("AR", m14), ("CR", m8), ("VCATranscriptR", m57), ("VR", m11), ("axR", m15), ("digestI", m33), ("optionsTranscriptR", m33), ("pubKI", m33), ("version", m0)] },
    fresh sourceTheory 66,
    -- CreateRootCert
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 66)] },
    fresh sourceTheory 71,
    -- A_getCertHonest
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("ltk", 71), ("oid", 28), ("rootkey", 66)],
        messages := [("A", m14), ("C", m8), ("V", m11)] },
    fresh sourceTheory 77,
    -- A_getCertHonest
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("ltk", 77), ("oid", 34), ("rootkey", 66)],
        messages := [("A", m7), ("C", m1), ("V", m4)] },
    observe sourceTheory m64,
    send sourceTheory m64,
    fresh sourceTheory 85,
    -- I_Spawn_new_PK_Session
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("oidI", 34), ("oidR", 28), ("rootkey", 66), ("sid", 85), ("tidI", 40)],
        messages := [("AI", m7), ("CI", m1), ("VCATranscriptI", m57), ("VI", m4), ("axI", m15), ("digestR", m33), ("in_pkR", m59), ("optionsTranscriptI", m33), ("somePKR", m33), ("version", m0)] },
    fresh sourceTheory 89,
    fresh sourceTheory 90,
    fresh sourceTheory 91,
    -- I_KE_Request
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
        fresh := [("initSessionId", 91), ("newPrivKey", 90), ("nonce", 89), ("oidI", 34), ("oidR", 28), ("sid", 85), ("tid", 40)],
        messages := [("VCATrancriptI", m57), ("digestR", m65), ("gke", m33), ("messageTranscript", m73), ("pkR", m59), ("version", m0)] },
    observe sourceTheory m83,
    send sourceTheory m83,
    fresh sourceTheory 97,
    fresh sourceTheory 98,
    fresh sourceTheory 99,
    -- R_KE_Response
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("ltkR", 71), ("oidI", 34), ("oidR", 28), ("respNonce", 97), ("respPrivKey", 99), ("respSessionId", 98), ("sid", 62), ("tidR", 52)],
        messages := [("VCATrancript", m57), ("certR", m63), ("gke", m33), ("initSessionId", m75), ("ker", m33), ("messageTranscript", m84), ("nonce", m76), ("publicKey", m79), ("somedigestI", m33), ("somepkI", m33), ("version", m0)] },
    observe sourceTheory m135,
    send sourceTheory m171,
    -- I_KE_ProcessAndVerify
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("initSessionId", 91), ("ltkR", 71), ("oidI", 34), ("oidR", 28), ("privKey", 90), ("sid", 85), ("tid", 40)],
        messages := [("K1_Transcript_HMAC", m157), ("K1_Transcript_Sign", m142), ("VCATrancriptI", m57), ("digest", m65), ("in_finished_key", m163), ("messageTranscript", m173), ("respNonce", m87), ("respPublicKey", m89), ("respSessionId", m85), ("rsp", m33), ("somepkR", m59), ("version", m0)] },
    -- I_Finish_Request
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("initSessionId", 91), ("oidI", 34), ("oidR", 28), ("privKey", 90), ("sid", 85), ("tid", 40)],
        messages := [("VCATranscript", m57), ("bindSid", m174), ("digest", m65), ("f", m33), ("handshake_secret", m161), ("init_finished_key", m177), ("messageTranscript", m180), ("resp_finished_key", m163), ("somepkR", m59), ("version", m0)] },
    observe sourceTheory m190,
    send sourceTheory m190,
    fresh sourceTheory 112,
    -- R_Finish_Response
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
        fresh := [("kuid", 112), ("ltkR", 71), ("oidI", 34), ("oidR", 28), ("sid", 62), ("tidR", 52)],
        messages := [("K2_Transcript_HMAC", m186), ("VCATrancript", m57), ("bindSid", m174), ("certR", m63), ("handshake_secret", m161), ("in_finished_key", m177), ("init_finished_key", m177), ("messageTranscript", m179), ("resp_finished_key", m163), ("somedigestI", m33), ("somepkI", m33), ("version", m0)] },
    observe sourceTheory m200,
    send sourceTheory m200,
    fresh sourceTheory 118,
    -- I_Finish_ProcessAndVerify
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
        fresh := [("initSessionId", 91), ("kuid", 118), ("ltkI", 77), ("oidI", 34), ("oidR", 28), ("privKey", 90), ("sid", 85), ("tid", 40)],
        messages := [("K1_Transcript_HMAC", m196), ("VCATranscript", m57), ("bindSid", m174), ("certI", m205), ("digest", m65), ("handshake_secret", m161), ("in_finished_key", m163), ("init_finished_key", m177), ("messageTranscript", m206), ("resp_finished_key", m163), ("somepkR", m59), ("version", m0)] },
    fresh sourceTheory 121,
    -- Send_Message
    GroundBindings.protocolStep sourceTheory 30 (by decide) {
        fresh := [("kuid", 118), ("oidI", 34), ("oidR", 28), ("payload", 121), ("sid", 85), ("tid", 40)],
        messages := [("bindSid", m174), ("decrypt_key", m217), ("encrypt_key", m220), ("own_master_secret", m219), ("partner_master_secret", m215), ("role", m221), ("version", m0)] },
    observe sourceTheory m223,
    send sourceTheory m223,
    -- Receive_Message
    GroundBindings.protocolStep sourceTheory 31 (by decide) {
        fresh := [("kuid", 112), ("oidI", 34), ("oidR", 28), ("sid", 62), ("tid", 52)],
        messages := [("bindSid", m174), ("decrypt_key", m220), ("encrypt_key", m217), ("own_master_secret", m215), ("partner_master_secret", m219), ("payload", m222), ("role", m224), ("version", m0)] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_CurrentKey {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CurrentKey" xs q) :
    (q = 98 ∧ xs = [cls m225.term, cls m226.term, cls m227.term]) ∨
    (q = 101 ∧ xs = [cls m228.term, cls m229.term, cls m230.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(98, [m225.term, m226.term, m227.term]), (101, [m228.term, m229.term, m230.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_CurrentSesion {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CurrentSesion" xs q) :
    (q = 98 ∧ xs = [cls m225.term, cls m226.term]) ∨
    (q = 101 ∧ xs = [cls m228.term, cls m229.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(98, [m225.term, m226.term]), (101, [m228.term, m229.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_CurrentThreadI {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CurrentThreadI" xs q) :
    (q = 55 ∧ xs = [cls m225.term, cls m201.term, cls m60.term]) ∨
    (q = 56 ∧ xs = [cls m225.term, cls m201.term, cls m60.term]) ∨
    (q = 57 ∧ xs = [cls m225.term, cls m201.term, cls m60.term]) ∨
    (q = 58 ∧ xs = [cls m225.term, cls m201.term, cls m60.term]) ∨
    (q = 74 ∧ xs = [cls m225.term, cls m201.term, cls m60.term]) ∨
    (q = 78 ∧ xs = [cls m225.term, cls m201.term, cls m60.term]) ∨
    (q = 87 ∧ xs = [cls m225.term, cls m201.term, cls m60.term]) ∨
    (q = 88 ∧ xs = [cls m225.term, cls m201.term, cls m60.term]) ∨
    (q = 96 ∧ xs = [cls m225.term, cls m201.term, cls m60.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(55, [m225.term, m201.term, m60.term]), (56, [m225.term, m201.term, m60.term]), (57, [m225.term, m201.term, m60.term]), (58, [m225.term, m201.term, m60.term]), (74, [m225.term, m201.term, m60.term]), (78, [m225.term, m201.term, m60.term]), (87, [m225.term, m201.term, m60.term]), (88, [m225.term, m201.term, m60.term]), (96, [m225.term, m201.term, m60.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))))))

private theorem possibilities_CurrentThreadR {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CurrentThreadR" xs q) :
    (q = 60 ∧ xs = [cls m228.term, cls m201.term, cls m60.term]) ∨
    (q = 61 ∧ xs = [cls m228.term, cls m201.term, cls m60.term]) ∨
    (q = 62 ∧ xs = [cls m228.term, cls m201.term, cls m60.term]) ∨
    (q = 64 ∧ xs = [cls m228.term, cls m201.term, cls m60.term]) ∨
    (q = 84 ∧ xs = [cls m228.term, cls m201.term, cls m60.term]) ∨
    (q = 92 ∧ xs = [cls m228.term, cls m201.term, cls m60.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(60, [m228.term, m201.term, m60.term]), (61, [m228.term, m201.term, m60.term]), (62, [m228.term, m201.term, m60.term]), (64, [m228.term, m201.term, m60.term]), (84, [m228.term, m201.term, m60.term]), (92, [m228.term, m201.term, m60.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))

private theorem possibilities_IStartKEX {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "IStartKEX" xs q) :
    (q = 74 ∧ xs = [cls m226.term, cls m225.term, cls m201.term, cls m60.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(74, [m226.term, m225.term, m201.term, m60.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_InitReachVCA {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "InitReachVCA" xs q) :
    (q = 58 ∧ xs = [cls m225.term, cls m201.term, cls m60.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(58, [m225.term, m201.term, m60.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_KeyUpdate {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "KeyUpdate" xs q) :
    (q = 92 ∧ xs = [cls m228.term, cls m229.term, cls m230.term]) ∨
    (q = 96 ∧ xs = [cls m225.term, cls m226.term, cls m227.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(92, [m228.term, m229.term, m230.term]), (96, [m225.term, m226.term, m227.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_OneCert {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OneCert" xs q) :
    (q = 68 ∧ xs = [cls m60.term]) ∨
    (q = 70 ∧ xs = [cls m201.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(68, [m60.term]), (70, [m201.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_RStartKEX {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RStartKEX" xs q) :
    (q = 64 ∧ xs = [cls m229.term, cls m228.term, cls m201.term, cls m60.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(64, [m229.term, m228.term, m201.term, m60.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ReceiveFinish {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ReceiveFinish" xs q) :
    (q = 96 ∧ xs = [cls m226.term, cls m225.term, cls m201.term, cls m60.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(96, [m226.term, m225.term, m201.term, m60.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ReceiveKeyExchange {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ReceiveKeyExchange" xs q) :
    (q = 87 ∧ xs = [cls m226.term, cls m225.term, cls m201.term, cls m60.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(87, [m226.term, m225.term, m201.term, m60.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ReceiveMessage {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ReceiveMessage" xs q) :
    (q = 101 ∧ xs = [cls m229.term, cls m228.term, cls m201.term, cls m60.term, cls m174.term, cls m223.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(101, [m229.term, m228.term, m201.term, m60.term, m174.term, m223.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RespReachVCA {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RespReachVCA" xs q) :
    (q = 62 ∧ xs = [cls m228.term, cls m201.term, cls m60.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(62, [m228.term, m201.term, m60.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RootOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RootOnce" xs q) :
    (q = 66 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(66, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_SendKEResponse {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "SendKEResponse" xs q) :
    (q = 84 ∧ xs = [cls m229.term, cls m228.term, cls m201.term, cls m60.term, cls m85.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(84, [m229.term, m228.term, m201.term, m60.term, m85.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_SendMessage {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "SendMessage" xs q) :
    (q = 98 ∧ xs = [cls m226.term, cls m225.term, cls m201.term, cls m60.term, cls m174.term, cls m223.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(98, [m226.term, m225.term, m201.term, m60.term, m174.term, m223.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_StartFinishKE {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "StartFinishKE" xs q) :
    (q = 88 ∧ xs = [cls m226.term, cls m225.term, cls m201.term, cls m60.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(88, [m226.term, m225.term, m201.term, m60.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_StartThreadI {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "StartThreadI" xs q) :
    (q = 55 ∧ xs = [cls m225.term, cls m201.term, cls m60.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(55, [m225.term, m201.term, m60.term])] at hr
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
  have apart0 : cls m201.term ≠ cls m60.term :=
    distinctFreeMessages m201.term m60.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
  have rows_h0 := possibilities_KeyUpdate h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_KeyUpdate h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have rows_h3 := possibilities_CurrentKey h3
  simp only [List.cons.injEq, and_true] at rows_h3
  have apart0 : cls m227.term ≠ cls m230.term :=
    distinctFreeMessages m227.term m230.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls m226.term ≠ cls m229.term :=
    distinctFreeMessages m226.term m229.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart2 : cls m225.term ≠ cls m228.term :=
    distinctFreeMessages m225.term m228.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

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

theorem proof : spdm_kex.can_send_receive_message := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m226.term, m226.built, m229.term, m229.built, m225.term, m225.built, m228.term, m228.built, m201.term, m201.built, m60.term, m60.built, m174.term, m174.built, m223.term, m223.built, 98, 101,
    ⟨⟨98, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩, ⟨⟨101, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩, ⟨(by decide : (98 : Rat) < 101), ⟨(by rintro ⟨_, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by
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
      have rows_h0 := possibilities_StartFinishKE h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_StartFinishKE h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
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
      change (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_oid1 : Message), InDomain sourceTheory.sig .msg msg_oid1 → (∀ (msg_oid2 : Message), InDomain sourceTheory.sig .msg msg_oid2 → (∀ (msg_oidR1 : Message), InDomain sourceTheory.sig .msg msg_oidR1 → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "ReceiveFinish" [cls msg_sid1, cls msg_tid1, cls msg_oid1, cls msg_oidR1] time_x) ∧ (observed "ReceiveFinish" [cls msg_sid2, cls msg_tid2, cls msg_oid2, cls msg_oidR2] time_y)) → (time_x = time_y))))))))))))
      intro msg_sid1 _ msg_sid2 _ msg_tid1 _ msg_tid2 _ msg_oid1 _ msg_oid2 _ msg_oidR1 _ msg_oidR2 _ time_x time_y
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_ReceiveFinish h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_ReceiveFinish h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_oid1 : Message), InDomain sourceTheory.sig .msg msg_oid1 → (∀ (msg_oid2 : Message), InDomain sourceTheory.sig .msg msg_oid2 → (∀ (msg_oidR1 : Message), InDomain sourceTheory.sig .msg msg_oidR1 → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (msg_b1 : Message), InDomain sourceTheory.sig .msg msg_b1 → (∀ (msg_b2 : Message), InDomain sourceTheory.sig .msg msg_b2 → (∀ (msg_c1 : Message), InDomain sourceTheory.sig .msg msg_c1 → (∀ (msg_c2 : Message), InDomain sourceTheory.sig .msg msg_c2 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "ReceiveMessage" [cls msg_sid1, cls msg_tid1, cls msg_oid1, cls msg_oidR1, cls msg_b1, cls msg_c1] time_x) ∧ (observed "ReceiveMessage" [cls msg_sid2, cls msg_tid2, cls msg_oid2, cls msg_oidR2, cls msg_b2, cls msg_c2] time_y)) → (time_x = time_y))))))))))))))))
      intro msg_sid1 _ msg_sid2 _ msg_tid1 _ msg_tid2 _ msg_oid1 _ msg_oid2 _ msg_oidR1 _ msg_oidR2 _ msg_b1 _ msg_b2 _ msg_c1 _ msg_c2 _ time_x time_y
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_ReceiveMessage h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_ReceiveMessage h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_oid1 : Message), InDomain sourceTheory.sig .msg msg_oid1 → (∀ (msg_oid2 : Message), InDomain sourceTheory.sig .msg msg_oid2 → (∀ (msg_oidR1 : Message), InDomain sourceTheory.sig .msg msg_oidR1 → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (msg_b1 : Message), InDomain sourceTheory.sig .msg msg_b1 → (∀ (msg_b2 : Message), InDomain sourceTheory.sig .msg msg_b2 → (∀ (msg_c1 : Message), InDomain sourceTheory.sig .msg msg_c1 → (∀ (msg_c2 : Message), InDomain sourceTheory.sig .msg msg_c2 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "SendMessage" [cls msg_sid1, cls msg_tid1, cls msg_oid1, cls msg_oidR1, cls msg_b1, cls msg_c1] time_x) ∧ (observed "SendMessage" [cls msg_sid2, cls msg_tid2, cls msg_oid2, cls msg_oidR2, cls msg_b2, cls msg_c2] time_y)) → (time_x = time_y))))))))))))))))
      intro msg_sid1 _ msg_sid2 _ msg_tid1 _ msg_tid2 _ msg_oid1 _ msg_oid2 _ msg_oidR1 _ msg_oidR2 _ msg_b1 _ msg_b2 _ msg_c1 _ msg_c2 _ time_x time_y
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_SendMessage h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_SendMessage h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), (by
      change (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_oid1 : Message), InDomain sourceTheory.sig .msg msg_oid1 → (∀ (msg_oid2 : Message), InDomain sourceTheory.sig .msg msg_oid2 → (∀ (msg_oidR1 : Message), InDomain sourceTheory.sig .msg msg_oidR1 → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "RespFinishMutualAuth1" [cls msg_sid1, cls msg_tid1, cls msg_oid1, cls msg_oidR1] time_x) ∧ (observed "RespFinishMutualAuth1" [cls msg_sid2, cls msg_tid2, cls msg_oid2, cls msg_oidR2] time_y)) → (time_x = time_y))))))))))))
      intro msg_sid1 _ msg_sid2 _ msg_tid1 _ msg_tid2 _ msg_oid1 _ msg_oid2 _ msg_oidR1 _ msg_oidR2 _ time_x time_y
      rintro ⟨h0, h1⟩
      exact (absent (steps := witness) (f := _) (by rfl) h0).elim)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end spdm_kex.can_send_receive_message
