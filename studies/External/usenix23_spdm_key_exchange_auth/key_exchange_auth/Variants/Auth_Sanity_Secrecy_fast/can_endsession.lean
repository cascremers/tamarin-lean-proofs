import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.Trace
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality

namespace spdm_kex.can_endsession
open Tamarin.Semantics GroundExecution
open spdm_kex

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := spdm_kex.deep

private def m0 : Value sourceTheory.sig := .pub "?cipher"
private def m1 : Value sourceTheory.sig := .pub "?version"
private def m2 : Value sourceTheory.sig := .pub "?C"
private def m3 : Value sourceTheory.sig := .pub "?v1.1"
private def m4 : Value sourceTheory.sig := .pub "?v2.1"
private def m5 : Value sourceTheory.sig := .app "pair" [m3, m4] (by decide)
private def m6 : Value sourceTheory.sig := .pub "?a1"
private def m7 : Value sourceTheory.sig := .pub "?a2"
private def m8 : Value sourceTheory.sig := .app "pair" [m6, m7] (by decide)
private def m9 : Value sourceTheory.sig := .pub "?CR"
private def m10 : Value sourceTheory.sig := .pub "?v1"
private def m11 : Value sourceTheory.sig := .pub "?v2"
private def m12 : Value sourceTheory.sig := .app "pair" [m10, m11] (by decide)
private def m13 : Value sourceTheory.sig := .pub "?a1.1"
private def m14 : Value sourceTheory.sig := .pub "?a2.1"
private def m15 : Value sourceTheory.sig := .app "pair" [m13, m14] (by decide)
private def m16 : Value sourceTheory.sig := .pub "?axI"
private def m17 : Value sourceTheory.sig := .pub "Algorithms"
private def m18 : Value sourceTheory.sig := .app "pair" [m1, m16] (by decide)
private def m19 : Value sourceTheory.sig := .app "pair" [m17, m18] (by decide)
private def m20 : Value sourceTheory.sig := .pub "Capabilities"
private def m21 : Value sourceTheory.sig := .app "pair" [m1, m9] (by decide)
private def m22 : Value sourceTheory.sig := .app "pair" [m20, m21] (by decide)
private def m23 : Value sourceTheory.sig := .pub "Version"
private def m24 : Value sourceTheory.sig := .app "pair" [m23, m12] (by decide)
private def m25 : Value sourceTheory.sig := .pub "Negotiate_Algorithms"
private def m26 : Value sourceTheory.sig := .app "pair" [m1, m8] (by decide)
private def m27 : Value sourceTheory.sig := .app "pair" [m25, m26] (by decide)
private def m28 : Value sourceTheory.sig := .pub "Get_Capabilities"
private def m29 : Value sourceTheory.sig := .app "pair" [m1, m2] (by decide)
private def m30 : Value sourceTheory.sig := .app "pair" [m28, m29] (by decide)
private def m31 : Value sourceTheory.sig := .pub "Get_Version"
private def m32 : Value sourceTheory.sig := .pub "1"
private def m33 : Value sourceTheory.sig := .app "pair" [m31, m32] (by decide)
private def m34 : Value sourceTheory.sig := .pub "NULL"
private def m35 : Value sourceTheory.sig := .app "pair" [m17, m34] (by decide)
private def m36 : Value sourceTheory.sig := .app "pair" [m20, m34] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m31, m33] (by decide)
private def m38 : Value sourceTheory.sig := .app "pair" [m25, m34] (by decide)
private def m39 : Value sourceTheory.sig := .app "union" [m37, m38] (by decide)
private def m40 : Value sourceTheory.sig := .app "union" [m36, m39] (by decide)
private def m41 : Value sourceTheory.sig := .app "union" [m35, m40] (by decide)
private def m42 : Value sourceTheory.sig := .app "pair" [m28, m30] (by decide)
private def m43 : Value sourceTheory.sig := .app "pair" [m23, m24] (by decide)
private def m44 : Value sourceTheory.sig := .app "union" [m37, m43] (by decide)
private def m45 : Value sourceTheory.sig := .app "union" [m42, m44] (by decide)
private def m46 : Value sourceTheory.sig := .app "union" [m35, m45] (by decide)
private def m47 : Value sourceTheory.sig := .app "pair" [m20, m22] (by decide)
private def m48 : Value sourceTheory.sig := .app "pair" [m25, m27] (by decide)
private def m49 : Value sourceTheory.sig := .app "union" [m48, m43] (by decide)
private def m50 : Value sourceTheory.sig := .app "union" [m37, m49] (by decide)
private def m51 : Value sourceTheory.sig := .app "union" [m42, m50] (by decide)
private def m52 : Value sourceTheory.sig := .app "union" [m47, m51] (by decide)
private def m53 : Value sourceTheory.sig := .app "union" [m38, m43] (by decide)
private def m54 : Value sourceTheory.sig := .app "union" [m37, m53] (by decide)
private def m55 : Value sourceTheory.sig := .app "union" [m35, m54] (by decide)
private def m56 : Value sourceTheory.sig := .app "union" [m47, m45] (by decide)
private def m57 : Value sourceTheory.sig := .app "pair" [m17, m19] (by decide)
private def m58 : Value sourceTheory.sig := .app "union" [m57, m52] (by decide)
private def m59 : Value sourceTheory.sig := .fresh 73
private def m60 : Value sourceTheory.sig := .app "pk" [m59] (by decide)
private def m61 : Value sourceTheory.sig := .fresh 30
private def m62 : Value sourceTheory.sig := .app "pair" [m61, m60] (by decide)
private def m63 : Value sourceTheory.sig := .fresh 68
private def m64 : Value sourceTheory.sig := .app "sign" [m62, m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "pair" [m60, m64] (by decide)
private def m66 : Value sourceTheory.sig := .app "h" [m64] (by decide)
private def m67 : Value sourceTheory.sig := .pub "Finish"
private def m68 : Value sourceTheory.sig := .app "pair" [m67, m34] (by decide)
private def m69 : Value sourceTheory.sig := .pub "Finish_Rsp"
private def m70 : Value sourceTheory.sig := .app "pair" [m69, m34] (by decide)
private def m71 : Value sourceTheory.sig := .pub "Key_Exchange_Resp"
private def m72 : Value sourceTheory.sig := .app "pair" [m71, m34] (by decide)
private def m73 : Value sourceTheory.sig := .app "union" [m70, m72] (by decide)
private def m74 : Value sourceTheory.sig := .app "union" [m68, m73] (by decide)
private def m75 : Value sourceTheory.sig := .pub "Get_Key_Exchange"
private def m76 : Value sourceTheory.sig := .fresh 93
private def m77 : Value sourceTheory.sig := .fresh 91
private def m78 : Value sourceTheory.sig := .pub "g"
private def m79 : Value sourceTheory.sig := .fresh 92
private def m80 : Value sourceTheory.sig := .app "exp" [m78, m79] (by decide)
private def m81 : Value sourceTheory.sig := .app "pair" [m77, m80] (by decide)
private def m82 : Value sourceTheory.sig := .app "pair" [m76, m81] (by decide)
private def m83 : Value sourceTheory.sig := .app "pair" [m1, m82] (by decide)
private def m84 : Value sourceTheory.sig := .app "pair" [m75, m83] (by decide)
private def m85 : Value sourceTheory.sig := .app "union" [m68, m70] (by decide)
private def m86 : Value sourceTheory.sig := .fresh 100
private def m87 : Value sourceTheory.sig := .pub "No_Mutual_auth"
private def m88 : Value sourceTheory.sig := .fresh 99
private def m89 : Value sourceTheory.sig := .fresh 101
private def m90 : Value sourceTheory.sig := .app "exp" [m78, m89] (by decide)
private def m91 : Value sourceTheory.sig := .pub "Key_Exchange_Resp_Signing"
private def m92 : Value sourceTheory.sig := .app "pair" [m75, m84] (by decide)
private def m93 : Value sourceTheory.sig := .app "pair" [m34, m34] (by decide)
private def m94 : Value sourceTheory.sig := .app "pair" [m90, m93] (by decide)
private def m95 : Value sourceTheory.sig := .app "pair" [m88, m94] (by decide)
private def m96 : Value sourceTheory.sig := .app "pair" [m87, m95] (by decide)
private def m97 : Value sourceTheory.sig := .app "pair" [m86, m96] (by decide)
private def m98 : Value sourceTheory.sig := .app "pair" [m1, m97] (by decide)
private def m99 : Value sourceTheory.sig := .app "pair" [m71, m98] (by decide)
private def m100 : Value sourceTheory.sig := .app "pair" [m71, m99] (by decide)
private def m101 : Value sourceTheory.sig := .app "union" [m100, m85] (by decide)
private def m102 : Value sourceTheory.sig := .app "union" [m92, m101] (by decide)
private def m103 : Value sourceTheory.sig := .app "pair" [m66, m102] (by decide)
private def m104 : Value sourceTheory.sig := .app "pair" [m58, m103] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m91, m104] (by decide)
private def m106 : Value sourceTheory.sig := .app "pair" [m1, m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "h" [m106] (by decide)
private def m108 : Value sourceTheory.sig := .app "sign" [m107, m59] (by decide)
private def m109 : Value sourceTheory.sig := .app "pair" [m108, m34] (by decide)
private def m110 : Value sourceTheory.sig := .app "pair" [m90, m109] (by decide)
private def m111 : Value sourceTheory.sig := .app "pair" [m88, m110] (by decide)
private def m112 : Value sourceTheory.sig := .app "pair" [m87, m111] (by decide)
private def m113 : Value sourceTheory.sig := .app "pair" [m86, m112] (by decide)
private def m114 : Value sourceTheory.sig := .app "pair" [m1, m113] (by decide)
private def m115 : Value sourceTheory.sig := .app "pair" [m71, m114] (by decide)
private def m116 : Value sourceTheory.sig := .app "pair" [m71, m115] (by decide)
private def m117 : Value sourceTheory.sig := .app "union" [m116, m85] (by decide)
private def m118 : Value sourceTheory.sig := .app "union" [m92, m117] (by decide)
private def m119 : Value sourceTheory.sig := .app "pair" [m66, m118] (by decide)
private def m120 : Value sourceTheory.sig := .app "pair" [m58, m119] (by decide)
private def m121 : Value sourceTheory.sig := .app "h" [m120] (by decide)
private def m122 : Value sourceTheory.sig := .app "exp" [m80, m89] (by decide)
private def m123 : Value sourceTheory.sig := .pub "salt_o"
private def m124 : Value sourceTheory.sig := .app "hmac" [m122, m123] (by decide)
private def m125 : Value sourceTheory.sig := .pub "resp_hs_data"
private def m126 : Value sourceTheory.sig := .app "hkdf" [m124, m121, m125] (by decide)
private def m127 : Value sourceTheory.sig := .pub "finished"
private def m128 : Value sourceTheory.sig := .app "hkdf" [m126, m1, m127] (by decide)
private def m129 : Value sourceTheory.sig := .app "hmac" [m121, m128] (by decide)
private def m130 : Value sourceTheory.sig := .app "pair" [m108, m129] (by decide)
private def m131 : Value sourceTheory.sig := .app "pair" [m90, m130] (by decide)
private def m132 : Value sourceTheory.sig := .app "pair" [m88, m131] (by decide)
private def m133 : Value sourceTheory.sig := .app "pair" [m87, m132] (by decide)
private def m134 : Value sourceTheory.sig := .app "pair" [m86, m133] (by decide)
private def m135 : Value sourceTheory.sig := .app "pair" [m1, m134] (by decide)
private def m136 : Value sourceTheory.sig := .app "pair" [m71, m135] (by decide)
private def m137 : Value sourceTheory.sig := .app "union" [m92, m100] (by decide)
private def m138 : Value sourceTheory.sig := .app "union" [m70, m137] (by decide)
private def m139 : Value sourceTheory.sig := .app "union" [m68, m138] (by decide)
private def m140 : Value sourceTheory.sig := .app "pair" [m66, m139] (by decide)
private def m141 : Value sourceTheory.sig := .app "pair" [m58, m140] (by decide)
private def m142 : Value sourceTheory.sig := .app "pair" [m91, m141] (by decide)
private def m143 : Value sourceTheory.sig := .app "pair" [m1, m142] (by decide)
private def m144 : Value sourceTheory.sig := .app "h" [m143] (by decide)
private def m145 : Value sourceTheory.sig := .app "sign" [m144, m59] (by decide)
private def m146 : Value sourceTheory.sig := .app "pair" [m145, m34] (by decide)
private def m147 : Value sourceTheory.sig := .app "pair" [m90, m146] (by decide)
private def m148 : Value sourceTheory.sig := .app "pair" [m88, m147] (by decide)
private def m149 : Value sourceTheory.sig := .app "pair" [m87, m148] (by decide)
private def m150 : Value sourceTheory.sig := .app "pair" [m86, m149] (by decide)
private def m151 : Value sourceTheory.sig := .app "pair" [m1, m150] (by decide)
private def m152 : Value sourceTheory.sig := .app "pair" [m71, m151] (by decide)
private def m153 : Value sourceTheory.sig := .app "pair" [m71, m152] (by decide)
private def m154 : Value sourceTheory.sig := .app "union" [m92, m153] (by decide)
private def m155 : Value sourceTheory.sig := .app "union" [m70, m154] (by decide)
private def m156 : Value sourceTheory.sig := .app "union" [m68, m155] (by decide)
private def m157 : Value sourceTheory.sig := .app "pair" [m66, m156] (by decide)
private def m158 : Value sourceTheory.sig := .app "pair" [m58, m157] (by decide)
private def m159 : Value sourceTheory.sig := .app "h" [m158] (by decide)
private def m160 : Value sourceTheory.sig := .app "mult" [m79, m89] (by decide)
private def m161 : Value sourceTheory.sig := .app "exp" [m78, m160] (by decide)
private def m162 : Value sourceTheory.sig := .app "hmac" [m161, m123] (by decide)
private def m163 : Value sourceTheory.sig := .app "hkdf" [m162, m159, m125] (by decide)
private def m164 : Value sourceTheory.sig := .app "hkdf" [m163, m1, m127] (by decide)
private def m165 : Value sourceTheory.sig := .app "hmac" [m159, m164] (by decide)
private def m166 : Value sourceTheory.sig := .app "pair" [m145, m165] (by decide)
private def m167 : Value sourceTheory.sig := .app "pair" [m90, m166] (by decide)
private def m168 : Value sourceTheory.sig := .app "pair" [m88, m167] (by decide)
private def m169 : Value sourceTheory.sig := .app "pair" [m87, m168] (by decide)
private def m170 : Value sourceTheory.sig := .app "pair" [m86, m169] (by decide)
private def m171 : Value sourceTheory.sig := .app "pair" [m1, m170] (by decide)
private def m172 : Value sourceTheory.sig := .app "pair" [m71, m171] (by decide)
private def m173 : Value sourceTheory.sig := .app "union" [m70, m92] (by decide)
private def m174 : Value sourceTheory.sig := .app "union" [m68, m173] (by decide)
private def m175 : Value sourceTheory.sig := .app "sid" [m76, m86] (by decide)
private def m176 : Value sourceTheory.sig := .pub "init_hs_data"
private def m177 : Value sourceTheory.sig := .app "hkdf" [m162, m159, m176] (by decide)
private def m178 : Value sourceTheory.sig := .app "hkdf" [m177, m1, m127] (by decide)
private def m179 : Value sourceTheory.sig := .app "pair" [m71, m172] (by decide)
private def m180 : Value sourceTheory.sig := .app "union" [m92, m179] (by decide)
private def m181 : Value sourceTheory.sig := .app "union" [m70, m180] (by decide)
private def m182 : Value sourceTheory.sig := .app "pair" [m1, m34] (by decide)
private def m183 : Value sourceTheory.sig := .app "pair" [m67, m182] (by decide)
private def m184 : Value sourceTheory.sig := .app "pair" [m67, m183] (by decide)
private def m185 : Value sourceTheory.sig := .app "union" [m184, m181] (by decide)
private def m186 : Value sourceTheory.sig := .app "pair" [m66, m185] (by decide)
private def m187 : Value sourceTheory.sig := .app "pair" [m58, m186] (by decide)
private def m188 : Value sourceTheory.sig := .app "h" [m187] (by decide)
private def m189 : Value sourceTheory.sig := .app "hmac" [m188, m178] (by decide)
private def m190 : Value sourceTheory.sig := .app "pair" [m1, m189] (by decide)
private def m191 : Value sourceTheory.sig := .app "pair" [m67, m190] (by decide)
private def m192 : Value sourceTheory.sig := .app "pair" [m67, m191] (by decide)
private def m193 : Value sourceTheory.sig := .app "pair" [m69, m182] (by decide)
private def m194 : Value sourceTheory.sig := .app "union" [m193, m180] (by decide)
private def m195 : Value sourceTheory.sig := .app "union" [m192, m194] (by decide)
private def m196 : Value sourceTheory.sig := .app "pair" [m66, m195] (by decide)
private def m197 : Value sourceTheory.sig := .app "pair" [m58, m196] (by decide)
private def m198 : Value sourceTheory.sig := .app "h" [m197] (by decide)
private def m199 : Value sourceTheory.sig := .app "hmac" [m198, m164] (by decide)
private def m200 : Value sourceTheory.sig := .app "pair" [m1, m199] (by decide)
private def m201 : Value sourceTheory.sig := .app "pair" [m69, m200] (by decide)
private def m202 : Value sourceTheory.sig := .fresh 36
private def m203 : Value sourceTheory.sig := .fresh 79
private def m204 : Value sourceTheory.sig := .app "pk" [m203] (by decide)
private def m205 : Value sourceTheory.sig := .app "pair" [m202, m204] (by decide)
private def m206 : Value sourceTheory.sig := .app "sign" [m205, m63] (by decide)
private def m207 : Value sourceTheory.sig := .app "union" [m192, m180] (by decide)
private def m208 : Value sourceTheory.sig := .pub "derived"
private def m209 : Value sourceTheory.sig := .app "hkdf" [m162, m1, m208] (by decide)
private def m210 : Value sourceTheory.sig := .pub "0_filled"
private def m211 : Value sourceTheory.sig := .app "hmac" [m209, m210] (by decide)
private def m212 : Value sourceTheory.sig := .app "pair" [m69, m201] (by decide)
private def m213 : Value sourceTheory.sig := .app "union" [m212, m180] (by decide)
private def m214 : Value sourceTheory.sig := .app "union" [m192, m213] (by decide)
private def m215 : Value sourceTheory.sig := .pub "resp_app_data"
private def m216 : Value sourceTheory.sig := .app "hkdf" [m211, m214, m215] (by decide)
private def m217 : Value sourceTheory.sig := .pub "key"
private def m218 : Value sourceTheory.sig := .app "hkdf" [m216, m1, m217] (by decide)
private def m219 : Value sourceTheory.sig := .pub "init_app_data"
private def m220 : Value sourceTheory.sig := .app "hkdf" [m211, m214, m219] (by decide)
private def m221 : Value sourceTheory.sig := .app "hkdf" [m220, m1, m217] (by decide)
private def m222 : Value sourceTheory.sig := .fresh 42
private def m223 : Value sourceTheory.sig := .fresh 87
private def m224 : Value sourceTheory.sig := .fresh 120
private def m225 : Value sourceTheory.sig := .fresh 54
private def m226 : Value sourceTheory.sig := .fresh 64
private def m227 : Value sourceTheory.sig := .fresh 114

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.signatures (RootReducer.powers
    (GroundAC.extend (GroundAC.extend (RootReducer.pairing (by decide +kernel) (by decide +kernel))
      "union" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered)
      "mult" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered)
    (by decide +kernel)) (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "?cipher",
    send sourceTheory m0,
    publicName sourceTheory "?version",
    send sourceTheory m1,
    publicName sourceTheory "?C",
    send sourceTheory m2,
    publicName sourceTheory "?v1.1",
    publicName sourceTheory "?v2.1",
    construct sourceTheory "pair" [m3, m4] (by decide +kernel),
    send sourceTheory m5,
    publicName sourceTheory "?a1",
    publicName sourceTheory "?a2",
    construct sourceTheory "pair" [m6, m7] (by decide +kernel),
    send sourceTheory m8,
    publicName sourceTheory "?CR",
    send sourceTheory m9,
    publicName sourceTheory "?v1",
    publicName sourceTheory "?v2",
    construct sourceTheory "pair" [m10, m11] (by decide +kernel),
    send sourceTheory m12,
    publicName sourceTheory "?a1.1",
    publicName sourceTheory "?a2.1",
    construct sourceTheory "pair" [m13, m14] (by decide +kernel),
    send sourceTheory m15,
    publicName sourceTheory "?axI",
    send sourceTheory m16,
    publicName sourceTheory "Algorithms",
    construct sourceTheory "pair" [m1, m16] (by decide +kernel),
    construct sourceTheory "pair" [m17, m18] (by decide +kernel),
    send sourceTheory m19,
    publicName sourceTheory "Capabilities",
    construct sourceTheory "pair" [m1, m9] (by decide +kernel),
    construct sourceTheory "pair" [m20, m21] (by decide +kernel),
    send sourceTheory m22,
    publicName sourceTheory "Version",
    construct sourceTheory "pair" [m23, m12] (by decide +kernel),
    send sourceTheory m24,
    publicName sourceTheory "Negotiate_Algorithms",
    construct sourceTheory "pair" [m1, m8] (by decide +kernel),
    construct sourceTheory "pair" [m25, m26] (by decide +kernel),
    send sourceTheory m27,
    publicName sourceTheory "Get_Capabilities",
    construct sourceTheory "pair" [m1, m2] (by decide +kernel),
    construct sourceTheory "pair" [m28, m29] (by decide +kernel),
    send sourceTheory m30,
    publicName sourceTheory "Get_Version",
    publicName sourceTheory "1",
    construct sourceTheory "pair" [m31, m32] (by decide +kernel),
    send sourceTheory m33,
    fresh sourceTheory 30,
    fresh sourceTheory 31,
    -- createDevice
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("measure", 31), ("oid", 30)],
        messages := [("a1", m13), ("a2", m14), ("capabilities", m9), ("v1", m10), ("v2", m11)] },
    fresh sourceTheory 36,
    fresh sourceTheory 37,
    -- createDevice
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("measure", 37), ("oid", 36)],
        messages := [("a1", m6), ("a2", m7), ("capabilities", m2), ("v1", m3), ("v2", m4)] },
    fresh sourceTheory 42,
    -- I_Version_FirstRequest
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("oid", 36), ("oidR", 30), ("tid", 42)],
        messages := [("A", m8), ("AR", m15), ("C", m2), ("CR", m9), ("V", m5), ("VR", m12)] },
    -- I_Capabilities_Request
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("oid", 36), ("oidR", 30), ("tid", 42)],
        messages := [("A", m8), ("C", m2), ("V", m5), ("VCATranscript", m41), ("VR", m12), ("optionsTranscript", m34), ("trash1", m34), ("trash2", m34), ("vx", m1)] },
    -- I_Algorithms_Request
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("oid", 36), ("oidR", 30), ("tid", 42)],
        messages := [("A", m8), ("C", m2), ("CR", m9), ("V", m5), ("VCATranscript", m46), ("optionsTranscript", m34), ("vx", m1)] },
    -- I_Algorithms_ProcessResponse
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("oid", 36), ("oidR", 30), ("tid", 42)],
        messages := [("A", m8), ("C", m2), ("V", m5), ("VCATranscript", m52), ("ax", m16), ("optionsTranscript", m34), ("vx", m1)] },
    fresh sourceTheory 54,
    -- R_Version_FirstResponse
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("oid", 30), ("oidI", 36), ("tid", 54)],
        messages := [("A", m15), ("AI", m8), ("C", m9), ("CI", m2), ("V", m12), ("VI", m5)] },
    -- R_Capabilities_Response
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("oid", 30), ("oidI", 36), ("tid", 54)],
        messages := [("A", m15), ("C", m9), ("CI", m2), ("V", m12), ("VCATranscript", m55), ("optionsTranscript", m34), ("vx", m1)] },
    -- R_Algorithms_Response
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("oid", 30), ("oidI", 36), ("tid", 54)],
        messages := [("A", m15), ("AI", m8), ("C", m9), ("V", m12), ("VCATranscript", m56), ("ax", m16), ("optionsTranscript", m34), ("vx", m1)] },
    fresh sourceTheory 64,
    -- R_Spawn_new_PK_Session
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("oidI", 36), ("oidR", 30), ("sid", 64), ("tidR", 54)],
        messages := [("AR", m15), ("CR", m9), ("VCATranscriptR", m58), ("VR", m12), ("axR", m16), ("digestI", m34), ("optionsTranscriptR", m34), ("pubKI", m34), ("version", m1)] },
    fresh sourceTheory 68,
    -- CreateRootCert
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 68)] },
    fresh sourceTheory 73,
    -- A_getCertHonest
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("ltk", 73), ("oid", 30), ("rootkey", 68)],
        messages := [("A", m15), ("C", m9), ("V", m12)] },
    fresh sourceTheory 79,
    -- A_getCertHonest
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("ltk", 79), ("oid", 36), ("rootkey", 68)],
        messages := [("A", m8), ("C", m2), ("V", m5)] },
    observe sourceTheory m65,
    send sourceTheory m65,
    fresh sourceTheory 87,
    -- I_Spawn_new_PK_Session
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("oidI", 36), ("oidR", 30), ("rootkey", 68), ("sid", 87), ("tidI", 42)],
        messages := [("AI", m8), ("CI", m2), ("VCATranscriptI", m58), ("VI", m5), ("axI", m16), ("digestR", m34), ("in_pkR", m60), ("optionsTranscriptI", m34), ("somePKR", m34), ("version", m1)] },
    fresh sourceTheory 91,
    fresh sourceTheory 92,
    fresh sourceTheory 93,
    -- I_KE_Request
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
        fresh := [("initSessionId", 93), ("newPrivKey", 92), ("nonce", 91), ("oidI", 36), ("oidR", 30), ("sid", 87), ("tid", 42)],
        messages := [("VCATrancriptI", m58), ("digestR", m66), ("gke", m34), ("messageTranscript", m74), ("pkR", m60), ("version", m1)] },
    observe sourceTheory m84,
    send sourceTheory m84,
    fresh sourceTheory 99,
    fresh sourceTheory 100,
    fresh sourceTheory 101,
    -- R_KE_Response
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("ltkR", 73), ("oidI", 36), ("oidR", 30), ("respNonce", 99), ("respPrivKey", 101), ("respSessionId", 100), ("sid", 64), ("tidR", 54)],
        messages := [("VCATrancript", m58), ("certR", m64), ("gke", m34), ("initSessionId", m76), ("ker", m34), ("messageTranscript", m85), ("nonce", m77), ("publicKey", m80), ("somedigestI", m34), ("somepkI", m34), ("version", m1)] },
    observe sourceTheory m136,
    send sourceTheory m172,
    -- I_KE_ProcessAndVerify
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("initSessionId", 93), ("ltkR", 73), ("oidI", 36), ("oidR", 30), ("privKey", 92), ("sid", 87), ("tid", 42)],
        messages := [("K1_Transcript_HMAC", m158), ("K1_Transcript_Sign", m143), ("VCATrancriptI", m58), ("digest", m66), ("in_finished_key", m164), ("messageTranscript", m174), ("respNonce", m88), ("respPublicKey", m90), ("respSessionId", m86), ("rsp", m34), ("somepkR", m60), ("version", m1)] },
    -- I_Finish_Request
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("initSessionId", 93), ("oidI", 36), ("oidR", 30), ("privKey", 92), ("sid", 87), ("tid", 42)],
        messages := [("VCATranscript", m58), ("bindSid", m175), ("digest", m66), ("f", m34), ("handshake_secret", m162), ("init_finished_key", m178), ("messageTranscript", m181), ("resp_finished_key", m164), ("somepkR", m60), ("version", m1)] },
    observe sourceTheory m191,
    send sourceTheory m191,
    fresh sourceTheory 114,
    -- R_Finish_Response
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
        fresh := [("kuid", 114), ("ltkR", 73), ("oidI", 36), ("oidR", 30), ("sid", 64), ("tidR", 54)],
        messages := [("K2_Transcript_HMAC", m187), ("VCATrancript", m58), ("bindSid", m175), ("certR", m64), ("handshake_secret", m162), ("in_finished_key", m178), ("init_finished_key", m178), ("messageTranscript", m180), ("resp_finished_key", m164), ("somedigestI", m34), ("somepkI", m34), ("version", m1)] },
    observe sourceTheory m201,
    send sourceTheory m201,
    fresh sourceTheory 120,
    -- I_Finish_ProcessAndVerify
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
        fresh := [("initSessionId", 93), ("kuid", 120), ("ltkI", 79), ("oidI", 36), ("oidR", 30), ("privKey", 92), ("sid", 87), ("tid", 42)],
        messages := [("K1_Transcript_HMAC", m197), ("VCATranscript", m58), ("bindSid", m175), ("certI", m206), ("digest", m66), ("handshake_secret", m162), ("in_finished_key", m164), ("init_finished_key", m178), ("messageTranscript", m207), ("resp_finished_key", m164), ("somepkR", m60), ("version", m1)] },
    fresh sourceTheory 123,
    -- I_SessionEnd_Request
    GroundBindings.protocolStep sourceTheory 38 (by decide) {
        fresh := [("kuid", 120), ("oidI", 36), ("oidR", 30), ("payload", 123), ("sid", 87), ("tid", 42)],
        messages := [("bindSid", m175), ("decrypt_key", m218), ("encrypt_key", m221), ("own_master_secret", m220), ("partner_master_secret", m216), ("version", m1)] },
    -- R_SessionEndAck_Response
    GroundBindings.protocolStep sourceTheory 39 (by decide) {
        fresh := [("kuid", 114), ("oidI", 36), ("oidR", 30), ("sid", 64), ("tid", 54)],
        messages := [("bindSid", m175), ("cipher", m0), ("decrypt_key", m221), ("encrypt_key", m218), ("own_master_secret", m216), ("partner_master_secret", m220), ("version", m1)] },
    fresh sourceTheory 128,
    -- I_SessionEndAck_Process
    GroundBindings.protocolStep sourceTheory 40 (by decide) {
        fresh := [("kuid", 120), ("oidI", 36), ("oidR", 30), ("payload", 128), ("sid", 87), ("tid", 42)],
        messages := [("bindSid", m175), ("decrypt_key", m218), ("encrypt_key", m221), ("own_master_secret", m220), ("partner_master_secret", m216), ("version", m1)] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_CurrentKey {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CurrentKey" xs q) :
    (q = 100 ∧ xs = [cls m222.term, cls m223.term, cls m224.term]) ∨
    (q = 101 ∧ xs = [cls m225.term, cls m226.term, cls m227.term]) ∨
    (q = 103 ∧ xs = [cls m222.term, cls m223.term, cls m224.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(100, [m222.term, m223.term, m224.term]), (101, [m225.term, m226.term, m227.term]), (103, [m222.term, m223.term, m224.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

private theorem possibilities_CurrentSesion {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CurrentSesion" xs q) :
    (q = 100 ∧ xs = [cls m222.term, cls m223.term]) ∨
    (q = 101 ∧ xs = [cls m225.term, cls m226.term]) ∨
    (q = 103 ∧ xs = [cls m222.term, cls m223.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(100, [m222.term, m223.term]), (101, [m225.term, m226.term]), (103, [m222.term, m223.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

private theorem possibilities_CurrentThreadI {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CurrentThreadI" xs q) :
    (q = 57 ∧ xs = [cls m222.term, cls m202.term, cls m61.term]) ∨
    (q = 58 ∧ xs = [cls m222.term, cls m202.term, cls m61.term]) ∨
    (q = 59 ∧ xs = [cls m222.term, cls m202.term, cls m61.term]) ∨
    (q = 60 ∧ xs = [cls m222.term, cls m202.term, cls m61.term]) ∨
    (q = 76 ∧ xs = [cls m222.term, cls m202.term, cls m61.term]) ∨
    (q = 80 ∧ xs = [cls m222.term, cls m202.term, cls m61.term]) ∨
    (q = 89 ∧ xs = [cls m222.term, cls m202.term, cls m61.term]) ∨
    (q = 90 ∧ xs = [cls m222.term, cls m202.term, cls m61.term]) ∨
    (q = 98 ∧ xs = [cls m222.term, cls m202.term, cls m61.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(57, [m222.term, m202.term, m61.term]), (58, [m222.term, m202.term, m61.term]), (59, [m222.term, m202.term, m61.term]), (60, [m222.term, m202.term, m61.term]), (76, [m222.term, m202.term, m61.term]), (80, [m222.term, m202.term, m61.term]), (89, [m222.term, m202.term, m61.term]), (90, [m222.term, m202.term, m61.term]), (98, [m222.term, m202.term, m61.term])] at hr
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
    (q = 62 ∧ xs = [cls m225.term, cls m202.term, cls m61.term]) ∨
    (q = 63 ∧ xs = [cls m225.term, cls m202.term, cls m61.term]) ∨
    (q = 64 ∧ xs = [cls m225.term, cls m202.term, cls m61.term]) ∨
    (q = 66 ∧ xs = [cls m225.term, cls m202.term, cls m61.term]) ∨
    (q = 86 ∧ xs = [cls m225.term, cls m202.term, cls m61.term]) ∨
    (q = 94 ∧ xs = [cls m225.term, cls m202.term, cls m61.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(62, [m225.term, m202.term, m61.term]), (63, [m225.term, m202.term, m61.term]), (64, [m225.term, m202.term, m61.term]), (66, [m225.term, m202.term, m61.term]), (86, [m225.term, m202.term, m61.term]), (94, [m225.term, m202.term, m61.term])] at hr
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
    (q = 76 ∧ xs = [cls m223.term, cls m222.term, cls m202.term, cls m61.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(76, [m223.term, m222.term, m202.term, m61.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_InitEndSession {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "InitEndSession" xs q) :
    (q = 103 ∧ xs = [cls m223.term, cls m222.term, cls m202.term, cls m61.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(103, [m223.term, m222.term, m202.term, m61.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_InitReachVCA {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "InitReachVCA" xs q) :
    (q = 60 ∧ xs = [cls m222.term, cls m202.term, cls m61.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(60, [m222.term, m202.term, m61.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_KeyUpdate {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "KeyUpdate" xs q) :
    (q = 94 ∧ xs = [cls m225.term, cls m226.term, cls m227.term]) ∨
    (q = 98 ∧ xs = [cls m222.term, cls m223.term, cls m224.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(94, [m225.term, m226.term, m227.term]), (98, [m222.term, m223.term, m224.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_OneCert {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OneCert" xs q) :
    (q = 70 ∧ xs = [cls m61.term]) ∨
    (q = 72 ∧ xs = [cls m202.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(70, [m61.term]), (72, [m202.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_RStartKEX {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RStartKEX" xs q) :
    (q = 66 ∧ xs = [cls m226.term, cls m225.term, cls m202.term, cls m61.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(66, [m226.term, m225.term, m202.term, m61.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ReceiveFinish {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ReceiveFinish" xs q) :
    (q = 98 ∧ xs = [cls m223.term, cls m222.term, cls m202.term, cls m61.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(98, [m223.term, m222.term, m202.term, m61.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ReceiveKeyExchange {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ReceiveKeyExchange" xs q) :
    (q = 89 ∧ xs = [cls m223.term, cls m222.term, cls m202.term, cls m61.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(89, [m223.term, m222.term, m202.term, m61.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RespEndSession {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RespEndSession" xs q) :
    (q = 101 ∧ xs = [cls m226.term, cls m225.term, cls m202.term, cls m61.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(101, [m226.term, m225.term, m202.term, m61.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RespReachVCA {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RespReachVCA" xs q) :
    (q = 64 ∧ xs = [cls m225.term, cls m202.term, cls m61.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(64, [m225.term, m202.term, m61.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RootOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RootOnce" xs q) :
    (q = 68 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(68, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_SendKEResponse {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "SendKEResponse" xs q) :
    (q = 86 ∧ xs = [cls m226.term, cls m225.term, cls m202.term, cls m61.term, cls m86.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(86, [m226.term, m225.term, m202.term, m61.term, m86.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_StartEndSession {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "StartEndSession" xs q) :
    (q = 100 ∧ xs = [cls m223.term, cls m222.term, cls m202.term, cls m61.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(100, [m223.term, m222.term, m202.term, m61.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_StartFinishKE {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "StartFinishKE" xs q) :
    (q = 90 ∧ xs = [cls m223.term, cls m222.term, cls m202.term, cls m61.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(90, [m223.term, m222.term, m202.term, m61.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_StartThreadI {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "StartThreadI" xs q) :
    (q = 57 ∧ xs = [cls m222.term, cls m202.term, cls m61.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(57, [m222.term, m202.term, m61.term])] at hr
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
  have apart0 : cls m202.term ≠ cls m61.term :=
    distinctFreeMessages m202.term m61.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
  have apart0 : cls m224.term ≠ cls m227.term :=
    distinctFreeMessages m224.term m227.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls m223.term ≠ cls m226.term :=
    distinctFreeMessages m223.term m226.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart2 : cls m222.term ≠ cls m225.term :=
    distinctFreeMessages m222.term m225.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
  have rows_h0 := possibilities_RespEndSession h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_CurrentSesion h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m223.term ≠ cls m226.term :=
    distinctFreeMessages m223.term m226.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls m222.term ≠ cls m225.term :=
    distinctFreeMessages m222.term m225.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_init_endSession : Models sourceTheory.sig (actionsTrace witness) spdm_kex.init_endSession.deep := by
  intro θ _
  change (∀ (msg_tid : Message), InDomain sourceTheory.sig .msg msg_tid → (∀ (msg_sid : Message), InDomain sourceTheory.sig .msg msg_sid → (∀ (msg_oidI : Message), InDomain sourceTheory.sig .msg msg_oidI → (∀ (msg_oidR : Message), InDomain sourceTheory.sig .msg msg_oidR → (∀ (time_i : Rat), ((observed "InitEndSession" [cls msg_sid, cls msg_tid, cls msg_oidI, cls msg_oidR] time_i) → (¬ (∃ (time_j : Rat), ((observed "CurrentSesion" [cls msg_tid, cls msg_sid] time_j) ∧ (time_i < time_j))))))))))
  intro msg_tid _ msg_sid _ msg_oidI _ msg_oidR _ time_i
  rintro h0
  rintro ⟨time_j, ⟨h1, h2⟩⟩
  have rows_h0 := possibilities_InitEndSession h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_CurrentSesion h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m223.term ≠ cls m226.term :=
    distinctFreeMessages m223.term m226.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls m222.term ≠ cls m225.term :=
    distinctFreeMessages m222.term m225.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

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

theorem proof : spdm_kex.can_endsession := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m223.term, m223.built, m226.term, m226.built, m222.term, m222.built, m225.term, m225.built, m202.term, m202.built, m61.term, m61.built, 100, 101, 103,
    ⟨⟨100, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩, ⟨⟨101, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩, ⟨⟨103, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩, ⟨(by decide : (100 : Rat) < 101), ⟨(by decide : (101 : Rat) < 103), ⟨(by rintro ⟨_, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by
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
      exact (absent (steps := witness) (f := _) (by rfl) h0).elim), ⟨(by
      change (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_oid1 : Message), InDomain sourceTheory.sig .msg msg_oid1 → (∀ (msg_oid2 : Message), InDomain sourceTheory.sig .msg msg_oid2 → (∀ (msg_oidR1 : Message), InDomain sourceTheory.sig .msg msg_oidR1 → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (msg_b1 : Message), InDomain sourceTheory.sig .msg msg_b1 → (∀ (msg_b2 : Message), InDomain sourceTheory.sig .msg msg_b2 → (∀ (msg_c1 : Message), InDomain sourceTheory.sig .msg msg_c1 → (∀ (msg_c2 : Message), InDomain sourceTheory.sig .msg msg_c2 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "SendMessage" [cls msg_sid1, cls msg_tid1, cls msg_oid1, cls msg_oidR1, cls msg_b1, cls msg_c1] time_x) ∧ (observed "SendMessage" [cls msg_sid2, cls msg_tid2, cls msg_oid2, cls msg_oidR2, cls msg_b2, cls msg_c2] time_y)) → (time_x = time_y))))))))))))))))
      intro msg_sid1 _ msg_sid2 _ msg_tid1 _ msg_tid2 _ msg_oid1 _ msg_oid2 _ msg_oidR1 _ msg_oidR2 _ msg_b1 _ msg_b2 _ msg_c1 _ msg_c2 _ time_x time_y
      rintro ⟨h0, h1⟩
      exact (absent (steps := witness) (f := _) (by rfl) h0).elim), ⟨(by
      change (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_oid1 : Message), InDomain sourceTheory.sig .msg msg_oid1 → (∀ (msg_oid2 : Message), InDomain sourceTheory.sig .msg msg_oid2 → (∀ (msg_oidR1 : Message), InDomain sourceTheory.sig .msg msg_oidR1 → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "RespFinishMutualAuth1" [cls msg_sid1, cls msg_tid1, cls msg_oid1, cls msg_oidR1] time_x) ∧ (observed "RespFinishMutualAuth1" [cls msg_sid2, cls msg_tid2, cls msg_oid2, cls msg_oidR2] time_y)) → (time_x = time_y))))))))))))
      intro msg_sid1 _ msg_sid2 _ msg_tid1 _ msg_tid2 _ msg_oid1 _ msg_oid2 _ msg_oidR1 _ msg_oidR2 _ time_x time_y
      rintro ⟨h0, h1⟩
      exact (absent (steps := witness) (f := _) (by rfl) h0).elim), (by
      change (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_kuid1 : Message), InDomain sourceTheory.sig .msg msg_kuid1 → (∀ (msg_kuid2 : Message), InDomain sourceTheory.sig .msg msg_kuid2 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "RKEyUpdateVerif" [cls msg_tid1, cls msg_sid1, cls msg_kuid1] time_x) ∧ (observed "RKEyUpdateVerif" [cls msg_tid2, cls msg_sid2, cls msg_kuid2] time_y)) → (time_x = time_y))))))))))
      intro msg_tid1 _ msg_tid2 _ msg_sid1 _ msg_sid2 _ msg_kuid1 _ msg_kuid2 _ time_x time_y
      rintro ⟨h0, h1⟩
      exact (absent (steps := witness) (f := _) (by rfl) h0).elim)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end spdm_kex.can_endsession
