import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.Trace
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality

namespace spdm_kex.can_keyupdate_resp
open Tamarin.Semantics GroundExecution
open spdm_kex

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := spdm_kex.deep

private def m0 : Value sourceTheory.sig := .pub "?incipher"
private def m1 : Value sourceTheory.sig := .pub "?version"
private def m2 : Value sourceTheory.sig := .pub "?C"
private def m3 : Value sourceTheory.sig := .pub "?v1"
private def m4 : Value sourceTheory.sig := .pub "?v2"
private def m5 : Value sourceTheory.sig := .app "pair" [m3, m4] (by decide)
private def m6 : Value sourceTheory.sig := .pub "?a1.1"
private def m7 : Value sourceTheory.sig := .pub "?a2.1"
private def m8 : Value sourceTheory.sig := .app "pair" [m6, m7] (by decide)
private def m9 : Value sourceTheory.sig := .pub "?CI"
private def m10 : Value sourceTheory.sig := .pub "?v1.1"
private def m11 : Value sourceTheory.sig := .pub "?v2.1"
private def m12 : Value sourceTheory.sig := .app "pair" [m10, m11] (by decide)
private def m13 : Value sourceTheory.sig := .pub "?a1"
private def m14 : Value sourceTheory.sig := .pub "?a2"
private def m15 : Value sourceTheory.sig := .app "pair" [m13, m14] (by decide)
private def m16 : Value sourceTheory.sig := .pub "Negotiate_Algorithms"
private def m17 : Value sourceTheory.sig := .app "pair" [m1, m15] (by decide)
private def m18 : Value sourceTheory.sig := .app "pair" [m16, m17] (by decide)
private def m19 : Value sourceTheory.sig := .pub "?axI"
private def m20 : Value sourceTheory.sig := .pub "Get_Capabilities"
private def m21 : Value sourceTheory.sig := .app "pair" [m1, m9] (by decide)
private def m22 : Value sourceTheory.sig := .app "pair" [m20, m21] (by decide)
private def m23 : Value sourceTheory.sig := .pub "Get_Version"
private def m24 : Value sourceTheory.sig := .pub "1"
private def m25 : Value sourceTheory.sig := .app "pair" [m23, m24] (by decide)
private def m26 : Value sourceTheory.sig := .pub "?CI.1"
private def m27 : Value sourceTheory.sig := .pub "?v1.2"
private def m28 : Value sourceTheory.sig := .pub "?v2.2"
private def m29 : Value sourceTheory.sig := .app "pair" [m27, m28] (by decide)
private def m30 : Value sourceTheory.sig := .pub "?a1.2"
private def m31 : Value sourceTheory.sig := .pub "?a2.2"
private def m32 : Value sourceTheory.sig := .app "pair" [m30, m31] (by decide)
private def m33 : Value sourceTheory.sig := .pub "Algorithms"
private def m34 : Value sourceTheory.sig := .app "pair" [m1, m19] (by decide)
private def m35 : Value sourceTheory.sig := .app "pair" [m33, m34] (by decide)
private def m36 : Value sourceTheory.sig := .pub "Capabilities"
private def m37 : Value sourceTheory.sig := .app "pair" [m1, m2] (by decide)
private def m38 : Value sourceTheory.sig := .app "pair" [m36, m37] (by decide)
private def m39 : Value sourceTheory.sig := .pub "Version"
private def m40 : Value sourceTheory.sig := .app "pair" [m39, m5] (by decide)
private def m41 : Value sourceTheory.sig := .pub "NULL"
private def m42 : Value sourceTheory.sig := .app "pair" [m33, m41] (by decide)
private def m43 : Value sourceTheory.sig := .app "pair" [m23, m25] (by decide)
private def m44 : Value sourceTheory.sig := .app "pair" [m16, m41] (by decide)
private def m45 : Value sourceTheory.sig := .app "pair" [m39, m40] (by decide)
private def m46 : Value sourceTheory.sig := .app "union" [m44, m45] (by decide)
private def m47 : Value sourceTheory.sig := .app "union" [m43, m46] (by decide)
private def m48 : Value sourceTheory.sig := .app "union" [m42, m47] (by decide)
private def m49 : Value sourceTheory.sig := .app "pair" [m36, m38] (by decide)
private def m50 : Value sourceTheory.sig := .app "pair" [m20, m22] (by decide)
private def m51 : Value sourceTheory.sig := .app "union" [m43, m45] (by decide)
private def m52 : Value sourceTheory.sig := .app "union" [m50, m51] (by decide)
private def m53 : Value sourceTheory.sig := .app "union" [m49, m52] (by decide)
private def m54 : Value sourceTheory.sig := .app "pair" [m36, m41] (by decide)
private def m55 : Value sourceTheory.sig := .app "union" [m43, m44] (by decide)
private def m56 : Value sourceTheory.sig := .app "union" [m54, m55] (by decide)
private def m57 : Value sourceTheory.sig := .app "union" [m42, m56] (by decide)
private def m58 : Value sourceTheory.sig := .app "union" [m42, m52] (by decide)
private def m59 : Value sourceTheory.sig := .app "pair" [m16, m18] (by decide)
private def m60 : Value sourceTheory.sig := .app "union" [m59, m45] (by decide)
private def m61 : Value sourceTheory.sig := .app "union" [m43, m60] (by decide)
private def m62 : Value sourceTheory.sig := .app "union" [m50, m61] (by decide)
private def m63 : Value sourceTheory.sig := .app "union" [m49, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "pair" [m33, m35] (by decide)
private def m65 : Value sourceTheory.sig := .app "union" [m64, m63] (by decide)
private def m66 : Value sourceTheory.sig := .fresh 85
private def m67 : Value sourceTheory.sig := .app "pk" [m66] (by decide)
private def m68 : Value sourceTheory.sig := .fresh 48
private def m69 : Value sourceTheory.sig := .app "pair" [m68, m67] (by decide)
private def m70 : Value sourceTheory.sig := .fresh 80
private def m71 : Value sourceTheory.sig := .app "sign" [m69, m70] (by decide)
private def m72 : Value sourceTheory.sig := .app "pair" [m67, m71] (by decide)
private def m73 : Value sourceTheory.sig := .app "h" [m71] (by decide)
private def m74 : Value sourceTheory.sig := .pub "Finish"
private def m75 : Value sourceTheory.sig := .app "pair" [m74, m41] (by decide)
private def m76 : Value sourceTheory.sig := .pub "Finish_Rsp"
private def m77 : Value sourceTheory.sig := .app "pair" [m76, m41] (by decide)
private def m78 : Value sourceTheory.sig := .pub "Key_Exchange_Resp"
private def m79 : Value sourceTheory.sig := .app "pair" [m78, m41] (by decide)
private def m80 : Value sourceTheory.sig := .app "union" [m77, m79] (by decide)
private def m81 : Value sourceTheory.sig := .app "union" [m75, m80] (by decide)
private def m82 : Value sourceTheory.sig := .pub "Get_Key_Exchange"
private def m83 : Value sourceTheory.sig := .fresh 99
private def m84 : Value sourceTheory.sig := .fresh 97
private def m85 : Value sourceTheory.sig := .pub "g"
private def m86 : Value sourceTheory.sig := .fresh 98
private def m87 : Value sourceTheory.sig := .app "exp" [m85, m86] (by decide)
private def m88 : Value sourceTheory.sig := .app "pair" [m84, m87] (by decide)
private def m89 : Value sourceTheory.sig := .app "pair" [m83, m88] (by decide)
private def m90 : Value sourceTheory.sig := .app "pair" [m1, m89] (by decide)
private def m91 : Value sourceTheory.sig := .app "pair" [m82, m90] (by decide)
private def m92 : Value sourceTheory.sig := .app "union" [m75, m77] (by decide)
private def m93 : Value sourceTheory.sig := .fresh 106
private def m94 : Value sourceTheory.sig := .pub "No_Mutual_auth"
private def m95 : Value sourceTheory.sig := .fresh 105
private def m96 : Value sourceTheory.sig := .fresh 107
private def m97 : Value sourceTheory.sig := .app "exp" [m85, m96] (by decide)
private def m98 : Value sourceTheory.sig := .pub "Key_Exchange_Resp_Signing"
private def m99 : Value sourceTheory.sig := .app "pair" [m82, m91] (by decide)
private def m100 : Value sourceTheory.sig := .app "pair" [m41, m41] (by decide)
private def m101 : Value sourceTheory.sig := .app "pair" [m97, m100] (by decide)
private def m102 : Value sourceTheory.sig := .app "pair" [m95, m101] (by decide)
private def m103 : Value sourceTheory.sig := .app "pair" [m94, m102] (by decide)
private def m104 : Value sourceTheory.sig := .app "pair" [m93, m103] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m1, m104] (by decide)
private def m106 : Value sourceTheory.sig := .app "pair" [m78, m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "pair" [m78, m106] (by decide)
private def m108 : Value sourceTheory.sig := .app "union" [m107, m92] (by decide)
private def m109 : Value sourceTheory.sig := .app "union" [m99, m108] (by decide)
private def m110 : Value sourceTheory.sig := .app "pair" [m73, m109] (by decide)
private def m111 : Value sourceTheory.sig := .app "pair" [m65, m110] (by decide)
private def m112 : Value sourceTheory.sig := .app "pair" [m98, m111] (by decide)
private def m113 : Value sourceTheory.sig := .app "pair" [m1, m112] (by decide)
private def m114 : Value sourceTheory.sig := .app "h" [m113] (by decide)
private def m115 : Value sourceTheory.sig := .app "sign" [m114, m66] (by decide)
private def m116 : Value sourceTheory.sig := .app "pair" [m115, m41] (by decide)
private def m117 : Value sourceTheory.sig := .app "pair" [m97, m116] (by decide)
private def m118 : Value sourceTheory.sig := .app "pair" [m95, m117] (by decide)
private def m119 : Value sourceTheory.sig := .app "pair" [m94, m118] (by decide)
private def m120 : Value sourceTheory.sig := .app "pair" [m93, m119] (by decide)
private def m121 : Value sourceTheory.sig := .app "pair" [m1, m120] (by decide)
private def m122 : Value sourceTheory.sig := .app "pair" [m78, m121] (by decide)
private def m123 : Value sourceTheory.sig := .app "pair" [m78, m122] (by decide)
private def m124 : Value sourceTheory.sig := .app "union" [m123, m92] (by decide)
private def m125 : Value sourceTheory.sig := .app "union" [m99, m124] (by decide)
private def m126 : Value sourceTheory.sig := .app "pair" [m73, m125] (by decide)
private def m127 : Value sourceTheory.sig := .app "pair" [m65, m126] (by decide)
private def m128 : Value sourceTheory.sig := .app "h" [m127] (by decide)
private def m129 : Value sourceTheory.sig := .app "exp" [m87, m96] (by decide)
private def m130 : Value sourceTheory.sig := .pub "salt_o"
private def m131 : Value sourceTheory.sig := .app "hmac" [m129, m130] (by decide)
private def m132 : Value sourceTheory.sig := .pub "resp_hs_data"
private def m133 : Value sourceTheory.sig := .app "hkdf" [m131, m128, m132] (by decide)
private def m134 : Value sourceTheory.sig := .pub "finished"
private def m135 : Value sourceTheory.sig := .app "hkdf" [m133, m1, m134] (by decide)
private def m136 : Value sourceTheory.sig := .app "hmac" [m128, m135] (by decide)
private def m137 : Value sourceTheory.sig := .app "pair" [m115, m136] (by decide)
private def m138 : Value sourceTheory.sig := .app "pair" [m97, m137] (by decide)
private def m139 : Value sourceTheory.sig := .app "pair" [m95, m138] (by decide)
private def m140 : Value sourceTheory.sig := .app "pair" [m94, m139] (by decide)
private def m141 : Value sourceTheory.sig := .app "pair" [m93, m140] (by decide)
private def m142 : Value sourceTheory.sig := .app "pair" [m1, m141] (by decide)
private def m143 : Value sourceTheory.sig := .app "pair" [m78, m142] (by decide)
private def m144 : Value sourceTheory.sig := .app "union" [m99, m107] (by decide)
private def m145 : Value sourceTheory.sig := .app "union" [m77, m144] (by decide)
private def m146 : Value sourceTheory.sig := .app "union" [m75, m145] (by decide)
private def m147 : Value sourceTheory.sig := .app "pair" [m73, m146] (by decide)
private def m148 : Value sourceTheory.sig := .app "pair" [m65, m147] (by decide)
private def m149 : Value sourceTheory.sig := .app "pair" [m98, m148] (by decide)
private def m150 : Value sourceTheory.sig := .app "pair" [m1, m149] (by decide)
private def m151 : Value sourceTheory.sig := .app "h" [m150] (by decide)
private def m152 : Value sourceTheory.sig := .app "sign" [m151, m66] (by decide)
private def m153 : Value sourceTheory.sig := .app "pair" [m152, m41] (by decide)
private def m154 : Value sourceTheory.sig := .app "pair" [m97, m153] (by decide)
private def m155 : Value sourceTheory.sig := .app "pair" [m95, m154] (by decide)
private def m156 : Value sourceTheory.sig := .app "pair" [m94, m155] (by decide)
private def m157 : Value sourceTheory.sig := .app "pair" [m93, m156] (by decide)
private def m158 : Value sourceTheory.sig := .app "pair" [m1, m157] (by decide)
private def m159 : Value sourceTheory.sig := .app "pair" [m78, m158] (by decide)
private def m160 : Value sourceTheory.sig := .app "pair" [m78, m159] (by decide)
private def m161 : Value sourceTheory.sig := .app "union" [m99, m160] (by decide)
private def m162 : Value sourceTheory.sig := .app "union" [m77, m161] (by decide)
private def m163 : Value sourceTheory.sig := .app "union" [m75, m162] (by decide)
private def m164 : Value sourceTheory.sig := .app "pair" [m73, m163] (by decide)
private def m165 : Value sourceTheory.sig := .app "pair" [m65, m164] (by decide)
private def m166 : Value sourceTheory.sig := .app "h" [m165] (by decide)
private def m167 : Value sourceTheory.sig := .app "mult" [m86, m96] (by decide)
private def m168 : Value sourceTheory.sig := .app "exp" [m85, m167] (by decide)
private def m169 : Value sourceTheory.sig := .app "hmac" [m168, m130] (by decide)
private def m170 : Value sourceTheory.sig := .app "hkdf" [m169, m166, m132] (by decide)
private def m171 : Value sourceTheory.sig := .app "hkdf" [m170, m1, m134] (by decide)
private def m172 : Value sourceTheory.sig := .app "hmac" [m166, m171] (by decide)
private def m173 : Value sourceTheory.sig := .app "pair" [m152, m172] (by decide)
private def m174 : Value sourceTheory.sig := .app "pair" [m97, m173] (by decide)
private def m175 : Value sourceTheory.sig := .app "pair" [m95, m174] (by decide)
private def m176 : Value sourceTheory.sig := .app "pair" [m94, m175] (by decide)
private def m177 : Value sourceTheory.sig := .app "pair" [m93, m176] (by decide)
private def m178 : Value sourceTheory.sig := .app "pair" [m1, m177] (by decide)
private def m179 : Value sourceTheory.sig := .app "pair" [m78, m178] (by decide)
private def m180 : Value sourceTheory.sig := .app "union" [m77, m99] (by decide)
private def m181 : Value sourceTheory.sig := .app "union" [m75, m180] (by decide)
private def m182 : Value sourceTheory.sig := .app "sid" [m83, m93] (by decide)
private def m183 : Value sourceTheory.sig := .pub "init_hs_data"
private def m184 : Value sourceTheory.sig := .app "hkdf" [m169, m166, m183] (by decide)
private def m185 : Value sourceTheory.sig := .app "hkdf" [m184, m1, m134] (by decide)
private def m186 : Value sourceTheory.sig := .app "pair" [m78, m179] (by decide)
private def m187 : Value sourceTheory.sig := .app "union" [m99, m186] (by decide)
private def m188 : Value sourceTheory.sig := .app "union" [m77, m187] (by decide)
private def m189 : Value sourceTheory.sig := .app "pair" [m1, m41] (by decide)
private def m190 : Value sourceTheory.sig := .app "pair" [m74, m189] (by decide)
private def m191 : Value sourceTheory.sig := .app "pair" [m74, m190] (by decide)
private def m192 : Value sourceTheory.sig := .app "union" [m191, m188] (by decide)
private def m193 : Value sourceTheory.sig := .app "pair" [m73, m192] (by decide)
private def m194 : Value sourceTheory.sig := .app "pair" [m65, m193] (by decide)
private def m195 : Value sourceTheory.sig := .app "h" [m194] (by decide)
private def m196 : Value sourceTheory.sig := .app "hmac" [m195, m185] (by decide)
private def m197 : Value sourceTheory.sig := .app "pair" [m1, m196] (by decide)
private def m198 : Value sourceTheory.sig := .app "pair" [m74, m197] (by decide)
private def m199 : Value sourceTheory.sig := .pub "derived"
private def m200 : Value sourceTheory.sig := .app "hkdf" [m169, m1, m199] (by decide)
private def m201 : Value sourceTheory.sig := .pub "0_filled"
private def m202 : Value sourceTheory.sig := .app "hmac" [m200, m201] (by decide)
private def m203 : Value sourceTheory.sig := .app "pair" [m74, m198] (by decide)
private def m204 : Value sourceTheory.sig := .app "pair" [m76, m189] (by decide)
private def m205 : Value sourceTheory.sig := .app "union" [m204, m187] (by decide)
private def m206 : Value sourceTheory.sig := .app "union" [m203, m205] (by decide)
private def m207 : Value sourceTheory.sig := .app "pair" [m73, m206] (by decide)
private def m208 : Value sourceTheory.sig := .app "pair" [m65, m207] (by decide)
private def m209 : Value sourceTheory.sig := .app "h" [m208] (by decide)
private def m210 : Value sourceTheory.sig := .app "hmac" [m209, m171] (by decide)
private def m211 : Value sourceTheory.sig := .app "pair" [m1, m210] (by decide)
private def m212 : Value sourceTheory.sig := .app "pair" [m76, m211] (by decide)
private def m213 : Value sourceTheory.sig := .app "pair" [m76, m212] (by decide)
private def m214 : Value sourceTheory.sig := .app "union" [m213, m187] (by decide)
private def m215 : Value sourceTheory.sig := .app "union" [m203, m214] (by decide)
private def m216 : Value sourceTheory.sig := .pub "init_app_data"
private def m217 : Value sourceTheory.sig := .app "hkdf" [m202, m215, m216] (by decide)
private def m218 : Value sourceTheory.sig := .pub "key"
private def m219 : Value sourceTheory.sig := .app "hkdf" [m217, m1, m218] (by decide)
private def m220 : Value sourceTheory.sig := .pub "resp_app_data"
private def m221 : Value sourceTheory.sig := .app "hkdf" [m202, m215, m220] (by decide)
private def m222 : Value sourceTheory.sig := .app "hkdf" [m221, m1, m218] (by decide)
private def m223 : Value sourceTheory.sig := .pub "Encap_Key_Update"
private def m224 : Value sourceTheory.sig := .pub "VerifyNewKey"
private def m225 : Value sourceTheory.sig := .app "pair" [m1, m224] (by decide)
private def m226 : Value sourceTheory.sig := .app "pair" [m223, m225] (by decide)
private def m227 : Value sourceTheory.sig := .pub "binstr"
private def m228 : Value sourceTheory.sig := .app "hkdf" [m221, m1, m227] (by decide)
private def m229 : Value sourceTheory.sig := .app "hkdf" [m228, m1, m218] (by decide)
private def m230 : Value sourceTheory.sig := .app "senc" [m226, m229] (by decide)
private def m231 : Value sourceTheory.sig := .fresh 36
private def m232 : Value sourceTheory.sig := .fresh 113
private def m233 : Value sourceTheory.sig := .app "pk" [m232] (by decide)
private def m234 : Value sourceTheory.sig := .app "pair" [m231, m233] (by decide)
private def m235 : Value sourceTheory.sig := .app "sign" [m234, m70] (by decide)
private def m236 : Value sourceTheory.sig := .app "union" [m203, m187] (by decide)
private def m237 : Value sourceTheory.sig := .fresh 54
private def m238 : Value sourceTheory.sig := .fresh 76
private def m239 : Value sourceTheory.sig := .fresh 126
private def m240 : Value sourceTheory.sig := .fresh 64
private def m241 : Value sourceTheory.sig := .fresh 93
private def m242 : Value sourceTheory.sig := .fresh 138
private def m243 : Value sourceTheory.sig := .fresh 42
private def m244 : Value sourceTheory.sig := .fresh 130
private def m245 : Value sourceTheory.sig := .fresh 141

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.signatures (RootReducer.powers
    (GroundAC.extend (GroundAC.extend (RootReducer.pairing (by decide +kernel) (by decide +kernel))
      "union" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered)
      "mult" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered)
    (by decide +kernel)) (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "?incipher",
    send sourceTheory m0,
    publicName sourceTheory "?version",
    send sourceTheory m1,
    publicName sourceTheory "?C",
    send sourceTheory m2,
    publicName sourceTheory "?v1",
    publicName sourceTheory "?v2",
    construct sourceTheory "pair" [m3, m4] (by decide +kernel),
    send sourceTheory m5,
    publicName sourceTheory "?a1.1",
    publicName sourceTheory "?a2.1",
    construct sourceTheory "pair" [m6, m7] (by decide +kernel),
    send sourceTheory m8,
    publicName sourceTheory "?CI",
    send sourceTheory m9,
    publicName sourceTheory "?v1.1",
    publicName sourceTheory "?v2.1",
    construct sourceTheory "pair" [m10, m11] (by decide +kernel),
    send sourceTheory m12,
    publicName sourceTheory "?a1",
    publicName sourceTheory "?a2",
    construct sourceTheory "pair" [m13, m14] (by decide +kernel),
    send sourceTheory m15,
    publicName sourceTheory "Negotiate_Algorithms",
    construct sourceTheory "pair" [m1, m15] (by decide +kernel),
    construct sourceTheory "pair" [m16, m17] (by decide +kernel),
    send sourceTheory m18,
    publicName sourceTheory "?axI",
    send sourceTheory m19,
    publicName sourceTheory "Get_Capabilities",
    construct sourceTheory "pair" [m1, m9] (by decide +kernel),
    construct sourceTheory "pair" [m20, m21] (by decide +kernel),
    send sourceTheory m22,
    publicName sourceTheory "Get_Version",
    publicName sourceTheory "1",
    construct sourceTheory "pair" [m23, m24] (by decide +kernel),
    send sourceTheory m25,
    publicName sourceTheory "?CI.1",
    send sourceTheory m26,
    publicName sourceTheory "?v1.2",
    publicName sourceTheory "?v2.2",
    construct sourceTheory "pair" [m27, m28] (by decide +kernel),
    send sourceTheory m29,
    publicName sourceTheory "?a1.2",
    publicName sourceTheory "?a2.2",
    construct sourceTheory "pair" [m30, m31] (by decide +kernel),
    send sourceTheory m32,
    publicName sourceTheory "Algorithms",
    construct sourceTheory "pair" [m1, m19] (by decide +kernel),
    construct sourceTheory "pair" [m33, m34] (by decide +kernel),
    send sourceTheory m35,
    publicName sourceTheory "Capabilities",
    construct sourceTheory "pair" [m1, m2] (by decide +kernel),
    construct sourceTheory "pair" [m36, m37] (by decide +kernel),
    send sourceTheory m38,
    publicName sourceTheory "Version",
    construct sourceTheory "pair" [m39, m5] (by decide +kernel),
    send sourceTheory m40,
    fresh sourceTheory 36,
    fresh sourceTheory 37,
    -- createDevice
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("measure", 37), ("oid", 36)],
        messages := [("a1", m13), ("a2", m14), ("capabilities", m9), ("v1", m10), ("v2", m11)] },
    fresh sourceTheory 42,
    fresh sourceTheory 43,
    -- createDevice
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("measure", 43), ("oid", 42)],
        messages := [("a1", m30), ("a2", m31), ("capabilities", m26), ("v1", m27), ("v2", m28)] },
    fresh sourceTheory 48,
    fresh sourceTheory 49,
    -- createDevice
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("measure", 49), ("oid", 48)],
        messages := [("a1", m6), ("a2", m7), ("capabilities", m2), ("v1", m3), ("v2", m4)] },
    fresh sourceTheory 54,
    -- R_Version_FirstResponse
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("oid", 48), ("oidI", 42), ("tid", 54)],
        messages := [("A", m8), ("AI", m32), ("C", m2), ("CI", m26), ("V", m5), ("VI", m29)] },
    -- R_Capabilities_Response
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("oid", 48), ("oidI", 42), ("tid", 54)],
        messages := [("A", m8), ("C", m2), ("CI", m9), ("V", m5), ("VCATranscript", m48), ("optionsTranscript", m41), ("vx", m1)] },
    -- R_Algorithms_Response
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("oid", 48), ("oidI", 42), ("tid", 54)],
        messages := [("A", m8), ("AI", m15), ("C", m2), ("V", m5), ("VCATranscript", m53), ("ax", m19), ("optionsTranscript", m41), ("vx", m1)] },
    fresh sourceTheory 64,
    -- I_Version_FirstRequest
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("oid", 36), ("oidR", 48), ("tid", 64)],
        messages := [("A", m15), ("AR", m8), ("C", m9), ("CR", m2), ("V", m12), ("VR", m5)] },
    -- I_Capabilities_Request
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("oid", 36), ("oidR", 48), ("tid", 64)],
        messages := [("A", m15), ("C", m9), ("V", m12), ("VCATranscript", m57), ("VR", m5), ("optionsTranscript", m41), ("trash1", m41), ("trash2", m41), ("vx", m1)] },
    -- I_Algorithms_Request
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("oid", 36), ("oidR", 48), ("tid", 64)],
        messages := [("A", m15), ("C", m9), ("CR", m2), ("V", m12), ("VCATranscript", m58), ("optionsTranscript", m41), ("vx", m1)] },
    -- I_Algorithms_ProcessResponse
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("oid", 36), ("oidR", 48), ("tid", 64)],
        messages := [("A", m15), ("C", m9), ("V", m12), ("VCATranscript", m63), ("ax", m19), ("optionsTranscript", m41), ("vx", m1)] },
    fresh sourceTheory 76,
    -- R_Spawn_new_PK_Session
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("oidI", 42), ("oidR", 48), ("sid", 76), ("tidR", 54)],
        messages := [("AR", m8), ("CR", m2), ("VCATranscriptR", m65), ("VR", m5), ("axR", m19), ("digestI", m41), ("optionsTranscriptR", m41), ("pubKI", m41), ("version", m1)] },
    fresh sourceTheory 80,
    -- CreateRootCert
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 80)] },
    fresh sourceTheory 85,
    -- A_getCertHonest
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("ltk", 85), ("oid", 48), ("rootkey", 80)],
        messages := [("A", m8), ("C", m2), ("V", m5)] },
    observe sourceTheory m72,
    send sourceTheory m72,
    fresh sourceTheory 93,
    -- I_Spawn_new_PK_Session
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("oidI", 36), ("oidR", 48), ("rootkey", 80), ("sid", 93), ("tidI", 64)],
        messages := [("AI", m15), ("CI", m9), ("VCATranscriptI", m65), ("VI", m12), ("axI", m19), ("digestR", m41), ("in_pkR", m67), ("optionsTranscriptI", m41), ("somePKR", m41), ("version", m1)] },
    fresh sourceTheory 97,
    fresh sourceTheory 98,
    fresh sourceTheory 99,
    -- I_KE_Request
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
        fresh := [("initSessionId", 99), ("newPrivKey", 98), ("nonce", 97), ("oidI", 36), ("oidR", 48), ("sid", 93), ("tid", 64)],
        messages := [("VCATrancriptI", m65), ("digestR", m73), ("gke", m41), ("messageTranscript", m81), ("pkR", m67), ("version", m1)] },
    observe sourceTheory m91,
    send sourceTheory m91,
    fresh sourceTheory 105,
    fresh sourceTheory 106,
    fresh sourceTheory 107,
    -- R_KE_Response
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("ltkR", 85), ("oidI", 42), ("oidR", 48), ("respNonce", 105), ("respPrivKey", 107), ("respSessionId", 106), ("sid", 76), ("tidR", 54)],
        messages := [("VCATrancript", m65), ("certR", m71), ("gke", m41), ("initSessionId", m83), ("ker", m41), ("messageTranscript", m92), ("nonce", m84), ("publicKey", m87), ("somedigestI", m41), ("somepkI", m41), ("version", m1)] },
    observe sourceTheory m143,
    send sourceTheory m179,
    fresh sourceTheory 113,
    -- A_getCertHonest
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("ltk", 113), ("oid", 36), ("rootkey", 80)],
        messages := [("A", m15), ("C", m9), ("V", m12)] },
    -- I_KE_ProcessAndVerify
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("initSessionId", 99), ("ltkR", 85), ("oidI", 36), ("oidR", 48), ("privKey", 98), ("sid", 93), ("tid", 64)],
        messages := [("K1_Transcript_HMAC", m165), ("K1_Transcript_Sign", m150), ("VCATrancriptI", m65), ("digest", m73), ("in_finished_key", m171), ("messageTranscript", m181), ("respNonce", m95), ("respPublicKey", m97), ("respSessionId", m93), ("rsp", m41), ("somepkR", m67), ("version", m1)] },
    -- I_Finish_Request
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("initSessionId", 99), ("oidI", 36), ("oidR", 48), ("privKey", 98), ("sid", 93), ("tid", 64)],
        messages := [("VCATranscript", m65), ("bindSid", m182), ("digest", m73), ("f", m41), ("handshake_secret", m169), ("init_finished_key", m185), ("messageTranscript", m188), ("resp_finished_key", m171), ("somepkR", m67), ("version", m1)] },
    observe sourceTheory m198,
    send sourceTheory m198,
    fresh sourceTheory 126,
    -- R_Finish_Response
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
        fresh := [("kuid", 126), ("ltkR", 85), ("oidI", 42), ("oidR", 48), ("sid", 76), ("tidR", 54)],
        messages := [("K2_Transcript_HMAC", m194), ("VCATrancript", m65), ("bindSid", m182), ("certR", m71), ("handshake_secret", m169), ("in_finished_key", m185), ("init_finished_key", m185), ("messageTranscript", m187), ("resp_finished_key", m171), ("somedigestI", m41), ("somepkI", m41), ("version", m1)] },
    fresh sourceTheory 130,
    -- R_KeyUpdateEncap_ResponseRespKey
    GroundBindings.protocolStep sourceTheory 36 (by decide) {
        fresh := [("kuid", 126), ("newkuid", 130), ("oidI", 42), ("oidR", 48), ("sid", 76), ("tid", 54)],
        messages := [("bindSid", m182), ("dec_key", m219), ("enc_key", m222), ("incipher", m0), ("own_master_secret", m221), ("partner_master_secret", m217), ("version", m1)] },
    observe sourceTheory m230,
    send sourceTheory m230,
    observe sourceTheory m212,
    send sourceTheory m212,
    fresh sourceTheory 138,
    -- I_Finish_ProcessAndVerify
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
        fresh := [("initSessionId", 99), ("kuid", 138), ("ltkI", 113), ("oidI", 36), ("oidR", 48), ("privKey", 98), ("sid", 93), ("tid", 64)],
        messages := [("K1_Transcript_HMAC", m208), ("VCATranscript", m65), ("bindSid", m182), ("certI", m235), ("digest", m73), ("handshake_secret", m169), ("in_finished_key", m171), ("init_finished_key", m185), ("messageTranscript", m236), ("resp_finished_key", m171), ("somepkR", m67), ("version", m1)] },
    fresh sourceTheory 141,
    -- I_KeyUpdateEncapAck_RequestRespKey
    GroundBindings.protocolStep sourceTheory 37 (by decide) {
        fresh := [("kuid", 138), ("newkuid", 141), ("oidI", 36), ("oidR", 48), ("sid", 93), ("tid", 64)],
        messages := [("bindSid", m182), ("dec_key", m222), ("enc_key", m219), ("new_enc_key", m229), ("own_master_secret", m217), ("partner_master_secret", m221), ("version", m1)] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_CurrentKey {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CurrentKey" xs q) :
    (q = 109 ∧ xs = [cls m237.term, cls m238.term, cls m239.term]) ∨
    (q = 117 ∧ xs = [cls m240.term, cls m241.term, cls m242.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(109, [m237.term, m238.term, m239.term]), (117, [m240.term, m241.term, m242.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_CurrentSesion {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CurrentSesion" xs q) :
    (q = 109 ∧ xs = [cls m237.term, cls m238.term]) ∨
    (q = 117 ∧ xs = [cls m240.term, cls m241.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(109, [m237.term, m238.term]), (117, [m240.term, m241.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_CurrentThreadI {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CurrentThreadI" xs q) :
    (q = 74 ∧ xs = [cls m240.term, cls m231.term, cls m68.term]) ∨
    (q = 75 ∧ xs = [cls m240.term, cls m231.term, cls m68.term]) ∨
    (q = 76 ∧ xs = [cls m240.term, cls m231.term, cls m68.term]) ∨
    (q = 77 ∧ xs = [cls m240.term, cls m231.term, cls m68.term]) ∨
    (q = 87 ∧ xs = [cls m240.term, cls m231.term, cls m68.term]) ∨
    (q = 91 ∧ xs = [cls m240.term, cls m231.term, cls m68.term]) ∨
    (q = 102 ∧ xs = [cls m240.term, cls m231.term, cls m68.term]) ∨
    (q = 103 ∧ xs = [cls m240.term, cls m231.term, cls m68.term]) ∨
    (q = 115 ∧ xs = [cls m240.term, cls m231.term, cls m68.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(74, [m240.term, m231.term, m68.term]), (75, [m240.term, m231.term, m68.term]), (76, [m240.term, m231.term, m68.term]), (77, [m240.term, m231.term, m68.term]), (87, [m240.term, m231.term, m68.term]), (91, [m240.term, m231.term, m68.term]), (102, [m240.term, m231.term, m68.term]), (103, [m240.term, m231.term, m68.term]), (115, [m240.term, m231.term, m68.term])] at hr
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
    (q = 70 ∧ xs = [cls m237.term, cls m243.term, cls m68.term]) ∨
    (q = 71 ∧ xs = [cls m237.term, cls m243.term, cls m68.term]) ∨
    (q = 72 ∧ xs = [cls m237.term, cls m243.term, cls m68.term]) ∨
    (q = 79 ∧ xs = [cls m237.term, cls m243.term, cls m68.term]) ∨
    (q = 97 ∧ xs = [cls m237.term, cls m243.term, cls m68.term]) ∨
    (q = 107 ∧ xs = [cls m237.term, cls m243.term, cls m68.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(70, [m237.term, m243.term, m68.term]), (71, [m237.term, m243.term, m68.term]), (72, [m237.term, m243.term, m68.term]), (79, [m237.term, m243.term, m68.term]), (97, [m237.term, m243.term, m68.term]), (107, [m237.term, m243.term, m68.term])] at hr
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
    (q = 87 ∧ xs = [cls m241.term, cls m240.term, cls m231.term, cls m68.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(87, [m241.term, m240.term, m231.term, m68.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_InitPartnerKeyUpdate {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "InitPartnerKeyUpdate" xs q) :
    (q = 117 ∧ xs = [cls m240.term, cls m241.term, cls m242.term, cls m228.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(117, [m240.term, m241.term, m242.term, m228.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_InitReachVCA {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "InitReachVCA" xs q) :
    (q = 77 ∧ xs = [cls m240.term, cls m231.term, cls m68.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(77, [m240.term, m231.term, m68.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_KeyUpdate {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "KeyUpdate" xs q) :
    (q = 107 ∧ xs = [cls m237.term, cls m238.term, cls m239.term]) ∨
    (q = 109 ∧ xs = [cls m237.term, cls m238.term, cls m244.term]) ∨
    (q = 115 ∧ xs = [cls m240.term, cls m241.term, cls m242.term]) ∨
    (q = 117 ∧ xs = [cls m240.term, cls m241.term, cls m245.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(107, [m237.term, m238.term, m239.term]), (109, [m237.term, m238.term, m244.term]), (115, [m240.term, m241.term, m242.term]), (117, [m240.term, m241.term, m245.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))

private theorem possibilities_OneCert {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OneCert" xs q) :
    (q = 83 ∧ xs = [cls m68.term]) ∨
    (q = 101 ∧ xs = [cls m231.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(83, [m68.term]), (101, [m231.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_OnlyOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyOnce" xs q) :
    (q = 117 ∧ xs = [cls m240.term, cls m241.term, cls m242.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(117, [m240.term, m241.term, m242.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RKEyUpdateVerif {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RKEyUpdateVerif" xs q) :
    (q = 109 ∧ xs = [cls m238.term, cls m237.term, cls m239.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(109, [m238.term, m237.term, m239.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RStartKEX {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RStartKEX" xs q) :
    (q = 79 ∧ xs = [cls m238.term, cls m237.term, cls m243.term, cls m68.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(79, [m238.term, m237.term, m243.term, m68.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ReceiveFinish {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ReceiveFinish" xs q) :
    (q = 115 ∧ xs = [cls m241.term, cls m240.term, cls m231.term, cls m68.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(115, [m241.term, m240.term, m231.term, m68.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ReceiveKeyExchange {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ReceiveKeyExchange" xs q) :
    (q = 102 ∧ xs = [cls m241.term, cls m240.term, cls m231.term, cls m68.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(102, [m241.term, m240.term, m231.term, m68.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RespOwnKeyUpdate {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RespOwnKeyUpdate" xs q) :
    (q = 109 ∧ xs = [cls m237.term, cls m238.term, cls m239.term, cls m228.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(109, [m237.term, m238.term, m239.term, m228.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RespReachVCA {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RespReachVCA" xs q) :
    (q = 72 ∧ xs = [cls m237.term, cls m243.term, cls m68.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(72, [m237.term, m243.term, m68.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RootOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RootOnce" xs q) :
    (q = 81 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(81, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_SendKEResponse {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "SendKEResponse" xs q) :
    (q = 97 ∧ xs = [cls m238.term, cls m237.term, cls m243.term, cls m68.term, cls m93.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(97, [m238.term, m237.term, m243.term, m68.term, m93.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_StartFinishKE {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "StartFinishKE" xs q) :
    (q = 103 ∧ xs = [cls m241.term, cls m240.term, cls m231.term, cls m68.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(103, [m241.term, m240.term, m231.term, m68.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_StartThreadI {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "StartThreadI" xs q) :
    (q = 74 ∧ xs = [cls m240.term, cls m231.term, cls m68.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(74, [m240.term, m231.term, m68.term])] at hr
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
  have apart0 : cls m231.term ≠ cls m68.term :=
    distinctFreeMessages m231.term m68.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
  have apart0 : cls m239.term ≠ cls m242.term :=
    distinctFreeMessages m239.term m242.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls m239.term ≠ cls m244.term :=
    distinctFreeMessages m239.term m244.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart2 : cls m239.term ≠ cls m245.term :=
    distinctFreeMessages m239.term m245.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart3 : cls m242.term ≠ cls m244.term :=
    distinctFreeMessages m242.term m244.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart4 : cls m242.term ≠ cls m245.term :=
    distinctFreeMessages m242.term m245.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart5 : cls m244.term ≠ cls m245.term :=
    distinctFreeMessages m244.term m245.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart6 : cls m238.term ≠ cls m241.term :=
    distinctFreeMessages m238.term m241.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart7 : cls m237.term ≠ cls m240.term :=
    distinctFreeMessages m237.term m240.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_singleKeyUpdate : Models sourceTheory.sig (actionsTrace witness) spdm_kex.singleKeyUpdate.deep := by
  intro θ _
  change (∀ (msg_tid : Message), InDomain sourceTheory.sig .msg msg_tid → (∀ (msg_sid : Message), InDomain sourceTheory.sig .msg msg_sid → (∀ (msg_kuid : Message), InDomain sourceTheory.sig .msg msg_kuid → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyOnce" [cls msg_tid, cls msg_sid, cls msg_kuid] time_i) ∧ (observed "OnlyOnce" [cls msg_tid, cls msg_sid, cls msg_kuid] time_j)) → (time_i = time_j)))))))
  intro msg_tid _ msg_sid _ msg_kuid _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_OnlyOnce h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_OnlyOnce h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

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

theorem proof : spdm_kex.can_keyupdate_resp := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m237.term, m237.built, m240.term, m240.built, m238.term, m238.built, m241.term, m241.built, m239.term, m239.built, m242.term, m242.built, m228.term, m228.built, 109, 117,
    ⟨⟨109, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩, ⟨⟨117, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩, ⟨(by decide : (109 : Rat) < 117), ⟨(by rintro ⟨_, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by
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
      exact (absent (steps := witness) (f := _) (by rfl) h0).elim), ⟨(by
      change (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_kuid1 : Message), InDomain sourceTheory.sig .msg msg_kuid1 → (∀ (msg_kuid2 : Message), InDomain sourceTheory.sig .msg msg_kuid2 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "RKEyUpdateVerif" [cls msg_tid1, cls msg_sid1, cls msg_kuid1] time_x) ∧ (observed "RKEyUpdateVerif" [cls msg_tid2, cls msg_sid2, cls msg_kuid2] time_y)) → (time_x = time_y))))))))))
      intro msg_tid1 _ msg_tid2 _ msg_sid1 _ msg_sid2 _ msg_kuid1 _ msg_kuid2 _ time_x time_y
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_RKEyUpdateVerif h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_RKEyUpdateVerif h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_kuid1 : Message), InDomain sourceTheory.sig .msg msg_kuid1 → (∀ (msg_kuid2 : Message), InDomain sourceTheory.sig .msg msg_kuid2 → (∀ (msg_k1 : Message), InDomain sourceTheory.sig .msg msg_k1 → (∀ (msg_k2 : Message), InDomain sourceTheory.sig .msg msg_k2 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "RespOwnKeyUpdate" [cls msg_tid1, cls msg_sid1, cls msg_kuid1, cls msg_k1] time_x) ∧ (observed "RespOwnKeyUpdate" [cls msg_tid2, cls msg_sid2, cls msg_kuid2, cls msg_k2] time_y)) → (time_x = time_y))))))))))))
      intro msg_tid1 _ msg_tid2 _ msg_sid1 _ msg_sid2 _ msg_kuid1 _ msg_kuid2 _ msg_k1 _ msg_k2 _ time_x time_y
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_RespOwnKeyUpdate h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_RespOwnKeyUpdate h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), (by
      change (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_kuid1 : Message), InDomain sourceTheory.sig .msg msg_kuid1 → (∀ (msg_kuid2 : Message), InDomain sourceTheory.sig .msg msg_kuid2 → (∀ (msg_k1 : Message), InDomain sourceTheory.sig .msg msg_k1 → (∀ (msg_k2 : Message), InDomain sourceTheory.sig .msg msg_k2 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "InitPartnerKeyUpdate" [cls msg_tid1, cls msg_sid1, cls msg_kuid1, cls msg_k1] time_x) ∧ (observed "InitPartnerKeyUpdate" [cls msg_tid2, cls msg_sid2, cls msg_kuid2, cls msg_k2] time_y)) → (time_x = time_y))))))))))))
      intro msg_tid1 _ msg_tid2 _ msg_sid1 _ msg_sid2 _ msg_kuid1 _ msg_kuid2 _ msg_k1 _ msg_k2 _ time_x time_y
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_InitPartnerKeyUpdate h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_InitPartnerKeyUpdate h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end spdm_kex.can_keyupdate_resp
