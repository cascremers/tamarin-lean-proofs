import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.Trace
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality

namespace spdm_kex.can_keyupdate_all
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
private def m33 : Value sourceTheory.sig := .pub "?CI"
private def m34 : Value sourceTheory.sig := .pub "?v1.2"
private def m35 : Value sourceTheory.sig := .pub "?v2.2"
private def m36 : Value sourceTheory.sig := .app "pair" [m34, m35] (by decide)
private def m37 : Value sourceTheory.sig := .pub "?a1.2"
private def m38 : Value sourceTheory.sig := .pub "?a2.2"
private def m39 : Value sourceTheory.sig := .app "pair" [m37, m38] (by decide)
private def m40 : Value sourceTheory.sig := .pub "NULL"
private def m41 : Value sourceTheory.sig := .app "pair" [m16, m40] (by decide)
private def m42 : Value sourceTheory.sig := .app "pair" [m30, m32] (by decide)
private def m43 : Value sourceTheory.sig := .app "pair" [m24, m40] (by decide)
private def m44 : Value sourceTheory.sig := .app "pair" [m22, m23] (by decide)
private def m45 : Value sourceTheory.sig := .app "union" [m43, m44] (by decide)
private def m46 : Value sourceTheory.sig := .app "union" [m42, m45] (by decide)
private def m47 : Value sourceTheory.sig := .app "union" [m41, m46] (by decide)
private def m48 : Value sourceTheory.sig := .app "pair" [m19, m21] (by decide)
private def m49 : Value sourceTheory.sig := .app "pair" [m27, m29] (by decide)
private def m50 : Value sourceTheory.sig := .app "union" [m42, m44] (by decide)
private def m51 : Value sourceTheory.sig := .app "union" [m49, m50] (by decide)
private def m52 : Value sourceTheory.sig := .app "union" [m48, m51] (by decide)
private def m53 : Value sourceTheory.sig := .app "pair" [m16, m18] (by decide)
private def m54 : Value sourceTheory.sig := .app "pair" [m24, m26] (by decide)
private def m55 : Value sourceTheory.sig := .app "union" [m54, m44] (by decide)
private def m56 : Value sourceTheory.sig := .app "union" [m42, m55] (by decide)
private def m57 : Value sourceTheory.sig := .app "union" [m49, m56] (by decide)
private def m58 : Value sourceTheory.sig := .app "union" [m48, m57] (by decide)
private def m59 : Value sourceTheory.sig := .app "union" [m53, m58] (by decide)
private def m60 : Value sourceTheory.sig := .app "pair" [m19, m40] (by decide)
private def m61 : Value sourceTheory.sig := .app "union" [m42, m43] (by decide)
private def m62 : Value sourceTheory.sig := .app "union" [m60, m61] (by decide)
private def m63 : Value sourceTheory.sig := .app "union" [m41, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "union" [m41, m51] (by decide)
private def m65 : Value sourceTheory.sig := .fresh 83
private def m66 : Value sourceTheory.sig := .app "pk" [m65] (by decide)
private def m67 : Value sourceTheory.sig := .fresh 34
private def m68 : Value sourceTheory.sig := .app "pair" [m67, m66] (by decide)
private def m69 : Value sourceTheory.sig := .fresh 78
private def m70 : Value sourceTheory.sig := .app "sign" [m68, m69] (by decide)
private def m71 : Value sourceTheory.sig := .app "pair" [m66, m70] (by decide)
private def m72 : Value sourceTheory.sig := .app "h" [m70] (by decide)
private def m73 : Value sourceTheory.sig := .pub "Finish"
private def m74 : Value sourceTheory.sig := .app "pair" [m73, m40] (by decide)
private def m75 : Value sourceTheory.sig := .pub "Finish_Rsp"
private def m76 : Value sourceTheory.sig := .app "pair" [m75, m40] (by decide)
private def m77 : Value sourceTheory.sig := .pub "Key_Exchange_Resp"
private def m78 : Value sourceTheory.sig := .app "pair" [m77, m40] (by decide)
private def m79 : Value sourceTheory.sig := .app "union" [m76, m78] (by decide)
private def m80 : Value sourceTheory.sig := .app "union" [m74, m79] (by decide)
private def m81 : Value sourceTheory.sig := .pub "Get_Key_Exchange"
private def m82 : Value sourceTheory.sig := .fresh 103
private def m83 : Value sourceTheory.sig := .fresh 101
private def m84 : Value sourceTheory.sig := .pub "g"
private def m85 : Value sourceTheory.sig := .fresh 102
private def m86 : Value sourceTheory.sig := .app "exp" [m84, m85] (by decide)
private def m87 : Value sourceTheory.sig := .app "pair" [m83, m86] (by decide)
private def m88 : Value sourceTheory.sig := .app "pair" [m82, m87] (by decide)
private def m89 : Value sourceTheory.sig := .app "pair" [m0, m88] (by decide)
private def m90 : Value sourceTheory.sig := .app "pair" [m81, m89] (by decide)
private def m91 : Value sourceTheory.sig := .app "union" [m74, m76] (by decide)
private def m92 : Value sourceTheory.sig := .fresh 110
private def m93 : Value sourceTheory.sig := .pub "No_Mutual_auth"
private def m94 : Value sourceTheory.sig := .fresh 109
private def m95 : Value sourceTheory.sig := .fresh 111
private def m96 : Value sourceTheory.sig := .app "exp" [m84, m95] (by decide)
private def m97 : Value sourceTheory.sig := .pub "Key_Exchange_Resp_Signing"
private def m98 : Value sourceTheory.sig := .app "pair" [m81, m90] (by decide)
private def m99 : Value sourceTheory.sig := .app "pair" [m40, m40] (by decide)
private def m100 : Value sourceTheory.sig := .app "pair" [m96, m99] (by decide)
private def m101 : Value sourceTheory.sig := .app "pair" [m94, m100] (by decide)
private def m102 : Value sourceTheory.sig := .app "pair" [m93, m101] (by decide)
private def m103 : Value sourceTheory.sig := .app "pair" [m92, m102] (by decide)
private def m104 : Value sourceTheory.sig := .app "pair" [m0, m103] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m77, m104] (by decide)
private def m106 : Value sourceTheory.sig := .app "pair" [m77, m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "union" [m106, m91] (by decide)
private def m108 : Value sourceTheory.sig := .app "union" [m98, m107] (by decide)
private def m109 : Value sourceTheory.sig := .app "pair" [m72, m108] (by decide)
private def m110 : Value sourceTheory.sig := .app "pair" [m59, m109] (by decide)
private def m111 : Value sourceTheory.sig := .app "pair" [m97, m110] (by decide)
private def m112 : Value sourceTheory.sig := .app "pair" [m0, m111] (by decide)
private def m113 : Value sourceTheory.sig := .app "h" [m112] (by decide)
private def m114 : Value sourceTheory.sig := .app "sign" [m113, m65] (by decide)
private def m115 : Value sourceTheory.sig := .app "pair" [m114, m40] (by decide)
private def m116 : Value sourceTheory.sig := .app "pair" [m96, m115] (by decide)
private def m117 : Value sourceTheory.sig := .app "pair" [m94, m116] (by decide)
private def m118 : Value sourceTheory.sig := .app "pair" [m93, m117] (by decide)
private def m119 : Value sourceTheory.sig := .app "pair" [m92, m118] (by decide)
private def m120 : Value sourceTheory.sig := .app "pair" [m0, m119] (by decide)
private def m121 : Value sourceTheory.sig := .app "pair" [m77, m120] (by decide)
private def m122 : Value sourceTheory.sig := .app "pair" [m77, m121] (by decide)
private def m123 : Value sourceTheory.sig := .app "union" [m122, m91] (by decide)
private def m124 : Value sourceTheory.sig := .app "union" [m98, m123] (by decide)
private def m125 : Value sourceTheory.sig := .app "pair" [m72, m124] (by decide)
private def m126 : Value sourceTheory.sig := .app "pair" [m59, m125] (by decide)
private def m127 : Value sourceTheory.sig := .app "h" [m126] (by decide)
private def m128 : Value sourceTheory.sig := .app "exp" [m86, m95] (by decide)
private def m129 : Value sourceTheory.sig := .pub "salt_o"
private def m130 : Value sourceTheory.sig := .app "hmac" [m128, m129] (by decide)
private def m131 : Value sourceTheory.sig := .pub "resp_hs_data"
private def m132 : Value sourceTheory.sig := .app "hkdf" [m130, m127, m131] (by decide)
private def m133 : Value sourceTheory.sig := .pub "finished"
private def m134 : Value sourceTheory.sig := .app "hkdf" [m132, m0, m133] (by decide)
private def m135 : Value sourceTheory.sig := .app "hmac" [m127, m134] (by decide)
private def m136 : Value sourceTheory.sig := .app "pair" [m114, m135] (by decide)
private def m137 : Value sourceTheory.sig := .app "pair" [m96, m136] (by decide)
private def m138 : Value sourceTheory.sig := .app "pair" [m94, m137] (by decide)
private def m139 : Value sourceTheory.sig := .app "pair" [m93, m138] (by decide)
private def m140 : Value sourceTheory.sig := .app "pair" [m92, m139] (by decide)
private def m141 : Value sourceTheory.sig := .app "pair" [m0, m140] (by decide)
private def m142 : Value sourceTheory.sig := .app "pair" [m77, m141] (by decide)
private def m143 : Value sourceTheory.sig := .app "union" [m98, m106] (by decide)
private def m144 : Value sourceTheory.sig := .app "union" [m76, m143] (by decide)
private def m145 : Value sourceTheory.sig := .app "union" [m74, m144] (by decide)
private def m146 : Value sourceTheory.sig := .app "pair" [m72, m145] (by decide)
private def m147 : Value sourceTheory.sig := .app "pair" [m59, m146] (by decide)
private def m148 : Value sourceTheory.sig := .app "pair" [m97, m147] (by decide)
private def m149 : Value sourceTheory.sig := .app "pair" [m0, m148] (by decide)
private def m150 : Value sourceTheory.sig := .app "h" [m149] (by decide)
private def m151 : Value sourceTheory.sig := .app "sign" [m150, m65] (by decide)
private def m152 : Value sourceTheory.sig := .app "pair" [m151, m40] (by decide)
private def m153 : Value sourceTheory.sig := .app "pair" [m96, m152] (by decide)
private def m154 : Value sourceTheory.sig := .app "pair" [m94, m153] (by decide)
private def m155 : Value sourceTheory.sig := .app "pair" [m93, m154] (by decide)
private def m156 : Value sourceTheory.sig := .app "pair" [m92, m155] (by decide)
private def m157 : Value sourceTheory.sig := .app "pair" [m0, m156] (by decide)
private def m158 : Value sourceTheory.sig := .app "pair" [m77, m157] (by decide)
private def m159 : Value sourceTheory.sig := .app "pair" [m77, m158] (by decide)
private def m160 : Value sourceTheory.sig := .app "union" [m98, m159] (by decide)
private def m161 : Value sourceTheory.sig := .app "union" [m76, m160] (by decide)
private def m162 : Value sourceTheory.sig := .app "union" [m74, m161] (by decide)
private def m163 : Value sourceTheory.sig := .app "pair" [m72, m162] (by decide)
private def m164 : Value sourceTheory.sig := .app "pair" [m59, m163] (by decide)
private def m165 : Value sourceTheory.sig := .app "h" [m164] (by decide)
private def m166 : Value sourceTheory.sig := .app "mult" [m85, m95] (by decide)
private def m167 : Value sourceTheory.sig := .app "exp" [m84, m166] (by decide)
private def m168 : Value sourceTheory.sig := .app "hmac" [m167, m129] (by decide)
private def m169 : Value sourceTheory.sig := .app "hkdf" [m168, m165, m131] (by decide)
private def m170 : Value sourceTheory.sig := .app "hkdf" [m169, m0, m133] (by decide)
private def m171 : Value sourceTheory.sig := .app "hmac" [m165, m170] (by decide)
private def m172 : Value sourceTheory.sig := .app "pair" [m151, m171] (by decide)
private def m173 : Value sourceTheory.sig := .app "pair" [m96, m172] (by decide)
private def m174 : Value sourceTheory.sig := .app "pair" [m94, m173] (by decide)
private def m175 : Value sourceTheory.sig := .app "pair" [m93, m174] (by decide)
private def m176 : Value sourceTheory.sig := .app "pair" [m92, m175] (by decide)
private def m177 : Value sourceTheory.sig := .app "pair" [m0, m176] (by decide)
private def m178 : Value sourceTheory.sig := .app "pair" [m77, m177] (by decide)
private def m179 : Value sourceTheory.sig := .app "union" [m76, m98] (by decide)
private def m180 : Value sourceTheory.sig := .app "union" [m74, m179] (by decide)
private def m181 : Value sourceTheory.sig := .app "sid" [m82, m92] (by decide)
private def m182 : Value sourceTheory.sig := .pub "init_hs_data"
private def m183 : Value sourceTheory.sig := .app "hkdf" [m168, m165, m182] (by decide)
private def m184 : Value sourceTheory.sig := .app "hkdf" [m183, m0, m133] (by decide)
private def m185 : Value sourceTheory.sig := .app "pair" [m77, m178] (by decide)
private def m186 : Value sourceTheory.sig := .app "union" [m98, m185] (by decide)
private def m187 : Value sourceTheory.sig := .app "union" [m76, m186] (by decide)
private def m188 : Value sourceTheory.sig := .app "pair" [m0, m40] (by decide)
private def m189 : Value sourceTheory.sig := .app "pair" [m73, m188] (by decide)
private def m190 : Value sourceTheory.sig := .app "pair" [m73, m189] (by decide)
private def m191 : Value sourceTheory.sig := .app "union" [m190, m187] (by decide)
private def m192 : Value sourceTheory.sig := .app "pair" [m72, m191] (by decide)
private def m193 : Value sourceTheory.sig := .app "pair" [m59, m192] (by decide)
private def m194 : Value sourceTheory.sig := .app "h" [m193] (by decide)
private def m195 : Value sourceTheory.sig := .app "hmac" [m194, m184] (by decide)
private def m196 : Value sourceTheory.sig := .app "pair" [m0, m195] (by decide)
private def m197 : Value sourceTheory.sig := .app "pair" [m73, m196] (by decide)
private def m198 : Value sourceTheory.sig := .app "pair" [m73, m197] (by decide)
private def m199 : Value sourceTheory.sig := .app "pair" [m75, m188] (by decide)
private def m200 : Value sourceTheory.sig := .app "union" [m199, m186] (by decide)
private def m201 : Value sourceTheory.sig := .app "union" [m198, m200] (by decide)
private def m202 : Value sourceTheory.sig := .app "pair" [m72, m201] (by decide)
private def m203 : Value sourceTheory.sig := .app "pair" [m59, m202] (by decide)
private def m204 : Value sourceTheory.sig := .app "h" [m203] (by decide)
private def m205 : Value sourceTheory.sig := .app "hmac" [m204, m170] (by decide)
private def m206 : Value sourceTheory.sig := .app "pair" [m0, m205] (by decide)
private def m207 : Value sourceTheory.sig := .app "pair" [m75, m206] (by decide)
private def m208 : Value sourceTheory.sig := .fresh 60
private def m209 : Value sourceTheory.sig := .fresh 89
private def m210 : Value sourceTheory.sig := .app "pk" [m209] (by decide)
private def m211 : Value sourceTheory.sig := .app "pair" [m208, m210] (by decide)
private def m212 : Value sourceTheory.sig := .app "sign" [m211, m69] (by decide)
private def m213 : Value sourceTheory.sig := .app "union" [m198, m186] (by decide)
private def m214 : Value sourceTheory.sig := .pub "derived"
private def m215 : Value sourceTheory.sig := .app "hkdf" [m168, m0, m214] (by decide)
private def m216 : Value sourceTheory.sig := .pub "0_filled"
private def m217 : Value sourceTheory.sig := .app "hmac" [m215, m216] (by decide)
private def m218 : Value sourceTheory.sig := .app "pair" [m75, m207] (by decide)
private def m219 : Value sourceTheory.sig := .app "union" [m218, m186] (by decide)
private def m220 : Value sourceTheory.sig := .app "union" [m198, m219] (by decide)
private def m221 : Value sourceTheory.sig := .pub "resp_app_data"
private def m222 : Value sourceTheory.sig := .app "hkdf" [m217, m220, m221] (by decide)
private def m223 : Value sourceTheory.sig := .pub "key"
private def m224 : Value sourceTheory.sig := .app "hkdf" [m222, m0, m223] (by decide)
private def m225 : Value sourceTheory.sig := .pub "init_app_data"
private def m226 : Value sourceTheory.sig := .app "hkdf" [m217, m220, m225] (by decide)
private def m227 : Value sourceTheory.sig := .app "hkdf" [m226, m0, m223] (by decide)
private def m228 : Value sourceTheory.sig := .pub "Key_Update"
private def m229 : Value sourceTheory.sig := .pub "VerifyAllKey"
private def m230 : Value sourceTheory.sig := .app "pair" [m0, m229] (by decide)
private def m231 : Value sourceTheory.sig := .app "pair" [m228, m230] (by decide)
private def m232 : Value sourceTheory.sig := .pub "binstr"
private def m233 : Value sourceTheory.sig := .app "hkdf" [m226, m0, m232] (by decide)
private def m234 : Value sourceTheory.sig := .app "hkdf" [m233, m0, m223] (by decide)
private def m235 : Value sourceTheory.sig := .app "senc" [m231, m234] (by decide)
private def m236 : Value sourceTheory.sig := .fresh 66
private def m237 : Value sourceTheory.sig := .fresh 97
private def m238 : Value sourceTheory.sig := .fresh 130
private def m239 : Value sourceTheory.sig := .fresh 46
private def m240 : Value sourceTheory.sig := .fresh 56
private def m241 : Value sourceTheory.sig := .fresh 124
private def m242 : Value sourceTheory.sig := .fresh 40
private def m243 : Value sourceTheory.sig := .app "hkdf" [m222, m0, m232] (by decide)
private def m244 : Value sourceTheory.sig := .fresh 133
private def m245 : Value sourceTheory.sig := .fresh 139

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
    publicName sourceTheory "?CI",
    send sourceTheory m33,
    publicName sourceTheory "?v1.2",
    publicName sourceTheory "?v2.2",
    construct sourceTheory "pair" [m34, m35] (by decide +kernel),
    send sourceTheory m36,
    publicName sourceTheory "?a1.2",
    publicName sourceTheory "?a2.2",
    construct sourceTheory "pair" [m37, m38] (by decide +kernel),
    send sourceTheory m39,
    fresh sourceTheory 34,
    fresh sourceTheory 35,
    -- createDevice
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("measure", 35), ("oid", 34)],
        messages := [("a1", m12), ("a2", m13), ("capabilities", m8), ("v1", m9), ("v2", m10)] },
    fresh sourceTheory 40,
    fresh sourceTheory 41,
    -- createDevice
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("measure", 41), ("oid", 40)],
        messages := [("a1", m37), ("a2", m38), ("capabilities", m33), ("v1", m34), ("v2", m35)] },
    fresh sourceTheory 46,
    -- R_Version_FirstResponse
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("oid", 34), ("oidI", 40), ("tid", 46)],
        messages := [("A", m14), ("AI", m39), ("C", m8), ("CI", m33), ("V", m11), ("VI", m36)] },
    -- R_Capabilities_Response
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("oid", 34), ("oidI", 40), ("tid", 46)],
        messages := [("A", m14), ("C", m8), ("CI", m1), ("V", m11), ("VCATranscript", m47), ("optionsTranscript", m40), ("vx", m0)] },
    -- R_Algorithms_Response
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("oid", 34), ("oidI", 40), ("tid", 46)],
        messages := [("A", m14), ("AI", m7), ("C", m8), ("V", m11), ("VCATranscript", m52), ("ax", m15), ("optionsTranscript", m40), ("vx", m0)] },
    fresh sourceTheory 56,
    -- R_Spawn_new_PK_Session
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("oidI", 40), ("oidR", 34), ("sid", 56), ("tidR", 46)],
        messages := [("AR", m14), ("CR", m8), ("VCATranscriptR", m59), ("VR", m11), ("axR", m15), ("digestI", m40), ("optionsTranscriptR", m40), ("pubKI", m40), ("version", m0)] },
    fresh sourceTheory 60,
    fresh sourceTheory 61,
    -- createDevice
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("measure", 61), ("oid", 60)],
        messages := [("a1", m5), ("a2", m6), ("capabilities", m1), ("v1", m2), ("v2", m3)] },
    fresh sourceTheory 66,
    -- I_Version_FirstRequest
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("oid", 60), ("oidR", 34), ("tid", 66)],
        messages := [("A", m7), ("AR", m14), ("C", m1), ("CR", m8), ("V", m4), ("VR", m11)] },
    -- I_Capabilities_Request
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("oid", 60), ("oidR", 34), ("tid", 66)],
        messages := [("A", m7), ("C", m1), ("V", m4), ("VCATranscript", m63), ("VR", m11), ("optionsTranscript", m40), ("trash1", m40), ("trash2", m40), ("vx", m0)] },
    -- I_Algorithms_Request
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("oid", 60), ("oidR", 34), ("tid", 66)],
        messages := [("A", m7), ("C", m1), ("CR", m8), ("V", m4), ("VCATranscript", m64), ("optionsTranscript", m40), ("vx", m0)] },
    -- I_Algorithms_ProcessResponse
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("oid", 60), ("oidR", 34), ("tid", 66)],
        messages := [("A", m7), ("C", m1), ("V", m4), ("VCATranscript", m58), ("ax", m15), ("optionsTranscript", m40), ("vx", m0)] },
    fresh sourceTheory 78,
    -- CreateRootCert
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 78)] },
    fresh sourceTheory 83,
    -- A_getCertHonest
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("ltk", 83), ("oid", 34), ("rootkey", 78)],
        messages := [("A", m14), ("C", m8), ("V", m11)] },
    fresh sourceTheory 89,
    -- A_getCertHonest
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("ltk", 89), ("oid", 60), ("rootkey", 78)],
        messages := [("A", m7), ("C", m1), ("V", m4)] },
    observe sourceTheory m71,
    send sourceTheory m71,
    fresh sourceTheory 97,
    -- I_Spawn_new_PK_Session
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("oidI", 60), ("oidR", 34), ("rootkey", 78), ("sid", 97), ("tidI", 66)],
        messages := [("AI", m7), ("CI", m1), ("VCATranscriptI", m59), ("VI", m4), ("axI", m15), ("digestR", m40), ("in_pkR", m66), ("optionsTranscriptI", m40), ("somePKR", m40), ("version", m0)] },
    fresh sourceTheory 101,
    fresh sourceTheory 102,
    fresh sourceTheory 103,
    -- I_KE_Request
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
        fresh := [("initSessionId", 103), ("newPrivKey", 102), ("nonce", 101), ("oidI", 60), ("oidR", 34), ("sid", 97), ("tid", 66)],
        messages := [("VCATrancriptI", m59), ("digestR", m72), ("gke", m40), ("messageTranscript", m80), ("pkR", m66), ("version", m0)] },
    observe sourceTheory m90,
    send sourceTheory m90,
    fresh sourceTheory 109,
    fresh sourceTheory 110,
    fresh sourceTheory 111,
    -- R_KE_Response
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("ltkR", 83), ("oidI", 40), ("oidR", 34), ("respNonce", 109), ("respPrivKey", 111), ("respSessionId", 110), ("sid", 56), ("tidR", 46)],
        messages := [("VCATrancript", m59), ("certR", m70), ("gke", m40), ("initSessionId", m82), ("ker", m40), ("messageTranscript", m91), ("nonce", m83), ("publicKey", m86), ("somedigestI", m40), ("somepkI", m40), ("version", m0)] },
    observe sourceTheory m142,
    send sourceTheory m178,
    -- I_KE_ProcessAndVerify
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("initSessionId", 103), ("ltkR", 83), ("oidI", 60), ("oidR", 34), ("privKey", 102), ("sid", 97), ("tid", 66)],
        messages := [("K1_Transcript_HMAC", m164), ("K1_Transcript_Sign", m149), ("VCATrancriptI", m59), ("digest", m72), ("in_finished_key", m170), ("messageTranscript", m180), ("respNonce", m94), ("respPublicKey", m96), ("respSessionId", m92), ("rsp", m40), ("somepkR", m66), ("version", m0)] },
    -- I_Finish_Request
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("initSessionId", 103), ("oidI", 60), ("oidR", 34), ("privKey", 102), ("sid", 97), ("tid", 66)],
        messages := [("VCATranscript", m59), ("bindSid", m181), ("digest", m72), ("f", m40), ("handshake_secret", m168), ("init_finished_key", m184), ("messageTranscript", m187), ("resp_finished_key", m170), ("somepkR", m66), ("version", m0)] },
    observe sourceTheory m197,
    send sourceTheory m197,
    fresh sourceTheory 124,
    -- R_Finish_Response
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
        fresh := [("kuid", 124), ("ltkR", 83), ("oidI", 40), ("oidR", 34), ("sid", 56), ("tidR", 46)],
        messages := [("K2_Transcript_HMAC", m193), ("VCATrancript", m59), ("bindSid", m181), ("certR", m70), ("handshake_secret", m168), ("in_finished_key", m184), ("init_finished_key", m184), ("messageTranscript", m186), ("resp_finished_key", m170), ("somedigestI", m40), ("somepkI", m40), ("version", m0)] },
    observe sourceTheory m207,
    send sourceTheory m207,
    fresh sourceTheory 130,
    -- I_Finish_ProcessAndVerify
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
        fresh := [("initSessionId", 103), ("kuid", 130), ("ltkI", 89), ("oidI", 60), ("oidR", 34), ("privKey", 102), ("sid", 97), ("tid", 66)],
        messages := [("K1_Transcript_HMAC", m203), ("VCATranscript", m59), ("bindSid", m181), ("certI", m212), ("digest", m72), ("handshake_secret", m168), ("in_finished_key", m170), ("init_finished_key", m184), ("messageTranscript", m213), ("resp_finished_key", m170), ("somepkR", m66), ("version", m0)] },
    fresh sourceTheory 133,
    -- I_KeyUpdateVerify_RequestAllKey
    GroundBindings.protocolStep sourceTheory 34 (by decide) {
        fresh := [("kuid", 130), ("newkuid", 133), ("oidI", 60), ("oidR", 34), ("sid", 97), ("tid", 66)],
        messages := [("bindSid", m181), ("dec_key", m224), ("enc_key", m227), ("own_master_secret", m226), ("partner_master_secret", m222), ("version", m0)] },
    observe sourceTheory m235,
    send sourceTheory m235,
    fresh sourceTheory 139,
    -- R_KeyUpdateVerify_ResponseAllKey
    GroundBindings.protocolStep sourceTheory 35 (by decide) {
        fresh := [("kuid", 124), ("newkuid", 139), ("oidI", 40), ("oidR", 34), ("sid", 56), ("tid", 46)],
        messages := [("bindSid", m181), ("dec_key", m227), ("enc_key", m224), ("own_master_secret", m222), ("partner_master_secret", m226), ("version", m0)] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_CurrentKey {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CurrentKey" xs q) :
    (q = 111 ∧ xs = [cls m236.term, cls m237.term, cls m238.term]) ∨
    (q = 115 ∧ xs = [cls m239.term, cls m240.term, cls m241.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(111, [m236.term, m237.term, m238.term]), (115, [m239.term, m240.term, m241.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_CurrentSesion {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CurrentSesion" xs q) :
    (q = 111 ∧ xs = [cls m236.term, cls m237.term]) ∨
    (q = 115 ∧ xs = [cls m239.term, cls m240.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(111, [m236.term, m237.term]), (115, [m239.term, m240.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_CurrentThreadI {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CurrentThreadI" xs q) :
    (q = 74 ∧ xs = [cls m236.term, cls m208.term, cls m67.term]) ∨
    (q = 75 ∧ xs = [cls m236.term, cls m208.term, cls m67.term]) ∨
    (q = 76 ∧ xs = [cls m236.term, cls m208.term, cls m67.term]) ∨
    (q = 77 ∧ xs = [cls m236.term, cls m208.term, cls m67.term]) ∨
    (q = 87 ∧ xs = [cls m236.term, cls m208.term, cls m67.term]) ∨
    (q = 91 ∧ xs = [cls m236.term, cls m208.term, cls m67.term]) ∨
    (q = 100 ∧ xs = [cls m236.term, cls m208.term, cls m67.term]) ∨
    (q = 101 ∧ xs = [cls m236.term, cls m208.term, cls m67.term]) ∨
    (q = 109 ∧ xs = [cls m236.term, cls m208.term, cls m67.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(74, [m236.term, m208.term, m67.term]), (75, [m236.term, m208.term, m67.term]), (76, [m236.term, m208.term, m67.term]), (77, [m236.term, m208.term, m67.term]), (87, [m236.term, m208.term, m67.term]), (91, [m236.term, m208.term, m67.term]), (100, [m236.term, m208.term, m67.term]), (101, [m236.term, m208.term, m67.term]), (109, [m236.term, m208.term, m67.term])] at hr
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
    (q = 65 ∧ xs = [cls m239.term, cls m242.term, cls m67.term]) ∨
    (q = 66 ∧ xs = [cls m239.term, cls m242.term, cls m67.term]) ∨
    (q = 67 ∧ xs = [cls m239.term, cls m242.term, cls m67.term]) ∨
    (q = 69 ∧ xs = [cls m239.term, cls m242.term, cls m67.term]) ∨
    (q = 97 ∧ xs = [cls m239.term, cls m242.term, cls m67.term]) ∨
    (q = 105 ∧ xs = [cls m239.term, cls m242.term, cls m67.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(65, [m239.term, m242.term, m67.term]), (66, [m239.term, m242.term, m67.term]), (67, [m239.term, m242.term, m67.term]), (69, [m239.term, m242.term, m67.term]), (97, [m239.term, m242.term, m67.term]), (105, [m239.term, m242.term, m67.term])] at hr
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
    (q = 87 ∧ xs = [cls m237.term, cls m236.term, cls m208.term, cls m67.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(87, [m237.term, m236.term, m208.term, m67.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_InitAllKeyUpdate {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "InitAllKeyUpdate" xs q) :
    (q = 111 ∧ xs = [cls m236.term, cls m237.term, cls m238.term, cls m233.term, cls m243.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(111, [m236.term, m237.term, m238.term, m233.term, m243.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_InitReachVCA {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "InitReachVCA" xs q) :
    (q = 77 ∧ xs = [cls m236.term, cls m208.term, cls m67.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(77, [m236.term, m208.term, m67.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_KeyUpdate {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "KeyUpdate" xs q) :
    (q = 105 ∧ xs = [cls m239.term, cls m240.term, cls m241.term]) ∨
    (q = 109 ∧ xs = [cls m236.term, cls m237.term, cls m238.term]) ∨
    (q = 111 ∧ xs = [cls m236.term, cls m237.term, cls m244.term]) ∨
    (q = 115 ∧ xs = [cls m239.term, cls m240.term, cls m245.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(105, [m239.term, m240.term, m241.term]), (109, [m236.term, m237.term, m238.term]), (111, [m236.term, m237.term, m244.term]), (115, [m239.term, m240.term, m245.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))

private theorem possibilities_OneCert {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OneCert" xs q) :
    (q = 81 ∧ xs = [cls m67.term]) ∨
    (q = 83 ∧ xs = [cls m208.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(81, [m67.term]), (83, [m208.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_OnlyOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyOnce" xs q) :
    (q = 111 ∧ xs = [cls m236.term, cls m237.term, cls m238.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(111, [m236.term, m237.term, m238.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RKEyUpdateVerif {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RKEyUpdateVerif" xs q) :
    (q = 115 ∧ xs = [cls m240.term, cls m239.term, cls m241.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(115, [m240.term, m239.term, m241.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RStartKEX {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RStartKEX" xs q) :
    (q = 69 ∧ xs = [cls m240.term, cls m239.term, cls m242.term, cls m67.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(69, [m240.term, m239.term, m242.term, m67.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ReceiveFinish {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ReceiveFinish" xs q) :
    (q = 109 ∧ xs = [cls m237.term, cls m236.term, cls m208.term, cls m67.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(109, [m237.term, m236.term, m208.term, m67.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ReceiveKeyExchange {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ReceiveKeyExchange" xs q) :
    (q = 100 ∧ xs = [cls m237.term, cls m236.term, cls m208.term, cls m67.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(100, [m237.term, m236.term, m208.term, m67.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RespAllKeyUpdate {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RespAllKeyUpdate" xs q) :
    (q = 115 ∧ xs = [cls m239.term, cls m240.term, cls m241.term, cls m243.term, cls m233.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(115, [m239.term, m240.term, m241.term, m243.term, m233.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RespReachVCA {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RespReachVCA" xs q) :
    (q = 67 ∧ xs = [cls m239.term, cls m242.term, cls m67.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(67, [m239.term, m242.term, m67.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RootOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RootOnce" xs q) :
    (q = 79 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(79, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_SendKEResponse {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "SendKEResponse" xs q) :
    (q = 97 ∧ xs = [cls m240.term, cls m239.term, cls m242.term, cls m67.term, cls m92.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(97, [m240.term, m239.term, m242.term, m67.term, m92.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_StartFinishKE {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "StartFinishKE" xs q) :
    (q = 101 ∧ xs = [cls m237.term, cls m236.term, cls m208.term, cls m67.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(101, [m237.term, m236.term, m208.term, m67.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_StartThreadI {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "StartThreadI" xs q) :
    (q = 74 ∧ xs = [cls m236.term, cls m208.term, cls m67.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(74, [m236.term, m208.term, m67.term])] at hr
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
  have apart0 : cls m208.term ≠ cls m67.term :=
    distinctFreeMessages m208.term m67.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
  have apart0 : cls m238.term ≠ cls m241.term :=
    distinctFreeMessages m238.term m241.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls m238.term ≠ cls m244.term :=
    distinctFreeMessages m238.term m244.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart2 : cls m238.term ≠ cls m245.term :=
    distinctFreeMessages m238.term m245.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart3 : cls m241.term ≠ cls m244.term :=
    distinctFreeMessages m241.term m244.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart4 : cls m241.term ≠ cls m245.term :=
    distinctFreeMessages m241.term m245.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart5 : cls m244.term ≠ cls m245.term :=
    distinctFreeMessages m244.term m245.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart6 : cls m237.term ≠ cls m240.term :=
    distinctFreeMessages m237.term m240.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart7 : cls m236.term ≠ cls m239.term :=
    distinctFreeMessages m236.term m239.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

theorem proof : spdm_kex.can_keyupdate_all := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m236.term, m236.built, m239.term, m239.built, m237.term, m237.built, m240.term, m240.built, m238.term, m238.built, m241.term, m241.built, m233.term, m233.built, m243.term, m243.built, 111, 115,
    ⟨⟨111, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩, ⟨⟨115, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩, ⟨(by decide : (111 : Rat) < 115), ⟨(by rintro ⟨_, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by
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
      change (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_kuid1 : Message), InDomain sourceTheory.sig .msg msg_kuid1 → (∀ (msg_kuid2 : Message), InDomain sourceTheory.sig .msg msg_kuid2 → (∀ (msg_k1 : Message), InDomain sourceTheory.sig .msg msg_k1 → (∀ (msg_k2 : Message), InDomain sourceTheory.sig .msg msg_k2 → (∀ (msg_k3 : Message), InDomain sourceTheory.sig .msg msg_k3 → (∀ (msg_k4 : Message), InDomain sourceTheory.sig .msg msg_k4 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "InitAllKeyUpdate" [cls msg_tid1, cls msg_sid1, cls msg_kuid1, cls msg_k1, cls msg_k3] time_x) ∧ (observed "InitAllKeyUpdate" [cls msg_tid2, cls msg_sid2, cls msg_kuid2, cls msg_k2, cls msg_k4] time_y)) → (time_x = time_y))))))))))))))
      intro msg_tid1 _ msg_tid2 _ msg_sid1 _ msg_sid2 _ msg_kuid1 _ msg_kuid2 _ msg_k1 _ msg_k2 _ msg_k3 _ msg_k4 _ time_x time_y
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_InitAllKeyUpdate h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_InitAllKeyUpdate h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), (by
      change (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_kuid1 : Message), InDomain sourceTheory.sig .msg msg_kuid1 → (∀ (msg_kuid2 : Message), InDomain sourceTheory.sig .msg msg_kuid2 → (∀ (msg_k1 : Message), InDomain sourceTheory.sig .msg msg_k1 → (∀ (msg_k2 : Message), InDomain sourceTheory.sig .msg msg_k2 → (∀ (msg_k3 : Message), InDomain sourceTheory.sig .msg msg_k3 → (∀ (msg_k4 : Message), InDomain sourceTheory.sig .msg msg_k4 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "RespAllKeyUpdate" [cls msg_tid1, cls msg_sid1, cls msg_kuid1, cls msg_k1, cls msg_k3] time_x) ∧ (observed "RespAllKeyUpdate" [cls msg_tid2, cls msg_sid2, cls msg_kuid2, cls msg_k2, cls msg_k4] time_y)) → (time_x = time_y))))))))))))))
      intro msg_tid1 _ msg_tid2 _ msg_sid1 _ msg_sid2 _ msg_kuid1 _ msg_kuid2 _ msg_k1 _ msg_k2 _ msg_k3 _ msg_k4 _ time_x time_y
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_RespAllKeyUpdate h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_RespAllKeyUpdate h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end spdm_kex.can_keyupdate_all
