import TamarinDyLean.ProtocolProofs.GroundSingle
import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.Trace
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace spdm_pk_auth.Exchange
open Tamarin.Semantics GroundExecution
open spdm_pk_auth

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

abbrev sourceTheory := spdm_pk_auth.deep

def m0 : Value sourceTheory.sig := .pub "?version"
def m1 : Value sourceTheory.sig := .pub "?ax"
def m2 : Value sourceTheory.sig := .pub "Algorithms"
def m3 : Value sourceTheory.sig := .app "pair" [m0, m1] (by decide)
def m4 : Value sourceTheory.sig := .app "pair" [m2, m3] (by decide)
def m7 : Value sourceTheory.sig := .pub "Encap_Ack"
def m8 : Value sourceTheory.sig := .app "pair" [m7, m0] (by decide)
def m9 : Value sourceTheory.sig := .pub "?CR"
def m10 : Value sourceTheory.sig := .pub "Capabilities"
def m11 : Value sourceTheory.sig := .app "pair" [m0, m9] (by decide)
def m12 : Value sourceTheory.sig := .app "pair" [m10, m11] (by decide)
def m13 : Value sourceTheory.sig := .pub "?C"
def m14 : Value sourceTheory.sig := .pub "?v1"
def m15 : Value sourceTheory.sig := .pub "?v2"
def m16 : Value sourceTheory.sig := .app "pair" [m14, m15] (by decide)
def m17 : Value sourceTheory.sig := .pub "?a1"
def m18 : Value sourceTheory.sig := .pub "?a2"
def m19 : Value sourceTheory.sig := .app "pair" [m17, m18] (by decide)
def m20 : Value sourceTheory.sig := .pub "?v1.1"
def m21 : Value sourceTheory.sig := .pub "?v2.1"
def m22 : Value sourceTheory.sig := .app "pair" [m20, m21] (by decide)
def m23 : Value sourceTheory.sig := .pub "Version"
def m24 : Value sourceTheory.sig := .app "pair" [m23, m22] (by decide)
def m25 : Value sourceTheory.sig := .pub "?a1.1"
def m26 : Value sourceTheory.sig := .pub "?a2.1"
def m27 : Value sourceTheory.sig := .app "pair" [m25, m26] (by decide)
def m28 : Value sourceTheory.sig := .pub "Negotiate_Algorithms"
def m29 : Value sourceTheory.sig := .app "pair" [m0, m19] (by decide)
def m30 : Value sourceTheory.sig := .app "pair" [m28, m29] (by decide)
def m31 : Value sourceTheory.sig := .pub "Get_Capabilities"
def m32 : Value sourceTheory.sig := .app "pair" [m0, m13] (by decide)
def m33 : Value sourceTheory.sig := .app "pair" [m31, m32] (by decide)
def m34 : Value sourceTheory.sig := .pub "Get_Version"
def m35 : Value sourceTheory.sig := .pub "1"
def m36 : Value sourceTheory.sig := .app "pair" [m34, m35] (by decide)
def m37 : Value sourceTheory.sig := .pub "NULL"
def m38 : Value sourceTheory.sig := .app "pair" [m2, m37] (by decide)
def m39 : Value sourceTheory.sig := .app "pair" [m10, m37] (by decide)
def m40 : Value sourceTheory.sig := .app "pair" [m34, m36] (by decide)
def m41 : Value sourceTheory.sig := .app "pair" [m28, m37] (by decide)
def m42 : Value sourceTheory.sig := .app "union" [m40, m41] (by decide)
def m43 : Value sourceTheory.sig := .app "union" [m39, m42] (by decide)
def m44 : Value sourceTheory.sig := .app "union" [m38, m43] (by decide)
def m45 : Value sourceTheory.sig := .app "pair" [m31, m33] (by decide)
def m46 : Value sourceTheory.sig := .app "pair" [m23, m24] (by decide)
def m47 : Value sourceTheory.sig := .app "union" [m40, m46] (by decide)
def m48 : Value sourceTheory.sig := .app "union" [m45, m47] (by decide)
def m49 : Value sourceTheory.sig := .app "union" [m38, m48] (by decide)
def m50 : Value sourceTheory.sig := .app "pair" [m10, m12] (by decide)
def m51 : Value sourceTheory.sig := .app "pair" [m28, m30] (by decide)
def m52 : Value sourceTheory.sig := .app "union" [m51, m46] (by decide)
def m53 : Value sourceTheory.sig := .app "union" [m40, m52] (by decide)
def m54 : Value sourceTheory.sig := .app "union" [m45, m53] (by decide)
def m55 : Value sourceTheory.sig := .app "union" [m50, m54] (by decide)
def m56 : Value sourceTheory.sig := .app "union" [m41, m46] (by decide)
def m57 : Value sourceTheory.sig := .app "union" [m40, m56] (by decide)
def m58 : Value sourceTheory.sig := .app "union" [m38, m57] (by decide)
def m59 : Value sourceTheory.sig := .app "union" [m50, m48] (by decide)
def m60 : Value sourceTheory.sig := .app "pair" [m2, m4] (by decide)
def m61 : Value sourceTheory.sig := .app "union" [m60, m55] (by decide)
def m62 : Value sourceTheory.sig := .fresh 75
def m63 : Value sourceTheory.sig := .app "pk" [m62] (by decide)
def m64 : Value sourceTheory.sig := .fresh 38
def m69 : Value sourceTheory.sig := .app "h" [m63] (by decide)
def m70 : Value sourceTheory.sig := .pub "Finish"
def m71 : Value sourceTheory.sig := .app "pair" [m70, m37] (by decide)
def m72 : Value sourceTheory.sig := .pub "Finish_Rsp"
def m73 : Value sourceTheory.sig := .app "pair" [m72, m37] (by decide)
def m74 : Value sourceTheory.sig := .pub "Key_Exchange_Resp"
def m75 : Value sourceTheory.sig := .app "pair" [m74, m37] (by decide)
def m76 : Value sourceTheory.sig := .app "union" [m73, m75] (by decide)
def m77 : Value sourceTheory.sig := .app "union" [m71, m76] (by decide)
def m78 : Value sourceTheory.sig := .pub "Get_Key_Exchange"
def m79 : Value sourceTheory.sig := .fresh 89
def m80 : Value sourceTheory.sig := .fresh 87
def m81 : Value sourceTheory.sig := .pub "g"
def m82 : Value sourceTheory.sig := .fresh 88
def m83 : Value sourceTheory.sig := .app "exp" [m81, m82] (by decide)
def m84 : Value sourceTheory.sig := .app "pair" [m80, m83] (by decide)
def m85 : Value sourceTheory.sig := .app "pair" [m79, m84] (by decide)
def m86 : Value sourceTheory.sig := .app "pair" [m0, m85] (by decide)
def m87 : Value sourceTheory.sig := .app "pair" [m78, m86] (by decide)
def m88 : Value sourceTheory.sig := .fresh 95
def m89 : Value sourceTheory.sig := .app "pk" [m88] (by decide)
def m90 : Value sourceTheory.sig := .fresh 32
def m97 : Value sourceTheory.sig := .app "union" [m71, m73] (by decide)
def m98 : Value sourceTheory.sig := .fresh 104
def m99 : Value sourceTheory.sig := .pub "No_Mutual_auth"
def m100 : Value sourceTheory.sig := .fresh 103
def m101 : Value sourceTheory.sig := .fresh 105
def m102 : Value sourceTheory.sig := .app "exp" [m81, m101] (by decide)
def m103 : Value sourceTheory.sig := .pub "Key_Exchange_Resp_Signing"
def m104 : Value sourceTheory.sig := .app "pair" [m78, m87] (by decide)
def m105 : Value sourceTheory.sig := .app "pair" [m37, m37] (by decide)
def m106 : Value sourceTheory.sig := .app "pair" [m102, m105] (by decide)
def m107 : Value sourceTheory.sig := .app "pair" [m100, m106] (by decide)
def m108 : Value sourceTheory.sig := .app "pair" [m99, m107] (by decide)
def m109 : Value sourceTheory.sig := .app "pair" [m98, m108] (by decide)
def m110 : Value sourceTheory.sig := .app "pair" [m0, m109] (by decide)
def m111 : Value sourceTheory.sig := .app "pair" [m74, m110] (by decide)
def m112 : Value sourceTheory.sig := .app "pair" [m74, m111] (by decide)
def m113 : Value sourceTheory.sig := .app "union" [m112, m97] (by decide)
def m114 : Value sourceTheory.sig := .app "union" [m104, m113] (by decide)
def m115 : Value sourceTheory.sig := .app "pair" [m69, m114] (by decide)
def m116 : Value sourceTheory.sig := .app "pair" [m61, m115] (by decide)
def m117 : Value sourceTheory.sig := .app "pair" [m103, m116] (by decide)
def m118 : Value sourceTheory.sig := .app "pair" [m0, m117] (by decide)
def m119 : Value sourceTheory.sig := .app "h" [m118] (by decide)
def m120 : Value sourceTheory.sig := .app "sign" [m119, m62] (by decide)
def m121 : Value sourceTheory.sig := .app "pair" [m120, m37] (by decide)
def m122 : Value sourceTheory.sig := .app "pair" [m102, m121] (by decide)
def m123 : Value sourceTheory.sig := .app "pair" [m100, m122] (by decide)
def m124 : Value sourceTheory.sig := .app "pair" [m99, m123] (by decide)
def m125 : Value sourceTheory.sig := .app "pair" [m98, m124] (by decide)
def m126 : Value sourceTheory.sig := .app "pair" [m0, m125] (by decide)
def m127 : Value sourceTheory.sig := .app "pair" [m74, m126] (by decide)
def m128 : Value sourceTheory.sig := .app "pair" [m74, m127] (by decide)
def m129 : Value sourceTheory.sig := .app "union" [m128, m97] (by decide)
def m130 : Value sourceTheory.sig := .app "union" [m104, m129] (by decide)
def m131 : Value sourceTheory.sig := .app "pair" [m69, m130] (by decide)
def m132 : Value sourceTheory.sig := .app "pair" [m61, m131] (by decide)
def m133 : Value sourceTheory.sig := .app "h" [m132] (by decide)
def m134 : Value sourceTheory.sig := .app "exp" [m83, m101] (by decide)
def m135 : Value sourceTheory.sig := .pub "salt_o"
def m136 : Value sourceTheory.sig := .app "hmac" [m134, m135] (by decide)
def m137 : Value sourceTheory.sig := .pub "resp_hs_data"
def m138 : Value sourceTheory.sig := .app "hkdf" [m136, m133, m137] (by decide)
def m139 : Value sourceTheory.sig := .pub "finished"
def m140 : Value sourceTheory.sig := .app "hkdf" [m138, m0, m139] (by decide)
def m141 : Value sourceTheory.sig := .app "hmac" [m133, m140] (by decide)
def m142 : Value sourceTheory.sig := .app "pair" [m120, m141] (by decide)
def m143 : Value sourceTheory.sig := .app "pair" [m102, m142] (by decide)
def m144 : Value sourceTheory.sig := .app "pair" [m100, m143] (by decide)
def m145 : Value sourceTheory.sig := .app "pair" [m99, m144] (by decide)
def m146 : Value sourceTheory.sig := .app "pair" [m98, m145] (by decide)
def m147 : Value sourceTheory.sig := .app "pair" [m0, m146] (by decide)
def m148 : Value sourceTheory.sig := .app "pair" [m74, m147] (by decide)
def m149 : Value sourceTheory.sig := .app "union" [m104, m112] (by decide)
def m150 : Value sourceTheory.sig := .app "union" [m73, m149] (by decide)
def m151 : Value sourceTheory.sig := .app "union" [m71, m150] (by decide)
def m152 : Value sourceTheory.sig := .app "pair" [m69, m151] (by decide)
def m153 : Value sourceTheory.sig := .app "pair" [m61, m152] (by decide)
def m154 : Value sourceTheory.sig := .app "pair" [m103, m153] (by decide)
def m155 : Value sourceTheory.sig := .app "pair" [m0, m154] (by decide)
def m156 : Value sourceTheory.sig := .app "h" [m155] (by decide)
def m157 : Value sourceTheory.sig := .app "sign" [m156, m62] (by decide)
def m158 : Value sourceTheory.sig := .app "pair" [m157, m37] (by decide)
def m159 : Value sourceTheory.sig := .app "pair" [m102, m158] (by decide)
def m160 : Value sourceTheory.sig := .app "pair" [m100, m159] (by decide)
def m161 : Value sourceTheory.sig := .app "pair" [m99, m160] (by decide)
def m162 : Value sourceTheory.sig := .app "pair" [m98, m161] (by decide)
def m163 : Value sourceTheory.sig := .app "pair" [m0, m162] (by decide)
def m164 : Value sourceTheory.sig := .app "pair" [m74, m163] (by decide)
def m165 : Value sourceTheory.sig := .app "pair" [m74, m164] (by decide)
def m166 : Value sourceTheory.sig := .app "union" [m104, m165] (by decide)
def m167 : Value sourceTheory.sig := .app "union" [m73, m166] (by decide)
def m168 : Value sourceTheory.sig := .app "union" [m71, m167] (by decide)
def m169 : Value sourceTheory.sig := .app "pair" [m69, m168] (by decide)
def m170 : Value sourceTheory.sig := .app "pair" [m61, m169] (by decide)
def m171 : Value sourceTheory.sig := .app "h" [m170] (by decide)
def m172 : Value sourceTheory.sig := .app "mult" [m82, m101] (by decide)
def m173 : Value sourceTheory.sig := .app "exp" [m81, m172] (by decide)
def m174 : Value sourceTheory.sig := .app "hmac" [m173, m135] (by decide)
def m175 : Value sourceTheory.sig := .app "hkdf" [m174, m171, m137] (by decide)
def m176 : Value sourceTheory.sig := .app "hkdf" [m175, m0, m139] (by decide)
def m177 : Value sourceTheory.sig := .app "hmac" [m171, m176] (by decide)
def m178 : Value sourceTheory.sig := .app "pair" [m157, m177] (by decide)
def m179 : Value sourceTheory.sig := .app "pair" [m102, m178] (by decide)
def m180 : Value sourceTheory.sig := .app "pair" [m100, m179] (by decide)
def m181 : Value sourceTheory.sig := .app "pair" [m99, m180] (by decide)
def m182 : Value sourceTheory.sig := .app "pair" [m98, m181] (by decide)
def m183 : Value sourceTheory.sig := .app "pair" [m0, m182] (by decide)
def m184 : Value sourceTheory.sig := .app "pair" [m74, m183] (by decide)
def m185 : Value sourceTheory.sig := .app "union" [m73, m104] (by decide)
def m186 : Value sourceTheory.sig := .app "union" [m71, m185] (by decide)
def m187 : Value sourceTheory.sig := .app "sid" [m79, m98] (by decide)
def m188 : Value sourceTheory.sig := .pub "init_hs_data"
def m189 : Value sourceTheory.sig := .app "hkdf" [m174, m171, m188] (by decide)
def m190 : Value sourceTheory.sig := .app "hkdf" [m189, m0, m139] (by decide)
def m191 : Value sourceTheory.sig := .app "pair" [m74, m184] (by decide)
def m192 : Value sourceTheory.sig := .app "union" [m104, m191] (by decide)
def m193 : Value sourceTheory.sig := .app "union" [m73, m192] (by decide)
def m195 : Value sourceTheory.sig := .app "pair" [m0, m37] (by decide)
def m196 : Value sourceTheory.sig := .app "pair" [m70, m195] (by decide)
def m197 : Value sourceTheory.sig := .app "pair" [m70, m196] (by decide)
def m198 : Value sourceTheory.sig := .app "union" [m197, m193] (by decide)
def m199 : Value sourceTheory.sig := .app "h" [m89] (by decide)
def m200 : Value sourceTheory.sig := .app "pair" [m198, m199] (by decide)
def m201 : Value sourceTheory.sig := .app "pair" [m69, m200] (by decide)
def m202 : Value sourceTheory.sig := .app "pair" [m61, m201] (by decide)
def m203 : Value sourceTheory.sig := .app "h" [m202] (by decide)
def m204 : Value sourceTheory.sig := .app "sign" [m203, m88] (by decide)
def m205 : Value sourceTheory.sig := .app "pair" [m199, m204] (by decide)
def m206 : Value sourceTheory.sig := .app "pair" [m198, m205] (by decide)
def m207 : Value sourceTheory.sig := .app "pair" [m69, m206] (by decide)
def m208 : Value sourceTheory.sig := .app "pair" [m61, m207] (by decide)
def m209 : Value sourceTheory.sig := .app "h" [m208] (by decide)
def m210 : Value sourceTheory.sig := .app "hmac" [m209, m190] (by decide)
def m211 : Value sourceTheory.sig := .app "pair" [m204, m210] (by decide)
def m212 : Value sourceTheory.sig := .app "pair" [m0, m211] (by decide)
def m213 : Value sourceTheory.sig := .app "pair" [m70, m212] (by decide)
def m216 : Value sourceTheory.sig := .app "pair" [m70, m213] (by decide)
def m217 : Value sourceTheory.sig := .app "pair" [m72, m195] (by decide)
def m218 : Value sourceTheory.sig := .app "pair" [m72, m217] (by decide)
def m219 : Value sourceTheory.sig := .app "union" [m218, m192] (by decide)
def m220 : Value sourceTheory.sig := .app "union" [m216, m219] (by decide)
def m221 : Value sourceTheory.sig := .app "pair" [m220, m199] (by decide)
def m222 : Value sourceTheory.sig := .app "pair" [m69, m221] (by decide)
def m223 : Value sourceTheory.sig := .app "pair" [m61, m222] (by decide)
def m224 : Value sourceTheory.sig := .app "h" [m223] (by decide)
def m225 : Value sourceTheory.sig := .app "hmac" [m224, m176] (by decide)
def m226 : Value sourceTheory.sig := .app "pair" [m0, m225] (by decide)
def m227 : Value sourceTheory.sig := .app "pair" [m72, m226] (by decide)
def m228 : Value sourceTheory.sig := .app "union" [m216, m192] (by decide)
def m229 : Value sourceTheory.sig := .fresh 44
def m230 : Value sourceTheory.sig := .fresh 56
def m231 : Value sourceTheory.sig := .fresh 83
def m232 : Value sourceTheory.sig := .fresh 66
def m233 : Value sourceTheory.sig := .fresh 133
def m234 : Value sourceTheory.sig := .fresh 139

def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.signatures (RootReducer.powers
    (GroundAC.extend (GroundAC.extend (RootReducer.pairing (by decide +kernel) (by decide +kernel))
      "union" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered)
      "mult" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered)
    (by decide +kernel)) (by decide +kernel)).representatives

/-- Two devices negotiate the same version and algorithms, share their public keys,
then run both sides of the authenticated exchange over the public network. -/
def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "?version",
    send sourceTheory m0,
    publicName sourceTheory "?ax",
    send sourceTheory m1,
    publicName sourceTheory "Algorithms",
    construct sourceTheory "pair" [m0, m1] (by decide +kernel),
    construct sourceTheory "pair" [m2, m3] (by decide +kernel),
    send sourceTheory m4,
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
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("oid", 32), ("oidR", 38), ("tid", 44)],
        messages := [("A", m19), ("AR", m27), ("C", m13), ("CR", m9), ("V", m16), ("VR", m22)] },
    -- I_Capabilities_Request
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("oid", 32), ("oidR", 38), ("tid", 44)],
        messages := [("A", m19), ("C", m13), ("V", m16), ("VCATranscript", m44), ("VR", m22), ("optionsTranscript", m37), ("trash1", m37), ("trash2", m37), ("vx", m0)] },
    -- I_Algorithms_Request
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("oid", 32), ("oidR", 38), ("tid", 44)],
        messages := [("A", m19), ("C", m13), ("CR", m9), ("V", m16), ("VCATranscript", m49), ("optionsTranscript", m37), ("vx", m0)] },
    -- I_Algorithms_ProcessResponse
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("oid", 32), ("oidR", 38), ("tid", 44)],
        messages := [("A", m19), ("C", m13), ("V", m16), ("VCATranscript", m55), ("ax", m1), ("optionsTranscript", m37), ("vx", m0)] },
    fresh sourceTheory 56,
    -- R_Version_FirstResponse
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("oid", 38), ("oidI", 32), ("tid", 56)],
        messages := [("A", m27), ("AI", m19), ("C", m9), ("CI", m13), ("V", m22), ("VI", m16)] },
    -- R_Capabilities_Response
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("oid", 38), ("oidI", 32), ("tid", 56)],
        messages := [("A", m27), ("C", m9), ("CI", m13), ("V", m22), ("VCATranscript", m58), ("optionsTranscript", m37), ("vx", m0)] },
    -- R_Algorithms_Response
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("oid", 38), ("oidI", 32), ("tid", 56)],
        messages := [("A", m27), ("AI", m19), ("C", m9), ("V", m22), ("VCATranscript", m59), ("ax", m1), ("optionsTranscript", m37), ("vx", m0)] },
    fresh sourceTheory 75,
    fresh sourceTheory 95,
    -- sharePK
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
        fresh := [("ltk1", 95), ("ltk2", 75), ("oid1", 32), ("oid2", 38)],
        messages := [("A1", m19), ("A2", m27), ("C1", m13), ("C2", m9), ("V1", m16), ("V2", m22)] },
    fresh sourceTheory 66,
    -- R_Spawn_new_PK_Session
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("ltkI", 95), ("ltkR", 75), ("oidI", 32), ("oidR", 38), ("sid", 66), ("tidR", 56)],
        messages := [("AR", m27), ("CR", m9), ("VCATranscriptR", m61), ("VR", m22), ("axR", m1), ("digestI", m37), ("optionsTranscriptR", m37), ("pubKI", m37), ("version", m0)] },
    fresh sourceTheory 83,
    -- I_Spawn_new_PK_Session
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("ltkI", 95), ("ltkR", 75), ("oidI", 32), ("oidR", 38), ("sid", 83), ("tidI", 44)],
        messages := [("AI", m19), ("CI", m13), ("VCATranscriptI", m61), ("VI", m16), ("axI", m1), ("digestR", m37), ("optionsTranscriptI", m37), ("somePKR", m37), ("version", m0)] },
    fresh sourceTheory 87,
    fresh sourceTheory 88,
    fresh sourceTheory 89,
    -- I_KE_Request
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("initSessionId", 89), ("newPrivKey", 88), ("nonce", 87), ("oidI", 32), ("oidR", 38), ("sid", 83), ("tid", 44)],
        messages := [("VCATrancriptI", m61), ("digestR", m37), ("gke", m37), ("messageTranscript", m77), ("pkR", m63), ("version", m0)] },
    observe sourceTheory m87,
    send sourceTheory m87,
    fresh sourceTheory 103,
    fresh sourceTheory 104,
    fresh sourceTheory 105,
    -- R_KE_Response
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
        fresh := [("ltkI", 95), ("ltkR", 75), ("oidI", 32), ("oidR", 38), ("respNonce", 103), ("respPrivKey", 105), ("respSessionId", 104), ("sid", 66), ("tidR", 56)],
        messages := [("VCATrancript", m61), ("gke", m37), ("initSessionId", m79), ("ker", m37), ("messageTranscript", m97), ("nonce", m80), ("publicKey", m83), ("somedigestI", m37), ("somepkI", m89), ("version", m0)] },
    observe sourceTheory m148,
    send sourceTheory m184,
    -- I_KE_ProcessAndVerify
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("initSessionId", 89), ("ltkR", 75), ("oidI", 32), ("oidR", 38), ("privKey", 88), ("sid", 83), ("tid", 44)],
        messages := [("K1_Transcript_HMAC", m170), ("K1_Transcript_Sign", m155), ("VCATrancriptI", m61), ("digest", m37), ("in_finished_key", m176), ("messageTranscript", m186), ("respNonce", m100), ("respPublicKey", m102), ("respSessionId", m98), ("rsp", m37), ("somepkR", m63), ("version", m0)] },
    -- I_FinishMutualAuth_Request
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("ltkI", 95), ("ltkR", 75), ("initSessionId", 89), ("oidI", 32), ("oidR", 38), ("privKey", 88), ("sid", 83), ("tid", 44)],
        messages := [("VCATranscript", m61), ("bindSid", m187), ("digest", m37), ("handshake_secret", m174), ("init_finished_key", m190), ("messageTranscript", m192), ("resp_finished_key", m176), ("version", m0)] },
    observe sourceTheory m213,
    send sourceTheory m213,
    fresh sourceTheory 133,
    -- R_FinishMutualAuth_Response
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("someltkI", 95), ("ltkI", 95), ("ltkR", 75), ("kuid", 133), ("oidI", 32), ("oidR", 38), ("sid", 66), ("tidR", 56)],
        messages := [("K2_Transcript_HMAC", m208), ("K2_Transcript_sign", m202), ("VCATrancript", m61), ("bindSid", m187), ("digest_init", m37), ("handshake_secret", m174), ("in_finished_key", m190), ("init_finished_key", m190), ("messageTranscript", m192), ("resp_finished_key", m176), ("version", m0)] },
    observe sourceTheory m227,
    send sourceTheory m227,
    fresh sourceTheory 139,
    -- I_FinishMutualAuth_ProcessAndVerify
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
        fresh := [("ltkI", 95), ("ltkR", 75), ("initSessionId", 89), ("kuid", 139), ("oidI", 32), ("oidR", 38), ("privKey", 88), ("sid", 83), ("tid", 44)],
        messages := [("K1_Transcript_HMAC", m223), ("VCATranscript", m61), ("bindSid", m187), ("digestR", m37), ("handshake_secret", m174), ("in_finished_key", m176), ("init_finished_key", m190), ("messageTranscript", m228), ("resp_finished_key", m176), ("version", m0)] } ]


theorem valid : IsTrace sourceTheory.sig sourceTheory.protocolAndDeductionRules (actionsTrace witness) :=
  scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel)

theorem eqLaw : Models sourceTheory.sig (actionsTrace witness) spdm_pk_auth.equality.deep := by
  intro θ _ x _ y _ t seen
  exact equality_of_rows rep witness "Eq" (by decide +kernel) x y t seen

end spdm_pk_auth.Exchange
