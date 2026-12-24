import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.Trace
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality

namespace spdm_kex.can_reach_encap_ack_init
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
private def m37 : Value sourceTheory.sig := .pub "?CI"
private def m38 : Value sourceTheory.sig := .pub "?v1.2"
private def m39 : Value sourceTheory.sig := .pub "?v2.2"
private def m40 : Value sourceTheory.sig := .app "pair" [m38, m39] (by decide)
private def m41 : Value sourceTheory.sig := .pub "?a1.2"
private def m42 : Value sourceTheory.sig := .pub "?a2.2"
private def m43 : Value sourceTheory.sig := .app "pair" [m41, m42] (by decide)
private def m44 : Value sourceTheory.sig := .pub "NULL"
private def m45 : Value sourceTheory.sig := .app "pair" [m2, m44] (by decide)
private def m46 : Value sourceTheory.sig := .app "pair" [m10, m44] (by decide)
private def m47 : Value sourceTheory.sig := .app "pair" [m34, m36] (by decide)
private def m48 : Value sourceTheory.sig := .app "pair" [m28, m44] (by decide)
private def m49 : Value sourceTheory.sig := .app "union" [m47, m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "union" [m46, m49] (by decide)
private def m51 : Value sourceTheory.sig := .app "union" [m45, m50] (by decide)
private def m52 : Value sourceTheory.sig := .app "pair" [m31, m33] (by decide)
private def m53 : Value sourceTheory.sig := .app "pair" [m23, m24] (by decide)
private def m54 : Value sourceTheory.sig := .app "union" [m47, m53] (by decide)
private def m55 : Value sourceTheory.sig := .app "union" [m52, m54] (by decide)
private def m56 : Value sourceTheory.sig := .app "union" [m45, m55] (by decide)
private def m57 : Value sourceTheory.sig := .app "pair" [m10, m12] (by decide)
private def m58 : Value sourceTheory.sig := .app "pair" [m28, m30] (by decide)
private def m59 : Value sourceTheory.sig := .app "union" [m58, m53] (by decide)
private def m60 : Value sourceTheory.sig := .app "union" [m47, m59] (by decide)
private def m61 : Value sourceTheory.sig := .app "union" [m52, m60] (by decide)
private def m62 : Value sourceTheory.sig := .app "union" [m57, m61] (by decide)
private def m63 : Value sourceTheory.sig := .app "union" [m48, m53] (by decide)
private def m64 : Value sourceTheory.sig := .app "union" [m47, m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "union" [m45, m64] (by decide)
private def m66 : Value sourceTheory.sig := .app "union" [m57, m55] (by decide)
private def m67 : Value sourceTheory.sig := .app "pair" [m2, m4] (by decide)
private def m68 : Value sourceTheory.sig := .app "union" [m67, m62] (by decide)
private def m69 : Value sourceTheory.sig := .fresh 87
private def m70 : Value sourceTheory.sig := .app "pk" [m69] (by decide)
private def m71 : Value sourceTheory.sig := .fresh 50
private def m72 : Value sourceTheory.sig := .app "pair" [m71, m70] (by decide)
private def m73 : Value sourceTheory.sig := .fresh 82
private def m74 : Value sourceTheory.sig := .app "sign" [m72, m73] (by decide)
private def m75 : Value sourceTheory.sig := .app "pair" [m70, m74] (by decide)
private def m76 : Value sourceTheory.sig := .app "h" [m74] (by decide)
private def m77 : Value sourceTheory.sig := .pub "Finish"
private def m78 : Value sourceTheory.sig := .app "pair" [m77, m44] (by decide)
private def m79 : Value sourceTheory.sig := .pub "Finish_Rsp"
private def m80 : Value sourceTheory.sig := .app "pair" [m79, m44] (by decide)
private def m81 : Value sourceTheory.sig := .pub "Key_Exchange_Resp"
private def m82 : Value sourceTheory.sig := .app "pair" [m81, m44] (by decide)
private def m83 : Value sourceTheory.sig := .app "union" [m80, m82] (by decide)
private def m84 : Value sourceTheory.sig := .app "union" [m78, m83] (by decide)
private def m85 : Value sourceTheory.sig := .pub "Get_Key_Exchange"
private def m86 : Value sourceTheory.sig := .fresh 107
private def m87 : Value sourceTheory.sig := .fresh 105
private def m88 : Value sourceTheory.sig := .pub "g"
private def m89 : Value sourceTheory.sig := .fresh 106
private def m90 : Value sourceTheory.sig := .app "exp" [m88, m89] (by decide)
private def m91 : Value sourceTheory.sig := .app "pair" [m87, m90] (by decide)
private def m92 : Value sourceTheory.sig := .app "pair" [m86, m91] (by decide)
private def m93 : Value sourceTheory.sig := .app "pair" [m0, m92] (by decide)
private def m94 : Value sourceTheory.sig := .app "pair" [m85, m93] (by decide)
private def m95 : Value sourceTheory.sig := .app "union" [m78, m80] (by decide)
private def m96 : Value sourceTheory.sig := .fresh 114
private def m97 : Value sourceTheory.sig := .pub "No_Mutual_auth"
private def m98 : Value sourceTheory.sig := .fresh 113
private def m99 : Value sourceTheory.sig := .fresh 115
private def m100 : Value sourceTheory.sig := .app "exp" [m88, m99] (by decide)
private def m101 : Value sourceTheory.sig := .pub "Key_Exchange_Resp_Signing"
private def m102 : Value sourceTheory.sig := .app "pair" [m85, m94] (by decide)
private def m103 : Value sourceTheory.sig := .app "pair" [m44, m44] (by decide)
private def m104 : Value sourceTheory.sig := .app "pair" [m100, m103] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m98, m104] (by decide)
private def m106 : Value sourceTheory.sig := .app "pair" [m97, m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "pair" [m96, m106] (by decide)
private def m108 : Value sourceTheory.sig := .app "pair" [m0, m107] (by decide)
private def m109 : Value sourceTheory.sig := .app "pair" [m81, m108] (by decide)
private def m110 : Value sourceTheory.sig := .app "pair" [m81, m109] (by decide)
private def m111 : Value sourceTheory.sig := .app "union" [m110, m95] (by decide)
private def m112 : Value sourceTheory.sig := .app "union" [m102, m111] (by decide)
private def m113 : Value sourceTheory.sig := .app "pair" [m76, m112] (by decide)
private def m114 : Value sourceTheory.sig := .app "pair" [m68, m113] (by decide)
private def m115 : Value sourceTheory.sig := .app "pair" [m101, m114] (by decide)
private def m116 : Value sourceTheory.sig := .app "pair" [m0, m115] (by decide)
private def m117 : Value sourceTheory.sig := .app "h" [m116] (by decide)
private def m118 : Value sourceTheory.sig := .app "sign" [m117, m69] (by decide)
private def m119 : Value sourceTheory.sig := .app "pair" [m118, m44] (by decide)
private def m120 : Value sourceTheory.sig := .app "pair" [m100, m119] (by decide)
private def m121 : Value sourceTheory.sig := .app "pair" [m98, m120] (by decide)
private def m122 : Value sourceTheory.sig := .app "pair" [m97, m121] (by decide)
private def m123 : Value sourceTheory.sig := .app "pair" [m96, m122] (by decide)
private def m124 : Value sourceTheory.sig := .app "pair" [m0, m123] (by decide)
private def m125 : Value sourceTheory.sig := .app "pair" [m81, m124] (by decide)
private def m126 : Value sourceTheory.sig := .app "pair" [m81, m125] (by decide)
private def m127 : Value sourceTheory.sig := .app "union" [m126, m95] (by decide)
private def m128 : Value sourceTheory.sig := .app "union" [m102, m127] (by decide)
private def m129 : Value sourceTheory.sig := .app "pair" [m76, m128] (by decide)
private def m130 : Value sourceTheory.sig := .app "pair" [m68, m129] (by decide)
private def m131 : Value sourceTheory.sig := .app "h" [m130] (by decide)
private def m132 : Value sourceTheory.sig := .app "exp" [m90, m99] (by decide)
private def m133 : Value sourceTheory.sig := .pub "salt_o"
private def m134 : Value sourceTheory.sig := .app "hmac" [m132, m133] (by decide)
private def m135 : Value sourceTheory.sig := .pub "resp_hs_data"
private def m136 : Value sourceTheory.sig := .app "hkdf" [m134, m131, m135] (by decide)
private def m137 : Value sourceTheory.sig := .pub "finished"
private def m138 : Value sourceTheory.sig := .app "hkdf" [m136, m0, m137] (by decide)
private def m139 : Value sourceTheory.sig := .app "hmac" [m131, m138] (by decide)
private def m140 : Value sourceTheory.sig := .app "pair" [m118, m139] (by decide)
private def m141 : Value sourceTheory.sig := .app "pair" [m100, m140] (by decide)
private def m142 : Value sourceTheory.sig := .app "pair" [m98, m141] (by decide)
private def m143 : Value sourceTheory.sig := .app "pair" [m97, m142] (by decide)
private def m144 : Value sourceTheory.sig := .app "pair" [m96, m143] (by decide)
private def m145 : Value sourceTheory.sig := .app "pair" [m0, m144] (by decide)
private def m146 : Value sourceTheory.sig := .app "pair" [m81, m145] (by decide)
private def m147 : Value sourceTheory.sig := .app "union" [m102, m110] (by decide)
private def m148 : Value sourceTheory.sig := .app "union" [m80, m147] (by decide)
private def m149 : Value sourceTheory.sig := .app "union" [m78, m148] (by decide)
private def m150 : Value sourceTheory.sig := .app "pair" [m76, m149] (by decide)
private def m151 : Value sourceTheory.sig := .app "pair" [m68, m150] (by decide)
private def m152 : Value sourceTheory.sig := .app "pair" [m101, m151] (by decide)
private def m153 : Value sourceTheory.sig := .app "pair" [m0, m152] (by decide)
private def m154 : Value sourceTheory.sig := .app "h" [m153] (by decide)
private def m155 : Value sourceTheory.sig := .app "sign" [m154, m69] (by decide)
private def m156 : Value sourceTheory.sig := .app "pair" [m155, m44] (by decide)
private def m157 : Value sourceTheory.sig := .app "pair" [m100, m156] (by decide)
private def m158 : Value sourceTheory.sig := .app "pair" [m98, m157] (by decide)
private def m159 : Value sourceTheory.sig := .app "pair" [m97, m158] (by decide)
private def m160 : Value sourceTheory.sig := .app "pair" [m96, m159] (by decide)
private def m161 : Value sourceTheory.sig := .app "pair" [m0, m160] (by decide)
private def m162 : Value sourceTheory.sig := .app "pair" [m81, m161] (by decide)
private def m163 : Value sourceTheory.sig := .app "pair" [m81, m162] (by decide)
private def m164 : Value sourceTheory.sig := .app "union" [m102, m163] (by decide)
private def m165 : Value sourceTheory.sig := .app "union" [m80, m164] (by decide)
private def m166 : Value sourceTheory.sig := .app "union" [m78, m165] (by decide)
private def m167 : Value sourceTheory.sig := .app "pair" [m76, m166] (by decide)
private def m168 : Value sourceTheory.sig := .app "pair" [m68, m167] (by decide)
private def m169 : Value sourceTheory.sig := .app "h" [m168] (by decide)
private def m170 : Value sourceTheory.sig := .app "mult" [m89, m99] (by decide)
private def m171 : Value sourceTheory.sig := .app "exp" [m88, m170] (by decide)
private def m172 : Value sourceTheory.sig := .app "hmac" [m171, m133] (by decide)
private def m173 : Value sourceTheory.sig := .app "hkdf" [m172, m169, m135] (by decide)
private def m174 : Value sourceTheory.sig := .app "hkdf" [m173, m0, m137] (by decide)
private def m175 : Value sourceTheory.sig := .app "hmac" [m169, m174] (by decide)
private def m176 : Value sourceTheory.sig := .app "pair" [m155, m175] (by decide)
private def m177 : Value sourceTheory.sig := .app "pair" [m100, m176] (by decide)
private def m178 : Value sourceTheory.sig := .app "pair" [m98, m177] (by decide)
private def m179 : Value sourceTheory.sig := .app "pair" [m97, m178] (by decide)
private def m180 : Value sourceTheory.sig := .app "pair" [m96, m179] (by decide)
private def m181 : Value sourceTheory.sig := .app "pair" [m0, m180] (by decide)
private def m182 : Value sourceTheory.sig := .app "pair" [m81, m181] (by decide)
private def m183 : Value sourceTheory.sig := .app "union" [m80, m102] (by decide)
private def m184 : Value sourceTheory.sig := .app "union" [m78, m183] (by decide)
private def m185 : Value sourceTheory.sig := .app "sid" [m86, m96] (by decide)
private def m186 : Value sourceTheory.sig := .fresh 38
private def m187 : Value sourceTheory.sig := .fresh 93
private def m188 : Value sourceTheory.sig := .app "pk" [m187] (by decide)
private def m189 : Value sourceTheory.sig := .app "pair" [m186, m188] (by decide)
private def m190 : Value sourceTheory.sig := .app "sign" [m189, m73] (by decide)
private def m191 : Value sourceTheory.sig := .pub "init_hs_data"
private def m192 : Value sourceTheory.sig := .app "hkdf" [m172, m169, m191] (by decide)
private def m193 : Value sourceTheory.sig := .app "hkdf" [m192, m0, m137] (by decide)
private def m194 : Value sourceTheory.sig := .app "pair" [m81, m182] (by decide)
private def m195 : Value sourceTheory.sig := .app "union" [m102, m194] (by decide)
private def m196 : Value sourceTheory.sig := .app "union" [m80, m195] (by decide)
private def m197 : Value sourceTheory.sig := .app "union" [m78, m196] (by decide)
private def m198 : Value sourceTheory.sig := .fresh 56
private def m199 : Value sourceTheory.sig := .fresh 68
private def m200 : Value sourceTheory.sig := .fresh 44
private def m201 : Value sourceTheory.sig := .fresh 101
private def m202 : Value sourceTheory.sig := .fresh 78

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
    publicName sourceTheory "?CI",
    send sourceTheory m37,
    publicName sourceTheory "?v1.2",
    publicName sourceTheory "?v2.2",
    construct sourceTheory "pair" [m38, m39] (by decide +kernel),
    send sourceTheory m40,
    publicName sourceTheory "?a1.2",
    publicName sourceTheory "?a2.2",
    construct sourceTheory "pair" [m41, m42] (by decide +kernel),
    send sourceTheory m43,
    fresh sourceTheory 38,
    fresh sourceTheory 39,
    -- createDevice
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("measure", 39), ("oid", 38)],
        messages := [("a1", m17), ("a2", m18), ("capabilities", m13), ("v1", m14), ("v2", m15)] },
    fresh sourceTheory 44,
    fresh sourceTheory 45,
    -- createDevice
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("measure", 45), ("oid", 44)],
        messages := [("a1", m41), ("a2", m42), ("capabilities", m37), ("v1", m38), ("v2", m39)] },
    fresh sourceTheory 50,
    fresh sourceTheory 51,
    -- createDevice
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("measure", 51), ("oid", 50)],
        messages := [("a1", m25), ("a2", m26), ("capabilities", m9), ("v1", m20), ("v2", m21)] },
    fresh sourceTheory 56,
    -- I_Version_FirstRequest
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("oid", 38), ("oidR", 50), ("tid", 56)],
        messages := [("A", m19), ("AR", m27), ("C", m13), ("CR", m9), ("V", m16), ("VR", m22)] },
    -- I_Capabilities_Request
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("oid", 38), ("oidR", 50), ("tid", 56)],
        messages := [("A", m19), ("C", m13), ("V", m16), ("VCATranscript", m51), ("VR", m22), ("optionsTranscript", m44), ("trash1", m44), ("trash2", m44), ("vx", m0)] },
    -- I_Algorithms_Request
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("oid", 38), ("oidR", 50), ("tid", 56)],
        messages := [("A", m19), ("C", m13), ("CR", m9), ("V", m16), ("VCATranscript", m56), ("optionsTranscript", m44), ("vx", m0)] },
    -- I_Algorithms_ProcessResponse
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("oid", 38), ("oidR", 50), ("tid", 56)],
        messages := [("A", m19), ("C", m13), ("V", m16), ("VCATranscript", m62), ("ax", m1), ("optionsTranscript", m44), ("vx", m0)] },
    fresh sourceTheory 68,
    -- R_Version_FirstResponse
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("oid", 50), ("oidI", 44), ("tid", 68)],
        messages := [("A", m27), ("AI", m43), ("C", m9), ("CI", m37), ("V", m22), ("VI", m40)] },
    -- R_Capabilities_Response
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("oid", 50), ("oidI", 44), ("tid", 68)],
        messages := [("A", m27), ("C", m9), ("CI", m13), ("V", m22), ("VCATranscript", m65), ("optionsTranscript", m44), ("vx", m0)] },
    -- R_Algorithms_Response
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("oid", 50), ("oidI", 44), ("tid", 68)],
        messages := [("A", m27), ("AI", m19), ("C", m9), ("V", m22), ("VCATranscript", m66), ("ax", m1), ("optionsTranscript", m44), ("vx", m0)] },
    fresh sourceTheory 78,
    -- R_Spawn_new_PK_Session
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("oidI", 44), ("oidR", 50), ("sid", 78), ("tidR", 68)],
        messages := [("AR", m27), ("CR", m9), ("VCATranscriptR", m68), ("VR", m22), ("axR", m1), ("digestI", m44), ("optionsTranscriptR", m44), ("pubKI", m44), ("version", m0)] },
    fresh sourceTheory 82,
    -- CreateRootCert
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 82)] },
    fresh sourceTheory 87,
    -- A_getCertHonest
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("ltk", 87), ("oid", 50), ("rootkey", 82)],
        messages := [("A", m27), ("C", m9), ("V", m22)] },
    fresh sourceTheory 93,
    -- A_getCertHonest
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("ltk", 93), ("oid", 38), ("rootkey", 82)],
        messages := [("A", m19), ("C", m13), ("V", m16)] },
    observe sourceTheory m75,
    send sourceTheory m75,
    fresh sourceTheory 101,
    -- I_Spawn_new_PK_Session
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("oidI", 38), ("oidR", 50), ("rootkey", 82), ("sid", 101), ("tidI", 56)],
        messages := [("AI", m19), ("CI", m13), ("VCATranscriptI", m68), ("VI", m16), ("axI", m1), ("digestR", m44), ("in_pkR", m70), ("optionsTranscriptI", m44), ("somePKR", m44), ("version", m0)] },
    fresh sourceTheory 105,
    fresh sourceTheory 106,
    fresh sourceTheory 107,
    -- I_KE_Request
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
        fresh := [("initSessionId", 107), ("newPrivKey", 106), ("nonce", 105), ("oidI", 38), ("oidR", 50), ("sid", 101), ("tid", 56)],
        messages := [("VCATrancriptI", m68), ("digestR", m76), ("gke", m44), ("messageTranscript", m84), ("pkR", m70), ("version", m0)] },
    observe sourceTheory m94,
    send sourceTheory m94,
    fresh sourceTheory 113,
    fresh sourceTheory 114,
    fresh sourceTheory 115,
    -- R_KE_Response
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("ltkR", 87), ("oidI", 44), ("oidR", 50), ("respNonce", 113), ("respPrivKey", 115), ("respSessionId", 114), ("sid", 78), ("tidR", 68)],
        messages := [("VCATrancript", m68), ("certR", m74), ("gke", m44), ("initSessionId", m86), ("ker", m44), ("messageTranscript", m95), ("nonce", m87), ("publicKey", m90), ("somedigestI", m44), ("somepkI", m44), ("version", m0)] },
    observe sourceTheory m146,
    send sourceTheory m182,
    -- I_KE_ProcessAndVerify
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("initSessionId", 107), ("ltkR", 87), ("oidI", 38), ("oidR", 50), ("privKey", 106), ("sid", 101), ("tid", 56)],
        messages := [("K1_Transcript_HMAC", m168), ("K1_Transcript_Sign", m153), ("VCATrancriptI", m68), ("digest", m76), ("in_finished_key", m174), ("messageTranscript", m184), ("respNonce", m98), ("respPublicKey", m100), ("respSessionId", m96), ("rsp", m44), ("somepkR", m70), ("version", m0)] },
    -- I_DeliverEncap_SendDigest
    GroundBindings.protocolStep sourceTheory 21 (by decide) {
        fresh := [("initSessionId", 107), ("ltkI", 93), ("oidI", 38), ("oidR", 50), ("privKey", 106), ("sid", 101), ("tid", 56)],
        messages := [("VCATranscript", m68), ("bindSid", m185), ("certI", m190), ("digest", m76), ("handshake_secret", m172), ("init_finished_key", m193), ("messageTranscript", m197), ("resp_finished_key", m174), ("somepkR", m70), ("version", m0)] },
    -- I_DeliverEncap_SendCertificate
    GroundBindings.protocolStep sourceTheory 23 (by decide) {
        fresh := [("initSessionId", 107), ("ltkI", 93), ("oidI", 38), ("oidR", 50), ("privKey", 106), ("sid", 101), ("tid", 56)],
        messages := [("VCATranscript", m68), ("bindSid", m185), ("certI", m190), ("digest", m76), ("handshake_secret", m172), ("init_finished_key", m193), ("messageTranscript", m197), ("resp_finished_key", m174), ("somepkR", m70), ("version", m0)] },
    -- I_FinishMutualAuth_Request
    GroundBindings.protocolStep sourceTheory 27 (by decide) {
        fresh := [("initSessionId", 107), ("ltkI", 93), ("oidI", 38), ("oidR", 50), ("privKey", 106), ("sid", 101), ("tid", 56)],
        messages := [("VCATranscript", m68), ("bindSid", m185), ("certI", m190), ("digest", m76), ("handshake_secret", m172), ("init_finished_key", m193), ("messageTranscript", m195), ("resp_finished_key", m174), ("somepkR", m70), ("version", m0)] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_CurrentThreadI {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CurrentThreadI" xs q) :
    (q = 74 ∧ xs = [cls m198.term, cls m186.term, cls m71.term]) ∨
    (q = 75 ∧ xs = [cls m198.term, cls m186.term, cls m71.term]) ∨
    (q = 76 ∧ xs = [cls m198.term, cls m186.term, cls m71.term]) ∨
    (q = 77 ∧ xs = [cls m198.term, cls m186.term, cls m71.term]) ∨
    (q = 93 ∧ xs = [cls m198.term, cls m186.term, cls m71.term]) ∨
    (q = 97 ∧ xs = [cls m198.term, cls m186.term, cls m71.term]) ∨
    (q = 106 ∧ xs = [cls m198.term, cls m186.term, cls m71.term]) ∨
    (q = 107 ∧ xs = [cls m198.term, cls m186.term, cls m71.term]) ∨
    (q = 108 ∧ xs = [cls m198.term, cls m186.term, cls m71.term]) ∨
    (q = 109 ∧ xs = [cls m198.term, cls m186.term, cls m71.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(74, [m198.term, m186.term, m71.term]), (75, [m198.term, m186.term, m71.term]), (76, [m198.term, m186.term, m71.term]), (77, [m198.term, m186.term, m71.term]), (93, [m198.term, m186.term, m71.term]), (97, [m198.term, m186.term, m71.term]), (106, [m198.term, m186.term, m71.term]), (107, [m198.term, m186.term, m71.term]), (108, [m198.term, m186.term, m71.term]), (109, [m198.term, m186.term, m71.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))))))

private theorem possibilities_CurrentThreadR {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CurrentThreadR" xs q) :
    (q = 79 ∧ xs = [cls m199.term, cls m200.term, cls m71.term]) ∨
    (q = 80 ∧ xs = [cls m199.term, cls m200.term, cls m71.term]) ∨
    (q = 81 ∧ xs = [cls m199.term, cls m200.term, cls m71.term]) ∨
    (q = 83 ∧ xs = [cls m199.term, cls m200.term, cls m71.term]) ∨
    (q = 103 ∧ xs = [cls m199.term, cls m200.term, cls m71.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(79, [m199.term, m200.term, m71.term]), (80, [m199.term, m200.term, m71.term]), (81, [m199.term, m200.term, m71.term]), (83, [m199.term, m200.term, m71.term]), (103, [m199.term, m200.term, m71.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))

private theorem possibilities_IStartKEX {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "IStartKEX" xs q) :
    (q = 93 ∧ xs = [cls m201.term, cls m198.term, cls m186.term, cls m71.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(93, [m201.term, m198.term, m186.term, m71.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_InitReachVCA {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "InitReachVCA" xs q) :
    (q = 77 ∧ xs = [cls m198.term, cls m186.term, cls m71.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(77, [m198.term, m186.term, m71.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_OneCert {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OneCert" xs q) :
    (q = 87 ∧ xs = [cls m71.term]) ∨
    (q = 89 ∧ xs = [cls m186.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(87, [m71.term]), (89, [m186.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_RStartKEX {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RStartKEX" xs q) :
    (q = 83 ∧ xs = [cls m202.term, cls m199.term, cls m200.term, cls m71.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(83, [m202.term, m199.term, m200.term, m71.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ReceiveKeyExchange {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ReceiveKeyExchange" xs q) :
    (q = 106 ∧ xs = [cls m201.term, cls m198.term, cls m186.term, cls m71.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(106, [m201.term, m198.term, m186.term, m71.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RespReachVCA {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RespReachVCA" xs q) :
    (q = 81 ∧ xs = [cls m199.term, cls m200.term, cls m71.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(81, [m199.term, m200.term, m71.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RootOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RootOnce" xs q) :
    (q = 85 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(85, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_SendEncapsulatedCertificate {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "SendEncapsulatedCertificate" xs q) :
    (q = 108 ∧ xs = [cls m201.term, cls m198.term, cls m186.term, cls m71.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(108, [m201.term, m198.term, m186.term, m71.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_SendEncapsulatedDigest {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "SendEncapsulatedDigest" xs q) :
    (q = 107 ∧ xs = [cls m201.term, cls m198.term, cls m186.term, cls m71.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(107, [m201.term, m198.term, m186.term, m71.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_SendKEResponse {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "SendKEResponse" xs q) :
    (q = 103 ∧ xs = [cls m202.term, cls m199.term, cls m200.term, cls m71.term, cls m96.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(103, [m202.term, m199.term, m200.term, m71.term, m96.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_StartFinishKEMutualAuth {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "StartFinishKEMutualAuth" xs q) :
    (q = 109 ∧ xs = [cls m201.term, cls m198.term, cls m186.term, cls m71.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(109, [m201.term, m198.term, m186.term, m71.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_StartKeyExchange {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "StartKeyExchange" xs q) :
    (q = 97 ∧ xs = [cls m201.term, cls m198.term, cls m186.term, cls m71.term, cls m86.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(97, [m201.term, m198.term, m186.term, m71.term, m86.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_StartThreadI {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "StartThreadI" xs q) :
    (q = 74 ∧ xs = [cls m198.term, cls m186.term, cls m71.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(74, [m198.term, m186.term, m71.term])] at hr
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
  have apart0 : cls m186.term ≠ cls m71.term :=
    distinctFreeMessages m186.term m71.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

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

theorem proof : spdm_kex.can_reach_encap_ack_init := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m201.term, m201.built, m198.term, m198.built, m186.term, m186.built, m71.term, m71.built, m86.term, m86.built, 77, 97, 106, 107, 108, 109,
    ⟨⟨77, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.head _))))⟩, ⟨⟨97, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩, ⟨⟨106, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.head _))))⟩, ⟨⟨107, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.head _))))⟩, ⟨⟨108, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.head _))))⟩, ⟨⟨109, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩, ⟨(by decide : (77 : Rat) < 97), ⟨(by decide : (97 : Rat) < 106), ⟨(by decide : (106 : Rat) < 107), ⟨(by decide : (107 : Rat) < 108), ⟨(by decide : (108 : Rat) < 109), ⟨(by rintro ⟨_, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by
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
      change (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_oid1 : Message), InDomain sourceTheory.sig .msg msg_oid1 → (∀ (msg_oid2 : Message), InDomain sourceTheory.sig .msg msg_oid2 → (∀ (msg_oidR1 : Message), InDomain sourceTheory.sig .msg msg_oidR1 → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "SendEncapsulatedDigest" [cls msg_sid1, cls msg_tid1, cls msg_oid1, cls msg_oidR1] time_x) ∧ (observed "SendEncapsulatedDigest" [cls msg_sid2, cls msg_tid2, cls msg_oid2, cls msg_oidR2] time_y)) → (time_x = time_y))))))))))))
      intro msg_sid1 _ msg_sid2 _ msg_tid1 _ msg_tid2 _ msg_oid1 _ msg_oid2 _ msg_oidR1 _ msg_oidR2 _ time_x time_y
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_SendEncapsulatedDigest h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_SendEncapsulatedDigest h1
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
      grind)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end spdm_kex.can_reach_encap_ack_init
