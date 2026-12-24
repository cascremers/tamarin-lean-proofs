import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.Trace
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality

namespace spdm_kex.can_reach_encap_cert_resp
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
private def m5 : Value sourceTheory.sig := .pub "?CR"
private def m6 : Value sourceTheory.sig := .pub "Capabilities"
private def m7 : Value sourceTheory.sig := .app "pair" [m0, m5] (by decide)
private def m8 : Value sourceTheory.sig := .app "pair" [m6, m7] (by decide)
private def m9 : Value sourceTheory.sig := .pub "?C"
private def m10 : Value sourceTheory.sig := .pub "?v1"
private def m11 : Value sourceTheory.sig := .pub "?v2"
private def m12 : Value sourceTheory.sig := .app "pair" [m10, m11] (by decide)
private def m13 : Value sourceTheory.sig := .pub "?a1"
private def m14 : Value sourceTheory.sig := .pub "?a2"
private def m15 : Value sourceTheory.sig := .app "pair" [m13, m14] (by decide)
private def m16 : Value sourceTheory.sig := .pub "Negotiate_Algorithms"
private def m17 : Value sourceTheory.sig := .app "pair" [m0, m15] (by decide)
private def m18 : Value sourceTheory.sig := .app "pair" [m16, m17] (by decide)
private def m19 : Value sourceTheory.sig := .pub "?v1.1"
private def m20 : Value sourceTheory.sig := .pub "?v2.1"
private def m21 : Value sourceTheory.sig := .app "pair" [m19, m20] (by decide)
private def m22 : Value sourceTheory.sig := .pub "Version"
private def m23 : Value sourceTheory.sig := .app "pair" [m22, m21] (by decide)
private def m24 : Value sourceTheory.sig := .pub "?a1.1"
private def m25 : Value sourceTheory.sig := .pub "?a2.1"
private def m26 : Value sourceTheory.sig := .app "pair" [m24, m25] (by decide)
private def m27 : Value sourceTheory.sig := .pub "Get_Capabilities"
private def m28 : Value sourceTheory.sig := .app "pair" [m0, m9] (by decide)
private def m29 : Value sourceTheory.sig := .app "pair" [m27, m28] (by decide)
private def m30 : Value sourceTheory.sig := .pub "Get_Version"
private def m31 : Value sourceTheory.sig := .pub "1"
private def m32 : Value sourceTheory.sig := .app "pair" [m30, m31] (by decide)
private def m33 : Value sourceTheory.sig := .pub "NULL"
private def m34 : Value sourceTheory.sig := .app "pair" [m2, m33] (by decide)
private def m35 : Value sourceTheory.sig := .app "pair" [m6, m33] (by decide)
private def m36 : Value sourceTheory.sig := .app "pair" [m30, m32] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m16, m33] (by decide)
private def m38 : Value sourceTheory.sig := .app "union" [m36, m37] (by decide)
private def m39 : Value sourceTheory.sig := .app "union" [m35, m38] (by decide)
private def m40 : Value sourceTheory.sig := .app "union" [m34, m39] (by decide)
private def m41 : Value sourceTheory.sig := .app "pair" [m27, m29] (by decide)
private def m42 : Value sourceTheory.sig := .app "pair" [m22, m23] (by decide)
private def m43 : Value sourceTheory.sig := .app "union" [m36, m42] (by decide)
private def m44 : Value sourceTheory.sig := .app "union" [m41, m43] (by decide)
private def m45 : Value sourceTheory.sig := .app "union" [m34, m44] (by decide)
private def m46 : Value sourceTheory.sig := .app "pair" [m6, m8] (by decide)
private def m47 : Value sourceTheory.sig := .app "pair" [m16, m18] (by decide)
private def m48 : Value sourceTheory.sig := .app "union" [m47, m42] (by decide)
private def m49 : Value sourceTheory.sig := .app "union" [m36, m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "union" [m41, m49] (by decide)
private def m51 : Value sourceTheory.sig := .app "union" [m46, m50] (by decide)
private def m52 : Value sourceTheory.sig := .fresh 57
private def m53 : Value sourceTheory.sig := .app "pk" [m52] (by decide)
private def m54 : Value sourceTheory.sig := .fresh 28
private def m55 : Value sourceTheory.sig := .app "pair" [m54, m53] (by decide)
private def m56 : Value sourceTheory.sig := .fresh 52
private def m57 : Value sourceTheory.sig := .app "sign" [m55, m56] (by decide)
private def m58 : Value sourceTheory.sig := .app "pair" [m53, m57] (by decide)
private def m59 : Value sourceTheory.sig := .pub "Deliver_Encap_Digest"
private def m60 : Value sourceTheory.sig := .app "pair" [m0, m57] (by decide)
private def m61 : Value sourceTheory.sig := .app "pair" [m59, m60] (by decide)
private def m62 : Value sourceTheory.sig := .fresh 63
private def m63 : Value sourceTheory.sig := .app "pk" [m62] (by decide)
private def m64 : Value sourceTheory.sig := .fresh 34
private def m65 : Value sourceTheory.sig := .app "pair" [m64, m63] (by decide)
private def m66 : Value sourceTheory.sig := .app "sign" [m65, m56] (by decide)
private def m67 : Value sourceTheory.sig := .app "pair" [m63, m66] (by decide)
private def m68 : Value sourceTheory.sig := .app "pair" [m2, m4] (by decide)
private def m69 : Value sourceTheory.sig := .app "union" [m68, m51] (by decide)
private def m70 : Value sourceTheory.sig := .app "h" [m66] (by decide)
private def m71 : Value sourceTheory.sig := .pub "Finish"
private def m72 : Value sourceTheory.sig := .app "pair" [m71, m33] (by decide)
private def m73 : Value sourceTheory.sig := .pub "Finish_Rsp"
private def m74 : Value sourceTheory.sig := .app "pair" [m73, m33] (by decide)
private def m75 : Value sourceTheory.sig := .pub "Key_Exchange_Resp"
private def m76 : Value sourceTheory.sig := .app "pair" [m75, m33] (by decide)
private def m77 : Value sourceTheory.sig := .app "union" [m74, m76] (by decide)
private def m78 : Value sourceTheory.sig := .app "union" [m72, m77] (by decide)
private def m79 : Value sourceTheory.sig := .pub "Get_Key_Exchange"
private def m80 : Value sourceTheory.sig := .fresh 79
private def m81 : Value sourceTheory.sig := .fresh 77
private def m82 : Value sourceTheory.sig := .pub "g"
private def m83 : Value sourceTheory.sig := .fresh 78
private def m84 : Value sourceTheory.sig := .app "exp" [m82, m83] (by decide)
private def m85 : Value sourceTheory.sig := .app "pair" [m81, m84] (by decide)
private def m86 : Value sourceTheory.sig := .app "pair" [m80, m85] (by decide)
private def m87 : Value sourceTheory.sig := .app "pair" [m0, m86] (by decide)
private def m88 : Value sourceTheory.sig := .app "pair" [m79, m87] (by decide)
private def m89 : Value sourceTheory.sig := .app "union" [m37, m42] (by decide)
private def m90 : Value sourceTheory.sig := .app "union" [m36, m89] (by decide)
private def m91 : Value sourceTheory.sig := .app "union" [m34, m90] (by decide)
private def m92 : Value sourceTheory.sig := .app "union" [m46, m44] (by decide)
private def m93 : Value sourceTheory.sig := .app "union" [m72, m74] (by decide)
private def m94 : Value sourceTheory.sig := .fresh 100
private def m95 : Value sourceTheory.sig := .pub "No_Mutual_auth"
private def m96 : Value sourceTheory.sig := .fresh 99
private def m97 : Value sourceTheory.sig := .fresh 101
private def m98 : Value sourceTheory.sig := .app "exp" [m82, m97] (by decide)
private def m99 : Value sourceTheory.sig := .pub "Key_Exchange_Resp_Signing"
private def m100 : Value sourceTheory.sig := .app "pair" [m79, m88] (by decide)
private def m101 : Value sourceTheory.sig := .app "pair" [m33, m33] (by decide)
private def m102 : Value sourceTheory.sig := .app "pair" [m98, m101] (by decide)
private def m103 : Value sourceTheory.sig := .app "pair" [m96, m102] (by decide)
private def m104 : Value sourceTheory.sig := .app "pair" [m95, m103] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m94, m104] (by decide)
private def m106 : Value sourceTheory.sig := .app "pair" [m0, m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "pair" [m75, m106] (by decide)
private def m108 : Value sourceTheory.sig := .app "pair" [m75, m107] (by decide)
private def m109 : Value sourceTheory.sig := .app "union" [m108, m93] (by decide)
private def m110 : Value sourceTheory.sig := .app "union" [m100, m109] (by decide)
private def m111 : Value sourceTheory.sig := .app "pair" [m70, m110] (by decide)
private def m112 : Value sourceTheory.sig := .app "pair" [m69, m111] (by decide)
private def m113 : Value sourceTheory.sig := .app "pair" [m99, m112] (by decide)
private def m114 : Value sourceTheory.sig := .app "pair" [m0, m113] (by decide)
private def m115 : Value sourceTheory.sig := .app "h" [m114] (by decide)
private def m116 : Value sourceTheory.sig := .app "sign" [m115, m62] (by decide)
private def m117 : Value sourceTheory.sig := .app "pair" [m116, m33] (by decide)
private def m118 : Value sourceTheory.sig := .app "pair" [m98, m117] (by decide)
private def m119 : Value sourceTheory.sig := .app "pair" [m96, m118] (by decide)
private def m120 : Value sourceTheory.sig := .app "pair" [m95, m119] (by decide)
private def m121 : Value sourceTheory.sig := .app "pair" [m94, m120] (by decide)
private def m122 : Value sourceTheory.sig := .app "pair" [m0, m121] (by decide)
private def m123 : Value sourceTheory.sig := .app "pair" [m75, m122] (by decide)
private def m124 : Value sourceTheory.sig := .app "pair" [m75, m123] (by decide)
private def m125 : Value sourceTheory.sig := .app "union" [m124, m93] (by decide)
private def m126 : Value sourceTheory.sig := .app "union" [m100, m125] (by decide)
private def m127 : Value sourceTheory.sig := .app "pair" [m70, m126] (by decide)
private def m128 : Value sourceTheory.sig := .app "pair" [m69, m127] (by decide)
private def m129 : Value sourceTheory.sig := .app "h" [m128] (by decide)
private def m130 : Value sourceTheory.sig := .app "exp" [m84, m97] (by decide)
private def m131 : Value sourceTheory.sig := .pub "salt_o"
private def m132 : Value sourceTheory.sig := .app "hmac" [m130, m131] (by decide)
private def m133 : Value sourceTheory.sig := .pub "resp_hs_data"
private def m134 : Value sourceTheory.sig := .app "hkdf" [m132, m129, m133] (by decide)
private def m135 : Value sourceTheory.sig := .pub "finished"
private def m136 : Value sourceTheory.sig := .app "hkdf" [m134, m0, m135] (by decide)
private def m137 : Value sourceTheory.sig := .app "hmac" [m129, m136] (by decide)
private def m138 : Value sourceTheory.sig := .app "pair" [m116, m137] (by decide)
private def m139 : Value sourceTheory.sig := .app "pair" [m98, m138] (by decide)
private def m140 : Value sourceTheory.sig := .app "pair" [m96, m139] (by decide)
private def m141 : Value sourceTheory.sig := .app "pair" [m95, m140] (by decide)
private def m142 : Value sourceTheory.sig := .app "pair" [m94, m141] (by decide)
private def m143 : Value sourceTheory.sig := .app "pair" [m0, m142] (by decide)
private def m144 : Value sourceTheory.sig := .app "pair" [m75, m143] (by decide)
private def m145 : Value sourceTheory.sig := .app "union" [m100, m108] (by decide)
private def m146 : Value sourceTheory.sig := .app "union" [m74, m145] (by decide)
private def m147 : Value sourceTheory.sig := .app "union" [m72, m146] (by decide)
private def m148 : Value sourceTheory.sig := .app "pair" [m70, m147] (by decide)
private def m149 : Value sourceTheory.sig := .app "pair" [m69, m148] (by decide)
private def m150 : Value sourceTheory.sig := .app "pair" [m99, m149] (by decide)
private def m151 : Value sourceTheory.sig := .app "pair" [m0, m150] (by decide)
private def m152 : Value sourceTheory.sig := .app "h" [m151] (by decide)
private def m153 : Value sourceTheory.sig := .app "sign" [m152, m62] (by decide)
private def m154 : Value sourceTheory.sig := .app "pair" [m153, m33] (by decide)
private def m155 : Value sourceTheory.sig := .app "pair" [m98, m154] (by decide)
private def m156 : Value sourceTheory.sig := .app "pair" [m96, m155] (by decide)
private def m157 : Value sourceTheory.sig := .app "pair" [m95, m156] (by decide)
private def m158 : Value sourceTheory.sig := .app "pair" [m94, m157] (by decide)
private def m159 : Value sourceTheory.sig := .app "pair" [m0, m158] (by decide)
private def m160 : Value sourceTheory.sig := .app "pair" [m75, m159] (by decide)
private def m161 : Value sourceTheory.sig := .app "pair" [m75, m160] (by decide)
private def m162 : Value sourceTheory.sig := .app "union" [m100, m161] (by decide)
private def m163 : Value sourceTheory.sig := .app "union" [m74, m162] (by decide)
private def m164 : Value sourceTheory.sig := .app "union" [m72, m163] (by decide)
private def m165 : Value sourceTheory.sig := .app "pair" [m70, m164] (by decide)
private def m166 : Value sourceTheory.sig := .app "pair" [m69, m165] (by decide)
private def m167 : Value sourceTheory.sig := .app "h" [m166] (by decide)
private def m168 : Value sourceTheory.sig := .app "mult" [m83, m97] (by decide)
private def m169 : Value sourceTheory.sig := .app "exp" [m82, m168] (by decide)
private def m170 : Value sourceTheory.sig := .app "hmac" [m169, m131] (by decide)
private def m171 : Value sourceTheory.sig := .app "hkdf" [m170, m167, m133] (by decide)
private def m172 : Value sourceTheory.sig := .app "hkdf" [m171, m0, m135] (by decide)
private def m173 : Value sourceTheory.sig := .app "hmac" [m167, m172] (by decide)
private def m174 : Value sourceTheory.sig := .app "pair" [m153, m173] (by decide)
private def m175 : Value sourceTheory.sig := .app "pair" [m98, m174] (by decide)
private def m176 : Value sourceTheory.sig := .app "pair" [m96, m175] (by decide)
private def m177 : Value sourceTheory.sig := .app "pair" [m95, m176] (by decide)
private def m178 : Value sourceTheory.sig := .app "pair" [m94, m177] (by decide)
private def m179 : Value sourceTheory.sig := .app "pair" [m0, m178] (by decide)
private def m180 : Value sourceTheory.sig := .app "pair" [m75, m179] (by decide)
private def m181 : Value sourceTheory.sig := .app "union" [m74, m100] (by decide)
private def m182 : Value sourceTheory.sig := .app "union" [m72, m181] (by decide)
private def m183 : Value sourceTheory.sig := .app "sid" [m80, m94] (by decide)
private def m184 : Value sourceTheory.sig := .pub "init_hs_data"
private def m185 : Value sourceTheory.sig := .app "hkdf" [m170, m167, m184] (by decide)
private def m186 : Value sourceTheory.sig := .app "hkdf" [m185, m0, m135] (by decide)
private def m187 : Value sourceTheory.sig := .app "pair" [m75, m180] (by decide)
private def m188 : Value sourceTheory.sig := .app "union" [m100, m187] (by decide)
private def m189 : Value sourceTheory.sig := .app "union" [m74, m188] (by decide)
private def m190 : Value sourceTheory.sig := .app "union" [m72, m189] (by decide)
private def m191 : Value sourceTheory.sig := .app "h" [m57] (by decide)
private def m192 : Value sourceTheory.sig := .app "pair" [m0, m191] (by decide)
private def m193 : Value sourceTheory.sig := .app "pair" [m59, m192] (by decide)
private def m194 : Value sourceTheory.sig := .fresh 40
private def m195 : Value sourceTheory.sig := .fresh 85
private def m196 : Value sourceTheory.sig := .fresh 73
private def m197 : Value sourceTheory.sig := .fresh 95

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
    publicName sourceTheory "?CR",
    send sourceTheory m5,
    publicName sourceTheory "Capabilities",
    construct sourceTheory "pair" [m0, m5] (by decide +kernel),
    construct sourceTheory "pair" [m6, m7] (by decide +kernel),
    send sourceTheory m8,
    publicName sourceTheory "?C",
    send sourceTheory m9,
    publicName sourceTheory "?v1",
    publicName sourceTheory "?v2",
    construct sourceTheory "pair" [m10, m11] (by decide +kernel),
    send sourceTheory m12,
    publicName sourceTheory "?a1",
    publicName sourceTheory "?a2",
    construct sourceTheory "pair" [m13, m14] (by decide +kernel),
    send sourceTheory m15,
    publicName sourceTheory "Negotiate_Algorithms",
    construct sourceTheory "pair" [m0, m15] (by decide +kernel),
    construct sourceTheory "pair" [m16, m17] (by decide +kernel),
    send sourceTheory m18,
    publicName sourceTheory "?v1.1",
    publicName sourceTheory "?v2.1",
    construct sourceTheory "pair" [m19, m20] (by decide +kernel),
    send sourceTheory m21,
    publicName sourceTheory "Version",
    construct sourceTheory "pair" [m22, m21] (by decide +kernel),
    send sourceTheory m23,
    publicName sourceTheory "?a1.1",
    publicName sourceTheory "?a2.1",
    construct sourceTheory "pair" [m24, m25] (by decide +kernel),
    send sourceTheory m26,
    publicName sourceTheory "Get_Capabilities",
    construct sourceTheory "pair" [m0, m9] (by decide +kernel),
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
        messages := [("a1", m13), ("a2", m14), ("capabilities", m9), ("v1", m10), ("v2", m11)] },
    fresh sourceTheory 34,
    fresh sourceTheory 35,
    -- createDevice
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("measure", 35), ("oid", 34)],
        messages := [("a1", m24), ("a2", m25), ("capabilities", m5), ("v1", m19), ("v2", m20)] },
    fresh sourceTheory 40,
    -- I_Version_FirstRequest
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("oid", 28), ("oidR", 34), ("tid", 40)],
        messages := [("A", m15), ("AR", m26), ("C", m9), ("CR", m5), ("V", m12), ("VR", m21)] },
    -- I_Capabilities_Request
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("oid", 28), ("oidR", 34), ("tid", 40)],
        messages := [("A", m15), ("C", m9), ("V", m12), ("VCATranscript", m40), ("VR", m21), ("optionsTranscript", m33), ("trash1", m33), ("trash2", m33), ("vx", m0)] },
    -- I_Algorithms_Request
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("oid", 28), ("oidR", 34), ("tid", 40)],
        messages := [("A", m15), ("C", m9), ("CR", m5), ("V", m12), ("VCATranscript", m45), ("optionsTranscript", m33), ("vx", m0)] },
    -- I_Algorithms_ProcessResponse
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("oid", 28), ("oidR", 34), ("tid", 40)],
        messages := [("A", m15), ("C", m9), ("V", m12), ("VCATranscript", m51), ("ax", m1), ("optionsTranscript", m33), ("vx", m0)] },
    fresh sourceTheory 52,
    -- CreateRootCert
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 52)] },
    fresh sourceTheory 57,
    -- A_getCertHonest
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("ltk", 57), ("oid", 28), ("rootkey", 52)],
        messages := [("A", m15), ("C", m9), ("V", m12)] },
    fresh sourceTheory 63,
    -- A_getCertHonest
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("ltk", 63), ("oid", 34), ("rootkey", 52)],
        messages := [("A", m26), ("C", m5), ("V", m21)] },
    publicName sourceTheory "Deliver_Encap_Digest",
    observe sourceTheory m58,
    construct sourceTheory "snd" [m58] (by decide +kernel),
    construct sourceTheory "pair" [m0, m57] (by decide +kernel),
    construct sourceTheory "pair" [m59, m60] (by decide +kernel),
    send sourceTheory m61,
    observe sourceTheory m67,
    send sourceTheory m67,
    fresh sourceTheory 73,
    -- I_Spawn_new_PK_Session
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("oidI", 28), ("oidR", 34), ("rootkey", 52), ("sid", 73), ("tidI", 40)],
        messages := [("AI", m15), ("CI", m9), ("VCATranscriptI", m69), ("VI", m12), ("axI", m1), ("digestR", m33), ("in_pkR", m63), ("optionsTranscriptI", m33), ("somePKR", m33), ("version", m0)] },
    fresh sourceTheory 77,
    fresh sourceTheory 78,
    fresh sourceTheory 79,
    -- I_KE_Request
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
        fresh := [("initSessionId", 79), ("newPrivKey", 78), ("nonce", 77), ("oidI", 28), ("oidR", 34), ("sid", 73), ("tid", 40)],
        messages := [("VCATrancriptI", m69), ("digestR", m70), ("gke", m33), ("messageTranscript", m78), ("pkR", m63), ("version", m0)] },
    observe sourceTheory m88,
    send sourceTheory m88,
    fresh sourceTheory 85,
    -- R_Version_FirstResponse
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("oid", 34), ("oidI", 28), ("tid", 85)],
        messages := [("A", m26), ("AI", m15), ("C", m5), ("CI", m9), ("V", m21), ("VI", m12)] },
    -- R_Capabilities_Response
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("oid", 34), ("oidI", 28), ("tid", 85)],
        messages := [("A", m26), ("C", m5), ("CI", m9), ("V", m21), ("VCATranscript", m91), ("optionsTranscript", m33), ("vx", m0)] },
    -- R_Algorithms_Response
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("oid", 34), ("oidI", 28), ("tid", 85)],
        messages := [("A", m26), ("AI", m15), ("C", m5), ("V", m21), ("VCATranscript", m92), ("ax", m1), ("optionsTranscript", m33), ("vx", m0)] },
    fresh sourceTheory 95,
    -- R_Spawn_new_PK_Session
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("oidI", 28), ("oidR", 34), ("sid", 95), ("tidR", 85)],
        messages := [("AR", m26), ("CR", m5), ("VCATranscriptR", m69), ("VR", m21), ("axR", m1), ("digestI", m33), ("optionsTranscriptR", m33), ("pubKI", m33), ("version", m0)] },
    fresh sourceTheory 99,
    fresh sourceTheory 100,
    fresh sourceTheory 101,
    -- R_KE_Response
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("ltkR", 63), ("oidI", 28), ("oidR", 34), ("respNonce", 99), ("respPrivKey", 101), ("respSessionId", 100), ("sid", 95), ("tidR", 85)],
        messages := [("VCATrancript", m69), ("certR", m66), ("gke", m33), ("initSessionId", m80), ("ker", m33), ("messageTranscript", m93), ("nonce", m81), ("publicKey", m84), ("somedigestI", m33), ("somepkI", m33), ("version", m0)] },
    observe sourceTheory m144,
    send sourceTheory m180,
    -- I_KE_ProcessAndVerify
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("initSessionId", 79), ("ltkR", 63), ("oidI", 28), ("oidR", 34), ("privKey", 78), ("sid", 73), ("tid", 40)],
        messages := [("K1_Transcript_HMAC", m166), ("K1_Transcript_Sign", m151), ("VCATrancriptI", m69), ("digest", m70), ("in_finished_key", m172), ("messageTranscript", m182), ("respNonce", m96), ("respPublicKey", m98), ("respSessionId", m94), ("rsp", m33), ("somepkR", m63), ("version", m0)] },
    -- I_DeliverEncap_SendDigest
    GroundBindings.protocolStep sourceTheory 21 (by decide) {
        fresh := [("initSessionId", 79), ("ltkI", 57), ("oidI", 28), ("oidR", 34), ("privKey", 78), ("sid", 73), ("tid", 40)],
        messages := [("VCATranscript", m69), ("bindSid", m183), ("certI", m57), ("digest", m70), ("handshake_secret", m170), ("init_finished_key", m186), ("messageTranscript", m190), ("resp_finished_key", m172), ("somepkR", m63), ("version", m0)] },
    observe sourceTheory m193,
    send sourceTheory m193,
    -- R_EncapsResponseAck_RecvDigestGetCertificate
    GroundBindings.protocolStep sourceTheory 22 (by decide) {
        fresh := [("oidI", 28), ("oidR", 34), ("sid", 95), ("tidR", 85)],
        messages := [("VCATrancript", m69), ("bindSid", m183), ("digest_init", m191), ("handshake_secret", m170), ("init_finished_key", m186), ("messageTranscript", m190), ("resp_finished_key", m172), ("somedigestI", m33), ("somepkI", m33), ("version", m0)] },
    -- R_EncapsResponseAck_RecvCertificate
    GroundBindings.protocolStep sourceTheory 24 (by decide) {
        fresh := [("ltkI", 57), ("oidI", 28), ("oidR", 34), ("rootKey", 52), ("sid", 95), ("tidR", 85)],
        messages := [("AR", m26), ("CR", m5), ("VCATrancript", m69), ("VR", m21), ("bindSid", m183), ("digest_init", m191), ("handshake_secret", m170), ("init_finished_key", m186), ("messageTranscript", m190), ("resp_finished_key", m172), ("someVCATranscriptR", m69), ("somealg", m1), ("somedigestI", m33), ("someoptionsTranscriptR", m33), ("somepkI", m33), ("somepubKI", m33), ("version", m0)] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_CurrentThreadI {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CurrentThreadI" xs q) :
    (q = 55 ∧ xs = [cls m194.term, cls m54.term, cls m64.term]) ∨
    (q = 56 ∧ xs = [cls m194.term, cls m54.term, cls m64.term]) ∨
    (q = 57 ∧ xs = [cls m194.term, cls m54.term, cls m64.term]) ∨
    (q = 58 ∧ xs = [cls m194.term, cls m54.term, cls m64.term]) ∨
    (q = 74 ∧ xs = [cls m194.term, cls m54.term, cls m64.term]) ∨
    (q = 78 ∧ xs = [cls m194.term, cls m54.term, cls m64.term]) ∨
    (q = 93 ∧ xs = [cls m194.term, cls m54.term, cls m64.term]) ∨
    (q = 94 ∧ xs = [cls m194.term, cls m54.term, cls m64.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(55, [m194.term, m54.term, m64.term]), (56, [m194.term, m54.term, m64.term]), (57, [m194.term, m54.term, m64.term]), (58, [m194.term, m54.term, m64.term]), (74, [m194.term, m54.term, m64.term]), (78, [m194.term, m54.term, m64.term]), (93, [m194.term, m54.term, m64.term]), (94, [m194.term, m54.term, m64.term])] at hr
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

private theorem possibilities_CurrentThreadR {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CurrentThreadR" xs q) :
    (q = 82 ∧ xs = [cls m195.term, cls m54.term, cls m64.term]) ∨
    (q = 83 ∧ xs = [cls m195.term, cls m54.term, cls m64.term]) ∨
    (q = 84 ∧ xs = [cls m195.term, cls m54.term, cls m64.term]) ∨
    (q = 86 ∧ xs = [cls m195.term, cls m54.term, cls m64.term]) ∨
    (q = 90 ∧ xs = [cls m195.term, cls m54.term, cls m64.term]) ∨
    (q = 97 ∧ xs = [cls m195.term, cls m54.term, cls m64.term]) ∨
    (q = 98 ∧ xs = [cls m195.term, cls m54.term, cls m64.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(82, [m195.term, m54.term, m64.term]), (83, [m195.term, m54.term, m64.term]), (84, [m195.term, m54.term, m64.term]), (86, [m195.term, m54.term, m64.term]), (90, [m195.term, m54.term, m64.term]), (97, [m195.term, m54.term, m64.term]), (98, [m195.term, m54.term, m64.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))))

private theorem possibilities_IStartKEX {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "IStartKEX" xs q) :
    (q = 74 ∧ xs = [cls m196.term, cls m194.term, cls m54.term, cls m64.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(74, [m196.term, m194.term, m54.term, m64.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_InitReachVCA {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "InitReachVCA" xs q) :
    (q = 58 ∧ xs = [cls m194.term, cls m54.term, cls m64.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(58, [m194.term, m54.term, m64.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_OneCert {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OneCert" xs q) :
    (q = 62 ∧ xs = [cls m54.term]) ∨
    (q = 64 ∧ xs = [cls m64.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(62, [m54.term]), (64, [m64.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_RStartKEX {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RStartKEX" xs q) :
    (q = 86 ∧ xs = [cls m197.term, cls m195.term, cls m54.term, cls m64.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(86, [m197.term, m195.term, m54.term, m64.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ReceiveInitCertificate {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ReceiveInitCertificate" xs q) :
    (q = 98 ∧ xs = [cls m197.term, cls m195.term, cls m54.term, cls m64.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(98, [m197.term, m195.term, m54.term, m64.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ReceiveKeyExchange {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ReceiveKeyExchange" xs q) :
    (q = 93 ∧ xs = [cls m196.term, cls m194.term, cls m54.term, cls m64.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(93, [m196.term, m194.term, m54.term, m64.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ReceivedEncapsulatedDigest {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ReceivedEncapsulatedDigest" xs q) :
    (q = 97 ∧ xs = [cls m197.term, cls m195.term, cls m54.term, cls m64.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(97, [m197.term, m195.term, m54.term, m64.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RespReachVCA {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RespReachVCA" xs q) :
    (q = 84 ∧ xs = [cls m195.term, cls m54.term, cls m64.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(84, [m195.term, m54.term, m64.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_RootOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "RootOnce" xs q) :
    (q = 60 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(60, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_SendKEResponse {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "SendKEResponse" xs q) :
    (q = 90 ∧ xs = [cls m197.term, cls m195.term, cls m54.term, cls m64.term, cls m94.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(90, [m197.term, m195.term, m54.term, m64.term, m94.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_StartKeyExchange {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "StartKeyExchange" xs q) :
    (q = 78 ∧ xs = [cls m196.term, cls m194.term, cls m54.term, cls m64.term, cls m80.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(78, [m196.term, m194.term, m54.term, m64.term, m80.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_StartThreadI {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "StartThreadI" xs q) :
    (q = 55 ∧ xs = [cls m194.term, cls m54.term, cls m64.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(55, [m194.term, m54.term, m64.term])] at hr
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
  have apart0 : cls m54.term ≠ cls m64.term :=
    distinctFreeMessages m54.term m64.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

theorem proof : spdm_kex.can_reach_encap_cert_resp := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m196.term, m196.built, m197.term, m197.built, m194.term, m194.built, m195.term, m195.built, m54.term, m54.built, m64.term, m64.built, m80.term, m80.built, m94.term, m94.built, 58, 78, 93, 84, 90, 97, 98,
    ⟨⟨58, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.head _))))⟩, ⟨⟨78, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩, ⟨⟨93, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.head _))))⟩, ⟨⟨84, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩, ⟨⟨90, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩, ⟨⟨97, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.head _))))⟩, ⟨⟨98, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.head _))))⟩, ⟨(by decide : (58 : Rat) < 78), ⟨(by decide : (78 : Rat) < 93), ⟨(by decide : (84 : Rat) < 90), ⟨(by decide : (90 : Rat) < 97), ⟨(by rintro ⟨_, _, _, _, _, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by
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
      change (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_oid1 : Message), InDomain sourceTheory.sig .msg msg_oid1 → (∀ (msg_oid2 : Message), InDomain sourceTheory.sig .msg msg_oid2 → (∀ (msg_oidR1 : Message), InDomain sourceTheory.sig .msg msg_oidR1 → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "ReceivedEncapsulatedDigest" [cls msg_sid1, cls msg_tid1, cls msg_oid1, cls msg_oidR1] time_x) ∧ (observed "ReceivedEncapsulatedDigest" [cls msg_sid2, cls msg_tid2, cls msg_oid2, cls msg_oidR2] time_y)) → (time_x = time_y))))))))))))
      intro msg_sid1 _ msg_sid2 _ msg_tid1 _ msg_tid2 _ msg_oid1 _ msg_oid2 _ msg_oidR1 _ msg_oidR2 _ time_x time_y
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_ReceivedEncapsulatedDigest h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_ReceivedEncapsulatedDigest h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind), (by
      change (∀ (msg_sid1 : Message), InDomain sourceTheory.sig .msg msg_sid1 → (∀ (msg_sid2 : Message), InDomain sourceTheory.sig .msg msg_sid2 → (∀ (msg_tid1 : Message), InDomain sourceTheory.sig .msg msg_tid1 → (∀ (msg_tid2 : Message), InDomain sourceTheory.sig .msg msg_tid2 → (∀ (msg_oid1 : Message), InDomain sourceTheory.sig .msg msg_oid1 → (∀ (msg_oid2 : Message), InDomain sourceTheory.sig .msg msg_oid2 → (∀ (msg_oidR1 : Message), InDomain sourceTheory.sig .msg msg_oidR1 → (∀ (msg_oidR2 : Message), InDomain sourceTheory.sig .msg msg_oidR2 → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "ReceiveInitCertificate" [cls msg_sid1, cls msg_tid1, cls msg_oid1, cls msg_oidR1] time_x) ∧ (observed "ReceiveInitCertificate" [cls msg_sid2, cls msg_tid2, cls msg_oid2, cls msg_oidR2] time_y)) → (time_x = time_y))))))))))))
      intro msg_sid1 _ msg_sid2 _ msg_tid1 _ msg_tid2 _ msg_oid1 _ msg_oid2 _ msg_oidR1 _ msg_oidR2 _ time_x time_y
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_ReceiveInitCertificate h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_ReceiveInitCertificate h1
      simp only [List.cons.injEq, and_true] at rows_h1
      try simp only [← Msg.cls_eq_iff] at *
      grind)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end spdm_kex.can_reach_encap_cert_resp
