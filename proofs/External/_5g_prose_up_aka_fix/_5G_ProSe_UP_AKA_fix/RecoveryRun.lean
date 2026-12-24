import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.ReplaySetup
import TamarinDyLean.ProtocolProofs.UnionSize
import TamarinDyLean.ProtocolProofs.GroundRows
import TamarinDyLean.ProtocolProofs.GroundFreshness
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.GroundSingle
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace UP_5G_Prose_authentication_protocol.RecoveryRun
open Tamarin.Semantics GroundExecution
open UP_5G_Prose_authentication_protocol

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := UP_5G_Prose_authentication_protocol.deep

private def m0 : Value sourceTheory.sig := .pub "1"
private def m1 : Value sourceTheory.sig := .app "union" [m0, m0] (by decide)
private def m2 : Value sourceTheory.sig := .app "union" [m0, m1] (by decide)
private def m3 : Value sourceTheory.sig := .fresh 8
private def m4 : Value sourceTheory.sig := .app "union" [m3, m0] (by decide)
private def m5 : Value sourceTheory.sig := .fresh 1
private def m6 : Value sourceTheory.sig := .app "pk" [m5] (by decide)
private def m7 : Value sourceTheory.sig := .fresh 6
private def m8 : Value sourceTheory.sig := .fresh 15
private def m9 : Value sourceTheory.sig := .app "pair" [m7, m8] (by decide)
private def m10 : Value sourceTheory.sig := .app "aenc" [m9, m6] (by decide)
def m11 : Value sourceTheory.sig := .fresh 2
private def m12 : Value sourceTheory.sig := .app "pair" [m10, m11] (by decide)
private def m13 : Value sourceTheory.sig := .fresh 9
private def m14 : Value sourceTheory.sig := .fresh 10
private def m15 : Value sourceTheory.sig := .fresh 4
private def m16 : Value sourceTheory.sig := .fresh 17
private def m17 : Value sourceTheory.sig := .fresh 3
private def m18 : Value sourceTheory.sig := .app "pair" [m16, m17] (by decide)
private def m19 : Value sourceTheory.sig := .app "KDF" [m15, m18] (by decide)
private def m20 : Value sourceTheory.sig := .app "xor" [m19, m17] (by decide)
private def m21 : Value sourceTheory.sig := .fresh 12
private def m22 : Value sourceTheory.sig := .fresh 13
private def m23 : Value sourceTheory.sig := .fresh 16
private def m24 : Value sourceTheory.sig := .fresh 5
private def m25 : Value sourceTheory.sig := .app "pair" [m22, m23] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m21, m25] (by decide)
private def m27 : Value sourceTheory.sig := .app "pair" [m16, m26] (by decide)
private def m28 : Value sourceTheory.sig := .app "pair" [m20, m27] (by decide)
private def m29 : Value sourceTheory.sig := .app "pair" [m14, m28] (by decide)
private def m30 : Value sourceTheory.sig := .app "pair" [m13, m29] (by decide)
private def m31 : Value sourceTheory.sig := .app "pair" [m12, m30] (by decide)
private def m32 : Value sourceTheory.sig := .app "KDF" [m24, m31] (by decide)
private def m33 : Value sourceTheory.sig := .app "pair" [m23, m32] (by decide)
private def m34 : Value sourceTheory.sig := .app "pair" [m22, m33] (by decide)
private def m35 : Value sourceTheory.sig := .app "pair" [m21, m34] (by decide)
private def m36 : Value sourceTheory.sig := .app "pair" [m16, m35] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m20, m36] (by decide)
private def m38 : Value sourceTheory.sig := .app "pair" [m14, m37] (by decide)
private def m39 : Value sourceTheory.sig := .app "pair" [m13, m38] (by decide)
private def m40 : Value sourceTheory.sig := .app "pair" [m12, m39] (by decide)
private def m41 : Value sourceTheory.sig := .fresh 11
private def m42 : Value sourceTheory.sig := .fresh 0
private def m43 : Value sourceTheory.sig := .pub "relaykeyrequest"
private def m44 : Value sourceTheory.sig := .fresh 18
private def m45 : Value sourceTheory.sig := .fresh 19
private def m46 : Value sourceTheory.sig := .app "pair" [m16, m45] (by decide)
private def m47 : Value sourceTheory.sig := .app "pair" [m17, m46] (by decide)
private def m48 : Value sourceTheory.sig := .app "pair" [m12, m47] (by decide)
private def m49 : Value sourceTheory.sig := .app "pair" [m44, m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "pair" [m43, m49] (by decide)
private def m51 : Value sourceTheory.sig := .pub "ProseAuthenticateRequest"
private def m52 : Value sourceTheory.sig := .app "pair" [m41, m45] (by decide)
private def m53 : Value sourceTheory.sig := .app "pair" [m16, m52] (by decide)
private def m54 : Value sourceTheory.sig := .app "pair" [m17, m53] (by decide)
private def m55 : Value sourceTheory.sig := .app "pair" [m12, m54] (by decide)
private def m56 : Value sourceTheory.sig := .app "pair" [m51, m55] (by decide)
private def m57 : Value sourceTheory.sig := .fresh 22
private def m58 : Value sourceTheory.sig := .pub "ProseAuthenticateResponse"
private def m59 : Value sourceTheory.sig := .fresh 7
private def m60 : Value sourceTheory.sig := .fresh 21
private def m61 : Value sourceTheory.sig := .app "f3" [m59, m60] (by decide)
private def m62 : Value sourceTheory.sig := .app "f4" [m59, m60] (by decide)
private def m63 : Value sourceTheory.sig := .app "pair" [m61, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "pair" [m7, m11] (by decide)
private def m65 : Value sourceTheory.sig := .app "pair" [m60, m64] (by decide)
private def m66 : Value sourceTheory.sig := .app "KDF" [m63, m65] (by decide)
private def m67 : Value sourceTheory.sig := .fresh 23
private def m68 : Value sourceTheory.sig := .app "pair" [m16, m67] (by decide)
private def m69 : Value sourceTheory.sig := .app "pair" [m17, m68] (by decide)
private def m70 : Value sourceTheory.sig := .app "KDF" [m66, m69] (by decide)
private def m71 : Value sourceTheory.sig := .app "f5" [m59, m60] (by decide)
private def m72 : Value sourceTheory.sig := .app "union" [m3, m1] (by decide)
private def m73 : Value sourceTheory.sig := .app "xor" [m71, m72] (by decide)
private def m74 : Value sourceTheory.sig := .app "pair" [m72, m60] (by decide)
private def m75 : Value sourceTheory.sig := .app "f1" [m59, m74] (by decide)
private def m76 : Value sourceTheory.sig := .app "pair" [m73, m75] (by decide)
private def m77 : Value sourceTheory.sig := .pub "GPI_confidentiality"
private def m78 : Value sourceTheory.sig := .app "pair" [m7, m77] (by decide)
private def m79 : Value sourceTheory.sig := .app "pair" [m60, m78] (by decide)
private def m80 : Value sourceTheory.sig := .app "KDF" [m63, m79] (by decide)
private def m81 : Value sourceTheory.sig := .app "senc" [m57, m80] (by decide)
private def m82 : Value sourceTheory.sig := .pub "GPI_integrity"
private def m83 : Value sourceTheory.sig := .app "pair" [m7, m82] (by decide)
private def m84 : Value sourceTheory.sig := .app "pair" [m60, m83] (by decide)
private def m85 : Value sourceTheory.sig := .app "KDF" [m63, m84] (by decide)
private def m86 : Value sourceTheory.sig := .app "pair" [m76, m81] (by decide)
private def m87 : Value sourceTheory.sig := .app "pair" [m60, m86] (by decide)
private def m88 : Value sourceTheory.sig := .app "Int" [m85, m87] (by decide)
private def m89 : Value sourceTheory.sig := .app "pair" [m81, m88] (by decide)
private def m90 : Value sourceTheory.sig := .app "pair" [m76, m89] (by decide)
private def m91 : Value sourceTheory.sig := .app "pair" [m60, m90] (by decide)
private def m92 : Value sourceTheory.sig := .app "pair" [m57, m91] (by decide)
private def m93 : Value sourceTheory.sig := .app "pair" [m67, m92] (by decide)
private def m94 : Value sourceTheory.sig := .app "pair" [m70, m93] (by decide)
private def m95 : Value sourceTheory.sig := .app "pair" [m58, m94] (by decide)
private def m96 : Value sourceTheory.sig := .pub "relay_auth_request"
private def m97 : Value sourceTheory.sig := .app "pair" [m96, m94] (by decide)
private def m98 : Value sourceTheory.sig := .pub "DSMCommand"
private def m99 : Value sourceTheory.sig := .fresh 24
private def m100 : Value sourceTheory.sig := .app "KDF" [m70, m68] (by decide)
private def m101 : Value sourceTheory.sig := .pub "0x01"
private def m102 : Value sourceTheory.sig := .pub "integrity_algorithm"
private def m103 : Value sourceTheory.sig := .app "pair" [m101, m102] (by decide)
private def m104 : Value sourceTheory.sig := .app "KDF" [m100, m103] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m99, m91] (by decide)
private def m106 : Value sourceTheory.sig := .app "pair" [m21, m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "pair" [m67, m106] (by decide)
private def m108 : Value sourceTheory.sig := .app "pair" [m45, m107] (by decide)
private def m109 : Value sourceTheory.sig := .app "pair" [m14, m108] (by decide)
private def m110 : Value sourceTheory.sig := .app "pair" [m22, m109] (by decide)
private def m111 : Value sourceTheory.sig := .app "KDF" [m104, m110] (by decide)
private def m112 : Value sourceTheory.sig := .app "pair" [m91, m111] (by decide)
private def m113 : Value sourceTheory.sig := .app "pair" [m99, m112] (by decide)
private def m114 : Value sourceTheory.sig := .app "pair" [m21, m113] (by decide)
private def m115 : Value sourceTheory.sig := .app "pair" [m22, m114] (by decide)
private def m116 : Value sourceTheory.sig := .app "pair" [m67, m115] (by decide)
private def m117 : Value sourceTheory.sig := .app "pair" [m45, m116] (by decide)
private def m118 : Value sourceTheory.sig := .app "pair" [m14, m117] (by decide)
private def m119 : Value sourceTheory.sig := .app "pair" [m98, m118] (by decide)
private def m120 : Value sourceTheory.sig := .app "pair" [m22, m107] (by decide)
private def m121 : Value sourceTheory.sig := .app "KDF" [m0, m120] (by decide)
private def m122 : Value sourceTheory.sig := .app "pair" [m91, m121] (by decide)
private def m123 : Value sourceTheory.sig := .app "pair" [m99, m122] (by decide)
private def m124 : Value sourceTheory.sig := .app "pair" [m21, m123] (by decide)
private def m125 : Value sourceTheory.sig := .app "pair" [m22, m124] (by decide)
private def m126 : Value sourceTheory.sig := .app "pair" [m67, m125] (by decide)
private def m127 : Value sourceTheory.sig := .app "pair" [m98, m126] (by decide)
def m128 : Value sourceTheory.sig := .app "union" [m0, m2] (by decide)
private def m129 : Value sourceTheory.sig := .app "union" [m3, m128] (by decide)
private def m130 : Value sourceTheory.sig := .app "f5_star" [m59, m60] (by decide)
private def m131 : Value sourceTheory.sig := .app "xor" [m130, m129] (by decide)
private def m132 : Value sourceTheory.sig := .app "pair" [m129, m60] (by decide)
private def m133 : Value sourceTheory.sig := .app "f1_star" [m59, m132] (by decide)
private def m134 : Value sourceTheory.sig := .app "pair" [m131, m133] (by decide)
private def m135 : Value sourceTheory.sig := .app "pair" [m60, m134] (by decide)
private def m136 : Value sourceTheory.sig := .pub "0x00"
private def m137 : Value sourceTheory.sig := .pub "confidential_algorithm"
private def m138 : Value sourceTheory.sig := .app "pair" [m136, m137] (by decide)
private def m139 : Value sourceTheory.sig := .app "KDF" [m100, m138] (by decide)
private def m140 : Value sourceTheory.sig := .app "pair" [m99, m23] (by decide)
private def m141 : Value sourceTheory.sig := .pub "resync"
private def m142 : Value sourceTheory.sig := .app "pair" [m16, m135] (by decide)
private def m143 : Value sourceTheory.sig := .app "pair" [m17, m142] (by decide)
private def m144 : Value sourceTheory.sig := .app "pair" [m12, m143] (by decide)
private def m145 : Value sourceTheory.sig := .app "pair" [m11, m144] (by decide)
private def m146 : Value sourceTheory.sig := .app "pair" [m141, m145] (by decide)
private def m147 : Value sourceTheory.sig := .fresh 28
private def m148 : Value sourceTheory.sig := .app "pair" [m7, m147] (by decide)
private def m149 : Value sourceTheory.sig := .app "aenc" [m148, m6] (by decide)
private def m150 : Value sourceTheory.sig := .app "pair" [m149, m11] (by decide)
private def m151 : Value sourceTheory.sig := .fresh 30
private def m152 : Value sourceTheory.sig := .app "pair" [m151, m17] (by decide)
private def m153 : Value sourceTheory.sig := .app "KDF" [m15, m152] (by decide)
private def m154 : Value sourceTheory.sig := .app "xor" [m153, m17] (by decide)
private def m155 : Value sourceTheory.sig := .fresh 25
private def m156 : Value sourceTheory.sig := .fresh 26
private def m157 : Value sourceTheory.sig := .fresh 29
private def m158 : Value sourceTheory.sig := .app "pair" [m156, m157] (by decide)
private def m159 : Value sourceTheory.sig := .app "pair" [m155, m158] (by decide)
private def m160 : Value sourceTheory.sig := .app "pair" [m151, m159] (by decide)
private def m161 : Value sourceTheory.sig := .app "pair" [m154, m160] (by decide)
private def m162 : Value sourceTheory.sig := .app "pair" [m14, m161] (by decide)
private def m163 : Value sourceTheory.sig := .app "pair" [m13, m162] (by decide)
private def m164 : Value sourceTheory.sig := .app "pair" [m150, m163] (by decide)
private def m165 : Value sourceTheory.sig := .app "KDF" [m24, m164] (by decide)
private def m166 : Value sourceTheory.sig := .app "pair" [m157, m165] (by decide)
private def m167 : Value sourceTheory.sig := .app "pair" [m156, m166] (by decide)
private def m168 : Value sourceTheory.sig := .app "pair" [m155, m167] (by decide)
private def m169 : Value sourceTheory.sig := .app "pair" [m151, m168] (by decide)
private def m170 : Value sourceTheory.sig := .app "pair" [m154, m169] (by decide)
private def m171 : Value sourceTheory.sig := .app "pair" [m14, m170] (by decide)
private def m172 : Value sourceTheory.sig := .app "pair" [m13, m171] (by decide)
private def m173 : Value sourceTheory.sig := .app "pair" [m150, m172] (by decide)
private def m174 : Value sourceTheory.sig := .fresh 31
private def m175 : Value sourceTheory.sig := .fresh 32
private def m176 : Value sourceTheory.sig := .app "pair" [m151, m175] (by decide)
private def m177 : Value sourceTheory.sig := .app "pair" [m17, m176] (by decide)
private def m178 : Value sourceTheory.sig := .app "pair" [m150, m177] (by decide)
private def m179 : Value sourceTheory.sig := .app "pair" [m174, m178] (by decide)
private def m180 : Value sourceTheory.sig := .app "pair" [m43, m179] (by decide)
private def m181 : Value sourceTheory.sig := .app "pair" [m41, m175] (by decide)
private def m182 : Value sourceTheory.sig := .app "pair" [m151, m181] (by decide)
private def m183 : Value sourceTheory.sig := .app "pair" [m17, m182] (by decide)
private def m184 : Value sourceTheory.sig := .app "pair" [m150, m183] (by decide)
private def m185 : Value sourceTheory.sig := .app "pair" [m51, m184] (by decide)
private def m186 : Value sourceTheory.sig := .fresh 35
private def m187 : Value sourceTheory.sig := .fresh 34
private def m188 : Value sourceTheory.sig := .app "f3" [m59, m187] (by decide)
private def m189 : Value sourceTheory.sig := .app "f4" [m59, m187] (by decide)
private def m190 : Value sourceTheory.sig := .app "pair" [m188, m189] (by decide)
private def m191 : Value sourceTheory.sig := .app "pair" [m187, m64] (by decide)
private def m192 : Value sourceTheory.sig := .app "KDF" [m190, m191] (by decide)
private def m193 : Value sourceTheory.sig := .fresh 36
private def m194 : Value sourceTheory.sig := .app "pair" [m151, m193] (by decide)
private def m195 : Value sourceTheory.sig := .app "pair" [m17, m194] (by decide)
private def m196 : Value sourceTheory.sig := .app "KDF" [m192, m195] (by decide)
private def m197 : Value sourceTheory.sig := .app "f5" [m59, m187] (by decide)
private def m198 : Value sourceTheory.sig := .app "union" [m0, m128] (by decide)
private def m199 : Value sourceTheory.sig := .app "union" [m3, m198] (by decide)
private def m200 : Value sourceTheory.sig := .app "xor" [m197, m199] (by decide)
private def m201 : Value sourceTheory.sig := .app "pair" [m199, m187] (by decide)
private def m202 : Value sourceTheory.sig := .app "f1" [m59, m201] (by decide)
private def m203 : Value sourceTheory.sig := .app "pair" [m200, m202] (by decide)
private def m204 : Value sourceTheory.sig := .app "pair" [m187, m78] (by decide)
private def m205 : Value sourceTheory.sig := .app "KDF" [m190, m204] (by decide)
private def m206 : Value sourceTheory.sig := .app "senc" [m186, m205] (by decide)
private def m207 : Value sourceTheory.sig := .app "pair" [m187, m83] (by decide)
private def m208 : Value sourceTheory.sig := .app "KDF" [m190, m207] (by decide)
private def m209 : Value sourceTheory.sig := .app "pair" [m203, m206] (by decide)
private def m210 : Value sourceTheory.sig := .app "pair" [m187, m209] (by decide)
private def m211 : Value sourceTheory.sig := .app "Int" [m208, m210] (by decide)
private def m212 : Value sourceTheory.sig := .app "pair" [m206, m211] (by decide)
private def m213 : Value sourceTheory.sig := .app "pair" [m203, m212] (by decide)
private def m214 : Value sourceTheory.sig := .app "pair" [m187, m213] (by decide)
private def m215 : Value sourceTheory.sig := .app "pair" [m186, m214] (by decide)
private def m216 : Value sourceTheory.sig := .app "pair" [m193, m215] (by decide)
private def m217 : Value sourceTheory.sig := .app "pair" [m196, m216] (by decide)
private def m218 : Value sourceTheory.sig := .app "pair" [m58, m217] (by decide)
private def m219 : Value sourceTheory.sig := .app "pair" [m96, m217] (by decide)
private def m220 : Value sourceTheory.sig := .fresh 37
private def m221 : Value sourceTheory.sig := .app "KDF" [m196, m194] (by decide)
private def m222 : Value sourceTheory.sig := .app "KDF" [m221, m103] (by decide)
private def m223 : Value sourceTheory.sig := .app "pair" [m220, m214] (by decide)
private def m224 : Value sourceTheory.sig := .app "pair" [m155, m223] (by decide)
private def m225 : Value sourceTheory.sig := .app "pair" [m193, m224] (by decide)
private def m226 : Value sourceTheory.sig := .app "pair" [m175, m225] (by decide)
private def m227 : Value sourceTheory.sig := .app "pair" [m14, m226] (by decide)
private def m228 : Value sourceTheory.sig := .app "pair" [m156, m227] (by decide)
private def m229 : Value sourceTheory.sig := .app "KDF" [m222, m228] (by decide)
private def m230 : Value sourceTheory.sig := .app "pair" [m214, m229] (by decide)
private def m231 : Value sourceTheory.sig := .app "pair" [m220, m230] (by decide)
private def m232 : Value sourceTheory.sig := .app "pair" [m155, m231] (by decide)
private def m233 : Value sourceTheory.sig := .app "pair" [m156, m232] (by decide)
private def m234 : Value sourceTheory.sig := .app "pair" [m193, m233] (by decide)
private def m235 : Value sourceTheory.sig := .app "pair" [m175, m234] (by decide)
private def m236 : Value sourceTheory.sig := .app "pair" [m14, m235] (by decide)
private def m237 : Value sourceTheory.sig := .app "pair" [m98, m236] (by decide)
private def m238 : Value sourceTheory.sig := .pub "DSMComplete"
private def m239 : Value sourceTheory.sig := .app "pair" [m220, m157] (by decide)
private def m240 : Value sourceTheory.sig := .fresh 27
private def m241 : Value sourceTheory.sig := .app "pair" [m240, m239] (by decide)
private def m242 : Value sourceTheory.sig := .app "Int" [m222, m241] (by decide)
private def m243 : Value sourceTheory.sig := .app "pair" [m240, m242] (by decide)
private def m244 : Value sourceTheory.sig := .app "KDF" [m221, m138] (by decide)
private def m245 : Value sourceTheory.sig := .app "senc" [m243, m244] (by decide)
private def m246 : Value sourceTheory.sig := .app "pair" [m239, m245] (by decide)
private def m247 : Value sourceTheory.sig := .app "pair" [m238, m246] (by decide)
private def m248 : Value sourceTheory.sig := .pub "ProSe_access_success"
private def m249 : Value sourceTheory.sig := .pub "DCA"
private def m250 : Value sourceTheory.sig := .app "pair" [m14, m239] (by decide)
private def m251 : Value sourceTheory.sig := .app "Int" [m222, m250] (by decide)
private def m252 : Value sourceTheory.sig := .app "pair" [m14, m251] (by decide)
private def m253 : Value sourceTheory.sig := .app "senc" [m252, m244] (by decide)
private def m254 : Value sourceTheory.sig := .app "pair" [m239, m253] (by decide)
private def m255 : Value sourceTheory.sig := .app "pair" [m249, m254] (by decide)
private def m256 : Value sourceTheory.sig := .app "union" [m1, m1] (by decide)

def rep : Representatives sourceTheory.sig.equations :=
  (GroundAC.extend (GroundAC.extend (RootReducer.pairing (by decide +kernel) (by decide +kernel))
    "union" (by decide +kernel) (by decide +kernel) 24 GroundAC.ordered)
    "xor" (by decide +kernel) (by decide +kernel) 24 GroundAC.ordered).representatives

def fullRun : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    -- init_PKMF_relay
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
      fresh := [("idPKMF", 0)] },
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
      fresh := [("User_info_relay", 10), ("idPKMF", 0), ("supi_relay", 11)] },
    publicName sourceTheory "1",
    construct sourceTheory "union" [m0, m0] (by decide +kernel),
    construct sourceTheory "union" [m0, m1] (by decide +kernel),
    send sourceTheory m2,
    -- ue_sqn_increase
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
      fresh := [("idHN", 2), ("sqn_root", 8), ("supi", 6)],
      messages := [("Sqn", m4), ("count", m0), ("m", m2)] },
    fresh sourceTheory 12,
    fresh sourceTheory 13,
    fresh sourceTheory 14,
    fresh sourceTheory 15,
    fresh sourceTheory 16,
    fresh sourceTheory 17,
    -- ue_send_DCR_step1
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
      fresh := [("CP_Se_Po", 13), ("DUCK", 4), ("DUIK", 5), ("MSB_KsessID", 16), ("Nonce1", 17), ("R", 15), ("RSC", 3), ("SeCap", 12), ("UP_Se_Po", 14), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("idPKMF", 0), ("k", 7), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("pk_HN", m6)] },
    fresh sourceTheory 18,
    fresh sourceTheory 19,
    observe sourceTheory m40,
    send sourceTheory m40,
    -- relay_send_relaykeyrequest_step2
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
      fresh := [("CP_Se_Po", 13), ("DUCK", 4), ("DUIK", 5), ("MSB_KsessID", 16), ("PLMNID", 19), ("R", 15), ("RSC", 3), ("SeCap", 12), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("idPKMF", 0), ("supi", 6), ("supi_relay", 11), ("transactionid", 18)],
      messages := [("Nonce1", m16), ("pk_HN", m6)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m41), ("B", m42), ("m", m50)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m41), ("B", m42), ("m", m50)] },
    fresh sourceTheory 20,
    -- PKMF_receive_relaykeyrequest_step3
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
      fresh := [("PLMNID", 19), ("R", 15), ("User_info_relay", 10), ("cid", 20), ("idPKMF", 0), ("supi", 6)],
      messages := [("Nonce1", m16), ("RSC", m17), ("idHN", m11), ("pk_HN", m6), ("supi_relay", m41), ("transactionid", m44)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 20)],
      messages := [("A", m42), ("B", m11), ("m", m56)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 20)],
      messages := [("A", m42), ("B", m11), ("m", m56)] },
    fresh sourceTheory 21,
    fresh sourceTheory 22,
    fresh sourceTheory 23,
    send sourceTheory m0,
    -- HN_receive_Nausf_UE_PAR_step4
    GroundBindings.protocolStep sourceTheory 21 (by decide) {
      fresh := [("Nonce2", 23), ("PLMNID", 19), ("R", 15), ("RAND", 21), ("RSC", 3), ("User_info_relay", 10), ("User_info_remote", 9), ("cid", 20), ("idHN", 2), ("k", 7), ("sk_HN", 1), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("Nonce1", m16), ("SqnHN", m4), ("UP_PRUKID", m57), ("count", m0), ("idPKMF", m42)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 20)],
      messages := [("A", m11), ("B", m42), ("m", m95)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 20)],
      messages := [("A", m11), ("B", m42), ("m", m95)] },
    -- PKMF_receive_Nausf_UE_PAResponse_step5
    GroundBindings.protocolStep sourceTheory 22 (by decide) {
      fresh := [("Nonce2", 23), ("PLMNID", 19), ("cid", 20), ("idPKMF", 0), ("supi", 6)],
      messages := [("AUTN", m76), ("GPI_MAC", m88), ("K_NRp", m70), ("Nonce1", m16), ("P_TID", m81), ("RAND", m60), ("RSC", m17), ("UP_PRUKID", m57), ("User_info_relay", m14), ("idHN", m11), ("suci", m12), ("supi_relay", m41), ("transactionid", m44)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m42), ("B", m41), ("m", m97)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m42), ("B", m41), ("m", m97)] },
    fresh sourceTheory 24,
    -- relay_receive_relay_auth_request_step6
    GroundBindings.protocolStep sourceTheory 23 (by decide) {
      fresh := [("CP_Se_Po", 13), ("LSB_KsessID", 24), ("MSB_KsessID", 16), ("Nonce2", 23), ("PLMNID", 19), ("RSC", 3), ("SeCap", 12), ("User_info_relay", 10), ("idPKMF", 0), ("supi", 6), ("supi_relay", 11), ("transactionid", 18)],
      messages := [("AUTN", m76), ("GPI_MAC", m88), ("K_NRp", m70), ("Nonce1", m16), ("P_TID", m81), ("RAND", m60), ("UP_PRUKID", m57), ("idHN", m11), ("suci", m12)] },
    publicName sourceTheory "DSMCommand",
    observe sourceTheory m119,
    construct sourceTheory "snd" [m119] (by decide +kernel),
    construct sourceTheory "snd" [m118] (by decide +kernel),
    construct sourceTheory "snd" [m117] (by decide +kernel),
    construct sourceTheory "fst" [m116] (by decide +kernel),
    construct sourceTheory "snd" [m40] (by decide +kernel),
    construct sourceTheory "snd" [m39] (by decide +kernel),
    construct sourceTheory "snd" [m38] (by decide +kernel),
    construct sourceTheory "snd" [m37] (by decide +kernel),
    construct sourceTheory "snd" [m36] (by decide +kernel),
    construct sourceTheory "snd" [m35] (by decide +kernel),
    construct sourceTheory "fst" [m34] (by decide +kernel),
    construct sourceTheory "fst" [m35] (by decide +kernel),
    construct sourceTheory "snd" [m116] (by decide +kernel),
    construct sourceTheory "snd" [m115] (by decide +kernel),
    construct sourceTheory "snd" [m114] (by decide +kernel),
    construct sourceTheory "fst" [m113] (by decide +kernel),
    construct sourceTheory "snd" [m113] (by decide +kernel),
    construct sourceTheory "fst" [m112] (by decide +kernel),
    construct sourceTheory "pair" [m99, m91] (by decide +kernel),
    construct sourceTheory "pair" [m21, m105] (by decide +kernel),
    construct sourceTheory "pair" [m67, m106] (by decide +kernel),
    construct sourceTheory "pair" [m22, m107] (by decide +kernel),
    construct sourceTheory "KDF" [m0, m120] (by decide +kernel),
    construct sourceTheory "pair" [m91, m121] (by decide +kernel),
    construct sourceTheory "pair" [m99, m122] (by decide +kernel),
    construct sourceTheory "pair" [m21, m123] (by decide +kernel),
    construct sourceTheory "pair" [m22, m124] (by decide +kernel),
    construct sourceTheory "pair" [m67, m125] (by decide +kernel),
    construct sourceTheory "pair" [m98, m126] (by decide +kernel),
    send sourceTheory m127,
    construct sourceTheory "union" [m0, m1] (by decide +kernel),
    construct sourceTheory "union" [m0, m2] (by decide +kernel),
    send sourceTheory m128,
    -- ue_Direct_Security_Mode_Failure_step7b
    GroundBindings.protocolStep sourceTheory 29 (by decide) {
      fresh := [("CP_Se_Po", 13), ("DUCK", 4), ("DUIK", 5), ("LSB_KsessID", 24), ("MSB_KsessID", 16), ("Nonce1", 17), ("Nonce2", 23), ("RSC", 3), ("SeCap", 12), ("UP_Se_Po", 14), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("k", 7), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("K_relay_int", m0), ("RAND", m60), ("SqnHN", m72), ("SqnUE", m129), ("UP_PRUKID", m57), ("count", m128)] },
    observe sourceTheory m135,
    send sourceTheory m135,
    -- relay_receive_syncFailure_authResp_step8b
    GroundBindings.protocolStep sourceTheory 30 (by decide) {
      fresh := [("CP_Se_Po", 13), ("MSB_KsessID", 16), ("Nonce2", 23), ("PLMNID", 19), ("SeCap", 12), ("User_info_relay", 10), ("idPKMF", 0), ("supi", 6), ("supi_relay", 11), ("transactionid", 18)],
      messages := [("AUTS", m134), ("K_NRp", m70), ("K_relay_enc", m139), ("K_relay_int", m104), ("K_relay_sess", m100), ("KsessID", m140), ("Nonce1", m16), ("RAND", m60), ("RSC", m17), ("UP_PRUKID", m57), ("idHN", m11), ("suci", m12)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m41), ("B", m42), ("m", m146)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 18)],
      messages := [("A", m41), ("B", m42), ("m", m146)] },
    -- PKMF_receive_syncFailure_send_authSync_step9b
    GroundBindings.protocolStep sourceTheory 31 (by decide) {
      fresh := [("PLMNID", 19), ("cid", 20), ("idPKMF", 0), ("supi", 6)],
      messages := [("AUTS", m134), ("Nonce1", m16), ("RAND", m60), ("RSC", m17), ("User_info_relay", m14), ("idHN", m11), ("suci", m12), ("supi_relay", m41), ("transactionid", m44)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 20)],
      messages := [("A", m42), ("B", m11), ("m", m146)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 20)],
      messages := [("A", m42), ("B", m11), ("m", m146)] },
    send sourceTheory m128,
    -- HN_receive_authSync_step10b
    GroundBindings.protocolStep sourceTheory 32 (by decide) {
      fresh := [("PLMNID", 19), ("RAND", 21), ("RSC", 3), ("User_info_relay", 10), ("cid", 20), ("idHN", 2), ("k", 7), ("sk_HN", 1), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("Nonce1", m16), ("SqnHN", m72), ("SqnNext", m72), ("UP_PRUK", m66), ("UP_PRUKID", m57), ("count", m1), ("dif", m1), ("idPKMF", m42), ("suci", m12)] },
    fresh sourceTheory 25,
    fresh sourceTheory 26,
    fresh sourceTheory 27,
    fresh sourceTheory 28,
    fresh sourceTheory 29,
    fresh sourceTheory 30,
    -- ue_send_DCR_step1
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
      fresh := [("CP_Se_Po", 26), ("DUCK", 4), ("DUIK", 5), ("MSB_KsessID", 29), ("Nonce1", 30), ("R", 28), ("RSC", 3), ("SeCap", 25), ("UP_Se_Po", 27), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("idPKMF", 0), ("k", 7), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("pk_HN", m6)] },
    fresh sourceTheory 31,
    fresh sourceTheory 32,
    observe sourceTheory m173,
    send sourceTheory m173,
    -- relay_send_relaykeyrequest_step2
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
      fresh := [("CP_Se_Po", 26), ("DUCK", 4), ("DUIK", 5), ("MSB_KsessID", 29), ("PLMNID", 32), ("R", 28), ("RSC", 3), ("SeCap", 25), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("idPKMF", 0), ("supi", 6), ("supi_relay", 11), ("transactionid", 31)],
      messages := [("Nonce1", m151), ("pk_HN", m6)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 31)],
      messages := [("A", m41), ("B", m42), ("m", m180)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 31)],
      messages := [("A", m41), ("B", m42), ("m", m180)] },
    fresh sourceTheory 33,
    -- PKMF_receive_relaykeyrequest_step3
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
      fresh := [("PLMNID", 32), ("R", 28), ("User_info_relay", 10), ("cid", 33), ("idPKMF", 0), ("supi", 6)],
      messages := [("Nonce1", m151), ("RSC", m17), ("idHN", m11), ("pk_HN", m6), ("supi_relay", m41), ("transactionid", m174)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 33)],
      messages := [("A", m42), ("B", m11), ("m", m185)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 33)],
      messages := [("A", m42), ("B", m11), ("m", m185)] },
    fresh sourceTheory 34,
    fresh sourceTheory 35,
    fresh sourceTheory 36,
    send sourceTheory m128,
    -- HN_receive_Nausf_UE_PAR_step4
    GroundBindings.protocolStep sourceTheory 21 (by decide) {
      fresh := [("Nonce2", 36), ("PLMNID", 32), ("R", 28), ("RAND", 34), ("RSC", 3), ("User_info_relay", 10), ("User_info_remote", 9), ("cid", 33), ("idHN", 2), ("k", 7), ("sk_HN", 1), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("Nonce1", m151), ("SqnHN", m129), ("UP_PRUKID", m186), ("count", m128), ("idPKMF", m42)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 33)],
      messages := [("A", m11), ("B", m42), ("m", m218)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 33)],
      messages := [("A", m11), ("B", m42), ("m", m218)] },
    -- PKMF_receive_Nausf_UE_PAResponse_step5
    GroundBindings.protocolStep sourceTheory 22 (by decide) {
      fresh := [("Nonce2", 36), ("PLMNID", 32), ("cid", 33), ("idPKMF", 0), ("supi", 6)],
      messages := [("AUTN", m203), ("GPI_MAC", m211), ("K_NRp", m196), ("Nonce1", m151), ("P_TID", m206), ("RAND", m187), ("RSC", m17), ("UP_PRUKID", m186), ("User_info_relay", m14), ("idHN", m11), ("suci", m150), ("supi_relay", m41), ("transactionid", m174)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 31)],
      messages := [("A", m42), ("B", m41), ("m", m219)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 31)],
      messages := [("A", m42), ("B", m41), ("m", m219)] },
    fresh sourceTheory 37,
    -- relay_receive_relay_auth_request_step6
    GroundBindings.protocolStep sourceTheory 23 (by decide) {
      fresh := [("CP_Se_Po", 26), ("LSB_KsessID", 37), ("MSB_KsessID", 29), ("Nonce2", 36), ("PLMNID", 32), ("RSC", 3), ("SeCap", 25), ("User_info_relay", 10), ("idPKMF", 0), ("supi", 6), ("supi_relay", 11), ("transactionid", 31)],
      messages := [("AUTN", m203), ("GPI_MAC", m211), ("K_NRp", m196), ("Nonce1", m151), ("P_TID", m206), ("RAND", m187), ("UP_PRUKID", m186), ("idHN", m11), ("suci", m150)] },
    observe sourceTheory m237,
    send sourceTheory m237,
    -- ue_receive_DSMCommand_step7a
    GroundBindings.protocolStep sourceTheory 24 (by decide) {
      fresh := [("CP_Se_Po", 26), ("DUCK", 4), ("DUIK", 5), ("LSB_KsessID", 37), ("MSB_KsessID", 29), ("Nonce2", 36), ("PLMNID", 32), ("RSC", 3), ("SeCap", 25), ("UP_Se_Po", 27), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("k", 7), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("Nonce1", m151), ("RAND", m187), ("SqnUE", m129), ("UP_PRUKID", m186), ("count", m128), ("dif", m0), ("idPKMF", m42)] },
    observe sourceTheory m247,
    send sourceTheory m247,
    -- relay_receive_DSMComplete_step8a
    GroundBindings.protocolStep sourceTheory 25 (by decide) {
      fresh := [("CP_Se_Po", 26), ("MSB_KsessID", 29), ("Nonce2", 36), ("PLMNID", 32), ("RSC", 3), ("SeCap", 25), ("UP_Se_Po", 27), ("User_info_relay", 10), ("idPKMF", 0), ("supi", 6), ("supi_relay", 11), ("transactionid", 31)],
      messages := [("K_NRp", m196), ("K_relay_enc", m244), ("K_relay_int", m222), ("K_relay_sess", m221), ("KsessID", m239), ("Nonce1", m151), ("RAND", m187), ("UP_PRUKID", m186), ("idHN", m11), ("suci", m150)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 31)],
      messages := [("A", m41), ("B", m42), ("m", m248)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 31)],
      messages := [("A", m41), ("B", m42), ("m", m248)] },
    observe sourceTheory m255,
    send sourceTheory m255,
    -- ue_receive_DCA_step9
    GroundBindings.protocolStep sourceTheory 26 (by decide) {
      fresh := [("CP_Se_Po", 26), ("DUCK", 4), ("DUIK", 5), ("MSB_KsessID", 29), ("Nonce1", 30), ("Nonce2", 36), ("PLMNID", 32), ("RSC", 3), ("SeCap", 25), ("UP_Se_Po", 27), ("User_info_relay", 10), ("User_info_remote", 9), ("idHN", 2), ("k", 7), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("K_NRp", m196), ("K_relay_enc", m244), ("K_relay_int", m222), ("K_relay_sess", m221), ("KsessID", m239), ("UP_PRUK", m192), ("UP_PRUKID", m186), ("idPKMF", m42)] },
    -- PKMF_receive_access_success_step10
    GroundBindings.protocolStep sourceTheory 27 (by decide) {
      fresh := [("PLMNID", 32), ("cid", 33), ("idPKMF", 0), ("supi", 6)],
      messages := [("Nonce1", m151), ("RAND", m187), ("RSC", m17), ("User_info_relay", m14), ("idHN", m11), ("suci", m150), ("supi_relay", m41), ("transactionid", m174)] },
    -- send_secure
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      fresh := [("cid", 33)],
      messages := [("A", m42), ("B", m11), ("m", m248)] },
    -- receive_secure
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      fresh := [("cid", 33)],
      messages := [("A", m42), ("B", m11), ("m", m248)] },
    -- HN_receive_access__success_step11
    GroundBindings.protocolStep sourceTheory 28 (by decide) {
      fresh := [("PLMNID", 32), ("RAND", 34), ("RSC", 3), ("User_info_relay", 10), ("cid", 33), ("idHN", 2), ("k", 7), ("sk_HN", 1), ("sqn_root", 8), ("supi", 6), ("supi_relay", 11)],
      messages := [("Nonce1", m151), ("SqnNext", m199), ("UP_PRUK", m192), ("UP_PRUKID", m186), ("idPKMF", m42), ("suci", m150)] } ]

private theorem signatureOK : TamarinDyLean.SigOK sourceTheory.sig :=
  TamarinDyLean.SigOK.of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

private theorem traceOfRun (rep : Representatives sourceTheory.sig.equations) (steps : List (Application sourceTheory))
    (run : executableWith rep [] steps = true) (distinct : freshCheck steps) :
    IsTrace sourceTheory.sig sourceTheory.protocolAndDeductionRules (actionsTrace steps) :=
  isTraceWith_distinctFresh run distinct (TamarinDyLean.fresh_cls_inj signatureOK)

namespace First

abbrev witness := (fullRun.take 98)

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

theorem possibilities_CreateRelay {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CreateRelay" xs q) :
    (q = 17 ∧ xs = [cls m41.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(17, [m41.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Greater_Or_Equal_Than {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Greater_Or_Equal_Than" xs q) :
    (q = 88 ∧ xs = [cls m129.term, cls m72.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(88, [m129.term, m72.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_HN_Resync_End {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "HN_Resync_End" xs q) :
    (q = 98 ∧ xs = [cls m256.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(98, [m256.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_HomeNet {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "HomeNet" xs q) :
    (q = 5 ∧ xs = [cls m11.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(5, [m11.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_PKMF_relay {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "PKMF_relay" xs q) :
    (q = 2 ∧ xs = [cls m42.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(2, [m42.term])] at hr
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

theorem possibilities_Start_HN_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_HN_Session" xs q) :
    (q = 45 ∧ xs = [cls m11.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(45, [m11.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Start_PKMF_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_PKMF_Session" xs q) :
    (q = 38 ∧ xs = [cls m42.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(38, [m42.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Start_UE_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_UE_Session" xs q) :
    (q = 29 ∧ xs = [cls m7.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(29, [m7.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Start_relay_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_relay_Session" xs q) :
    (q = 34 ∧ xs = [cls m41.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(34, [m41.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Subscribe {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Subscribe" xs q) :
    (q = 14 ∧ xs = [cls m7.term, cls m11.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(14, [m7.term, m11.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem law_subscribe_once : Models sourceTheory.sig (actionsTrace witness) UP_5G_Prose_authentication_protocol.subscribe_once.deep := by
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

private theorem law_greater_or_equal_than : Models sourceTheory.sig (actionsTrace witness) UP_5G_Prose_authentication_protocol.greater_or_equal_than.deep := by
  intro θ _ a _ b _ t seen
  obtain ⟨_,fields⟩ := possibilities_Greater_Or_Equal_Than seen
  change [cls a,cls b] = [cls m129.term,cls m72.term] at fields
  simp only [List.cons.injEq,and_true] at fields
  rintro ⟨z,_,eq⟩
  have unionEq := Msg.cls_eq_iff.mpr eq
  change cls (.app "union" [a,z]) = cls b at unionEq
  have same : cls (.app "union" [m129.term,z]) = cls m72.term :=
    (Msg.cls_eq_iff.mpr (EqE.cong "union" [] [z] (Msg.cls_eq_iff.mp fields.1))).symm.trans (unionEq.trans fields.2)
  have lhs := TamarinDyLean.GroundBag.cardinality signatureOK rfl rfl
    (show TamarinDyLean.GroundBag m129.term 5 from (.join (.fresh _) (.join (.pub _) (.join (.pub _) (.join (.pub _) (.pub _))))))
  have rhs := TamarinDyLean.GroundBag.cardinality signatureOK rfl rfl
    (show TamarinDyLean.GroundBag m72.term 3 from (.join (.fresh _) (.join (.pub _) (.pub _))))
  exact TamarinDyLean.cls_union_ne_smaller signatureOK rfl rfl m129.term m72.term z
    (by rw [lhs.1]; decide) (by rw [lhs.1,rhs.1]; decide) same

theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨traceOfRun rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [UP_5G_Prose_authentication_protocol.subscribe_once.deep, UP_5G_Prose_authentication_protocol.greater_or_equal_than.deep] at hr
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
    (q = 17 ∧ xs = [cls m41.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(17, [m41.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Greater_Or_Equal_Than {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Greater_Or_Equal_Than" xs q) :
    (q = 88 ∧ xs = [cls m129.term, cls m72.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(88, [m129.term, m72.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_HN_End {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "HN_End" xs q) :
    (q = 143 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(143, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_HN_Resync_End {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "HN_Resync_End" xs q) :
    (q = 98 ∧ xs = [cls m256.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(98, [m256.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_HomeNet {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "HomeNet" xs q) :
    (q = 5 ∧ xs = [cls m11.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(5, [m11.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_PKMF_relay {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "PKMF_relay" xs q) :
    (q = 2 ∧ xs = [cls m42.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(2, [m42.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Remote_EndConf {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Remote_EndConf" xs q) :
    (q = 139 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(139, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

theorem possibilities_Sqn_Create {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Sqn_Create" xs q) :
    (q = 14 ∧ xs = [cls m7.term, cls m11.term, cls m3.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(14, [m7.term, m11.term, m3.term])] at hr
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

theorem possibilities_Start_HN_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_HN_Session" xs q) :
    (q = 45 ∧ xs = [cls m11.term]) ∨
    (q = 121 ∧ xs = [cls m11.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(45, [m11.term]), (121, [m11.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

theorem possibilities_Start_PKMF_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_PKMF_Session" xs q) :
    (q = 38 ∧ xs = [cls m42.term]) ∨
    (q = 114 ∧ xs = [cls m42.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(38, [m42.term]), (114, [m42.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

theorem possibilities_Start_UE_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_UE_Session" xs q) :
    (q = 29 ∧ xs = [cls m7.term]) ∨
    (q = 105 ∧ xs = [cls m7.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(29, [m7.term]), (105, [m7.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

theorem possibilities_Start_relay_Session {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_relay_Session" xs q) :
    (q = 34 ∧ xs = [cls m41.term]) ∨
    (q = 110 ∧ xs = [cls m41.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(34, [m41.term]), (110, [m41.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

theorem possibilities_Subscribe {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Subscribe" xs q) :
    (q = 14 ∧ xs = [cls m7.term, cls m11.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(14, [m7.term, m11.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem law_subscribe_once : Models sourceTheory.sig (actionsTrace witness) UP_5G_Prose_authentication_protocol.subscribe_once.deep := by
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

private theorem law_greater_or_equal_than : Models sourceTheory.sig (actionsTrace witness) UP_5G_Prose_authentication_protocol.greater_or_equal_than.deep := by
  intro θ _ a _ b _ t seen
  obtain ⟨_,fields⟩ := possibilities_Greater_Or_Equal_Than seen
  change [cls a,cls b] = [cls m129.term,cls m72.term] at fields
  simp only [List.cons.injEq,and_true] at fields
  rintro ⟨z,_,eq⟩
  have unionEq := Msg.cls_eq_iff.mpr eq
  change cls (.app "union" [a,z]) = cls b at unionEq
  have same : cls (.app "union" [m129.term,z]) = cls m72.term :=
    (Msg.cls_eq_iff.mpr (EqE.cong "union" [] [z] (Msg.cls_eq_iff.mp fields.1))).symm.trans (unionEq.trans fields.2)
  have lhs := TamarinDyLean.GroundBag.cardinality signatureOK rfl rfl
    (show TamarinDyLean.GroundBag m129.term 5 from (.join (.fresh _) (.join (.pub _) (.join (.pub _) (.join (.pub _) (.pub _))))))
  have rhs := TamarinDyLean.GroundBag.cardinality signatureOK rfl rfl
    (show TamarinDyLean.GroundBag m72.term 3 from (.join (.fresh _) (.join (.pub _) (.pub _))))
  exact TamarinDyLean.cls_union_ne_smaller signatureOK rfl rfl m129.term m72.term z
    (by rw [lhs.1]; decide) (by rw [lhs.1,rhs.1]; decide) same

theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨traceOfRun rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [UP_5G_Prose_authentication_protocol.subscribe_once.deep, UP_5G_Prose_authentication_protocol.greater_or_equal_than.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact law_subscribe_once
  · exact law_greater_or_equal_than

end Both

end UP_5G_Prose_authentication_protocol.RecoveryRun
