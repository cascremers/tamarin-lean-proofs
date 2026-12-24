import TamarinDyLean.ProtocolProofs.GroundSingle
import TamarinDyLean.ProtocolProofs.GroundDH
import External.ikev2_rfc8784_psk.IKEv2_PSK_main.Trace
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace IKEv2PSK_main.Initial_child_non_injective_agreement_R_counterexample
open Tamarin.Semantics GroundExecution
open IKEv2PSK_main

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private abbrev sourceTheory := IKEv2PSK_main.deep

private def m0 : Value sourceTheory.sig := .pub "?spiI"
private def m1 : Value sourceTheory.sig := .fresh 12
private def m2 : Value sourceTheory.sig := .fresh 2
private def m3 : Value sourceTheory.sig := .fresh 25
private def m4 : Value sourceTheory.sig := .pub "IKE_SA_INIT"
private def m5 : Value sourceTheory.sig := .pub "msg1"
private def m6 : Value sourceTheory.sig := .pub "flag_i"
private def m7 : Value sourceTheory.sig := .pub "g"
private def m8 : Value sourceTheory.sig := .fresh 26
private def m9 : Value sourceTheory.sig := .app "exp" [m7, m8] (by decide)
private def m10 : Value sourceTheory.sig := .fresh 24
private def m11 : Value sourceTheory.sig := .pub "USE_PPK"
private def m12 : Value sourceTheory.sig := .app "pair" [m10, m11] (by decide)
private def m13 : Value sourceTheory.sig := .app "pair" [m9, m12] (by decide)
private def m14 : Value sourceTheory.sig := .app "pair" [m6, m13] (by decide)
private def m15 : Value sourceTheory.sig := .app "pair" [m5, m14] (by decide)
private def m16 : Value sourceTheory.sig := .app "pair" [m4, m15] (by decide)
private def m17 : Value sourceTheory.sig := .app "pair" [m3, m16] (by decide)
private def m18 : Value sourceTheory.sig := .fresh 35
private def m19 : Value sourceTheory.sig := .fresh 34
private def m20 : Value sourceTheory.sig := .pub "flag_r"
private def m21 : Value sourceTheory.sig := .app "exp" [m7, m18] (by decide)
private def m22 : Value sourceTheory.sig := .fresh 33
private def m23 : Value sourceTheory.sig := .app "pair" [m22, m11] (by decide)
private def m24 : Value sourceTheory.sig := .app "pair" [m21, m23] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m20, m24] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m5, m25] (by decide)
private def m27 : Value sourceTheory.sig := .app "pair" [m4, m26] (by decide)
private def m28 : Value sourceTheory.sig := .app "pair" [m19, m27] (by decide)
private def m29 : Value sourceTheory.sig := .app "pair" [m3, m28] (by decide)
private def m30 : Value sourceTheory.sig := .fresh 20
private def m31 : Value sourceTheory.sig := .fresh 19
private def m32 : Value sourceTheory.sig := .fresh 15
private def m33 : Value sourceTheory.sig := .fresh 61
private def m34 : Value sourceTheory.sig := .fresh 7
private def m35 : Value sourceTheory.sig := .fresh 6
private def m36 : Value sourceTheory.sig := .app "exp" [m7, m34] (by decide)
private def m37 : Value sourceTheory.sig := .fresh 5
private def m38 : Value sourceTheory.sig := .app "pair" [m37, m11] (by decide)
private def m39 : Value sourceTheory.sig := .app "pair" [m36, m38] (by decide)
private def m40 : Value sourceTheory.sig := .app "pair" [m6, m39] (by decide)
private def m41 : Value sourceTheory.sig := .app "pair" [m5, m40] (by decide)
private def m42 : Value sourceTheory.sig := .app "pair" [m4, m41] (by decide)
private def m43 : Value sourceTheory.sig := .app "pair" [m35, m42] (by decide)
private def m44 : Value sourceTheory.sig := .pub "?z"
private def m45 : Value sourceTheory.sig := .app "inv" [m34] (by decide)
private def m46 : Value sourceTheory.sig := .pub "?n_resp.1"
private def m47 : Value sourceTheory.sig := .app "exp" [m44, m45] (by decide)
private def m48 : Value sourceTheory.sig := .app "pair" [m46, m11] (by decide)
private def m49 : Value sourceTheory.sig := .app "pair" [m47, m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "pair" [m20, m49] (by decide)
private def m51 : Value sourceTheory.sig := .app "pair" [m5, m50] (by decide)
private def m52 : Value sourceTheory.sig := .pub "?SPI_resp.1"
private def m53 : Value sourceTheory.sig := .app "pair" [m4, m51] (by decide)
private def m54 : Value sourceTheory.sig := .app "pair" [m52, m53] (by decide)
private def m55 : Value sourceTheory.sig := .app "pair" [m35, m54] (by decide)
private def m56 : Value sourceTheory.sig := .fresh 50
private def m57 : Value sourceTheory.sig := .fresh 51
private def m58 : Value sourceTheory.sig := .app "exp" [m7, m57] (by decide)
private def m59 : Value sourceTheory.sig := .fresh 49
private def m60 : Value sourceTheory.sig := .app "pair" [m59, m11] (by decide)
private def m61 : Value sourceTheory.sig := .app "pair" [m58, m60] (by decide)
private def m62 : Value sourceTheory.sig := .app "pair" [m6, m61] (by decide)
private def m63 : Value sourceTheory.sig := .app "pair" [m5, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "pair" [m4, m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "pair" [m56, m64] (by decide)
private def m66 : Value sourceTheory.sig := .pub "?n_resp.2"
private def m67 : Value sourceTheory.sig := .app "pair" [m66, m11] (by decide)
private def m68 : Value sourceTheory.sig := .app "pair" [m7, m67] (by decide)
private def m69 : Value sourceTheory.sig := .app "pair" [m20, m68] (by decide)
private def m70 : Value sourceTheory.sig := .app "pair" [m5, m69] (by decide)
private def m71 : Value sourceTheory.sig := .pub "?SPI_resp.2"
private def m72 : Value sourceTheory.sig := .app "pair" [m4, m70] (by decide)
private def m73 : Value sourceTheory.sig := .app "pair" [m71, m72] (by decide)
private def m74 : Value sourceTheory.sig := .app "pair" [m56, m73] (by decide)
private def m75 : Value sourceTheory.sig := .fresh 57
private def m76 : Value sourceTheory.sig := .fresh 56
private def m77 : Value sourceTheory.sig := .fresh 64
private def m78 : Value sourceTheory.sig := .pub "IKE_AUTH"
private def m79 : Value sourceTheory.sig := .pub "msg2"
private def m80 : Value sourceTheory.sig := .pub "KeyPadforIKEv2"
private def m81 : Value sourceTheory.sig := .app "pair" [m77, m80] (by decide)
private def m82 : Value sourceTheory.sig := .app "h" [m81] (by decide)
private def m83 : Value sourceTheory.sig := .app "pair" [m59, m66] (by decide)
private def m84 : Value sourceTheory.sig := .app "prf" [m83, m58] (by decide)
private def m85 : Value sourceTheory.sig := .app "pair" [m56, m71] (by decide)
private def m86 : Value sourceTheory.sig := .app "pair" [m66, m85] (by decide)
private def m87 : Value sourceTheory.sig := .app "pair" [m59, m86] (by decide)
private def m88 : Value sourceTheory.sig := .app "pair" [m84, m87] (by decide)
private def m89 : Value sourceTheory.sig := .pub "pi"
private def m90 : Value sourceTheory.sig := .app "select" [m88, m89] (by decide)
private def m91 : Value sourceTheory.sig := .app "h" [m90] (by decide)
private def m92 : Value sourceTheory.sig := .pub "0x01"
private def m93 : Value sourceTheory.sig := .app "pair" [m91, m92] (by decide)
private def m94 : Value sourceTheory.sig := .app "prf" [m76, m93] (by decide)
private def m95 : Value sourceTheory.sig := .app "hmac" [m1, m94] (by decide)
private def m96 : Value sourceTheory.sig := .app "pair" [m66, m95] (by decide)
private def m97 : Value sourceTheory.sig := .app "pair" [m65, m96] (by decide)
private def m98 : Value sourceTheory.sig := .app "pair" [m82, m97] (by decide)
private def m99 : Value sourceTheory.sig := .app "h" [m98] (by decide)
private def m100 : Value sourceTheory.sig := .fresh 79
private def m101 : Value sourceTheory.sig := .pub "notify_initial_contact"
private def m102 : Value sourceTheory.sig := .pub "ppk_identity"
private def m103 : Value sourceTheory.sig := .app "pair" [m102, m75] (by decide)
private def m104 : Value sourceTheory.sig := .app "pair" [m101, m103] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m100, m104] (by decide)
private def m106 : Value sourceTheory.sig := .app "pair" [m99, m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "pair" [m1, m106] (by decide)
private def m108 : Value sourceTheory.sig := .pub "ei"
private def m109 : Value sourceTheory.sig := .app "select" [m88, m108] (by decide)
private def m110 : Value sourceTheory.sig := .app "h" [m109] (by decide)
private def m111 : Value sourceTheory.sig := .app "senc" [m107, m110] (by decide)
private def m112 : Value sourceTheory.sig := .pub "ai"
private def m113 : Value sourceTheory.sig := .app "select" [m88, m112] (by decide)
private def m114 : Value sourceTheory.sig := .app "h" [m113] (by decide)
private def m115 : Value sourceTheory.sig := .app "hmac" [m107, m114] (by decide)
private def m116 : Value sourceTheory.sig := .app "pair" [m111, m115] (by decide)
private def m117 : Value sourceTheory.sig := .app "pair" [m6, m116] (by decide)
private def m118 : Value sourceTheory.sig := .app "pair" [m79, m117] (by decide)
private def m119 : Value sourceTheory.sig := .app "pair" [m78, m118] (by decide)
private def m120 : Value sourceTheory.sig := .app "pair" [m71, m119] (by decide)
private def m121 : Value sourceTheory.sig := .app "pair" [m56, m120] (by decide)
private def m122 : Value sourceTheory.sig := .app "pair" [m32, m80] (by decide)
private def m123 : Value sourceTheory.sig := .app "h" [m122] (by decide)
private def m124 : Value sourceTheory.sig := .app "pair" [m10, m22] (by decide)
private def m125 : Value sourceTheory.sig := .app "mult" [m8, m18] (by decide)
private def m126 : Value sourceTheory.sig := .app "exp" [m7, m125] (by decide)
private def m127 : Value sourceTheory.sig := .app "prf" [m124, m126] (by decide)
private def m128 : Value sourceTheory.sig := .app "pair" [m3, m19] (by decide)
private def m129 : Value sourceTheory.sig := .app "pair" [m22, m128] (by decide)
private def m130 : Value sourceTheory.sig := .app "pair" [m10, m129] (by decide)
private def m131 : Value sourceTheory.sig := .app "pair" [m127, m130] (by decide)
private def m132 : Value sourceTheory.sig := .app "select" [m131, m89] (by decide)
private def m133 : Value sourceTheory.sig := .app "h" [m132] (by decide)
private def m134 : Value sourceTheory.sig := .app "pair" [m133, m92] (by decide)
private def m135 : Value sourceTheory.sig := .app "prf" [m31, m134] (by decide)
private def m136 : Value sourceTheory.sig := .app "hmac" [m1, m135] (by decide)
private def m137 : Value sourceTheory.sig := .app "pair" [m22, m136] (by decide)
private def m138 : Value sourceTheory.sig := .app "pair" [m17, m137] (by decide)
private def m139 : Value sourceTheory.sig := .app "pair" [m123, m138] (by decide)
private def m140 : Value sourceTheory.sig := .app "h" [m139] (by decide)
private def m141 : Value sourceTheory.sig := .fresh 44
private def m142 : Value sourceTheory.sig := .app "pair" [m102, m30] (by decide)
private def m143 : Value sourceTheory.sig := .app "pair" [m101, m142] (by decide)
private def m144 : Value sourceTheory.sig := .app "pair" [m141, m143] (by decide)
private def m145 : Value sourceTheory.sig := .app "pair" [m140, m144] (by decide)
private def m146 : Value sourceTheory.sig := .app "pair" [m1, m145] (by decide)
private def m147 : Value sourceTheory.sig := .app "select" [m131, m108] (by decide)
private def m148 : Value sourceTheory.sig := .app "h" [m147] (by decide)
private def m149 : Value sourceTheory.sig := .app "senc" [m146, m148] (by decide)
private def m150 : Value sourceTheory.sig := .app "select" [m131, m112] (by decide)
private def m151 : Value sourceTheory.sig := .app "h" [m150] (by decide)
private def m152 : Value sourceTheory.sig := .app "hmac" [m146, m151] (by decide)
private def m153 : Value sourceTheory.sig := .app "pair" [m149, m152] (by decide)
private def m154 : Value sourceTheory.sig := .app "pair" [m6, m153] (by decide)
private def m155 : Value sourceTheory.sig := .app "pair" [m79, m154] (by decide)
private def m156 : Value sourceTheory.sig := .app "pair" [m78, m155] (by decide)
private def m157 : Value sourceTheory.sig := .app "pair" [m19, m156] (by decide)
private def m158 : Value sourceTheory.sig := .app "pair" [m3, m157] (by decide)
private def m159 : Value sourceTheory.sig := .app "pair" [m37, m46] (by decide)
private def m160 : Value sourceTheory.sig := .app "prf" [m159, m44] (by decide)
private def m161 : Value sourceTheory.sig := .app "pair" [m35, m52] (by decide)
private def m162 : Value sourceTheory.sig := .app "pair" [m46, m161] (by decide)
private def m163 : Value sourceTheory.sig := .app "pair" [m37, m162] (by decide)
private def m164 : Value sourceTheory.sig := .app "pair" [m160, m163] (by decide)
private def m165 : Value sourceTheory.sig := .app "select" [m164, m89] (by decide)
private def m166 : Value sourceTheory.sig := .app "h" [m165] (by decide)
private def m167 : Value sourceTheory.sig := .app "pair" [m166, m92] (by decide)
private def m168 : Value sourceTheory.sig := .app "prf" [m31, m167] (by decide)
private def m169 : Value sourceTheory.sig := .app "hmac" [m1, m168] (by decide)
private def m170 : Value sourceTheory.sig := .app "pair" [m46, m169] (by decide)
private def m171 : Value sourceTheory.sig := .app "pair" [m43, m170] (by decide)
private def m172 : Value sourceTheory.sig := .app "pair" [m123, m171] (by decide)
private def m173 : Value sourceTheory.sig := .app "h" [m172] (by decide)
private def m174 : Value sourceTheory.sig := .fresh 72
private def m175 : Value sourceTheory.sig := .app "pair" [m174, m143] (by decide)
private def m176 : Value sourceTheory.sig := .app "pair" [m173, m175] (by decide)
private def m177 : Value sourceTheory.sig := .app "pair" [m1, m176] (by decide)
private def m178 : Value sourceTheory.sig := .app "select" [m164, m108] (by decide)
private def m179 : Value sourceTheory.sig := .app "h" [m178] (by decide)
private def m180 : Value sourceTheory.sig := .app "senc" [m177, m179] (by decide)
private def m181 : Value sourceTheory.sig := .app "select" [m164, m112] (by decide)
private def m182 : Value sourceTheory.sig := .app "h" [m181] (by decide)
private def m183 : Value sourceTheory.sig := .app "hmac" [m177, m182] (by decide)
private def m184 : Value sourceTheory.sig := .app "pair" [m180, m183] (by decide)
private def m185 : Value sourceTheory.sig := .app "pair" [m6, m184] (by decide)
private def m186 : Value sourceTheory.sig := .app "pair" [m79, m185] (by decide)
private def m187 : Value sourceTheory.sig := .app "pair" [m78, m186] (by decide)
private def m188 : Value sourceTheory.sig := .app "pair" [m52, m187] (by decide)
private def m189 : Value sourceTheory.sig := .app "pair" [m35, m188] (by decide)
private def m190 : Value sourceTheory.sig := .app "pair" [m0, m143] (by decide)
private def m191 : Value sourceTheory.sig := .app "pair" [m140, m190] (by decide)
private def m192 : Value sourceTheory.sig := .app "pair" [m1, m191] (by decide)
private def m193 : Value sourceTheory.sig := .app "senc" [m192, m148] (by decide)
private def m194 : Value sourceTheory.sig := .app "hmac" [m192, m151] (by decide)
private def m195 : Value sourceTheory.sig := .app "pair" [m193, m194] (by decide)
private def m196 : Value sourceTheory.sig := .app "pair" [m6, m195] (by decide)
private def m197 : Value sourceTheory.sig := .app "pair" [m79, m196] (by decide)
private def m198 : Value sourceTheory.sig := .app "pair" [m78, m197] (by decide)
private def m199 : Value sourceTheory.sig := .app "pair" [m19, m198] (by decide)
private def m200 : Value sourceTheory.sig := .app "pair" [m3, m199] (by decide)
private def m201 : Value sourceTheory.sig := .fresh 86
private def m202 : Value sourceTheory.sig := .pub "$I"
private def m203 : Value sourceTheory.sig := .pub "$R"
private def m204 : Value sourceTheory.sig := .pub "d"
private def m205 : Value sourceTheory.sig := .app "select" [m131, m204] (by decide)
private def m206 : Value sourceTheory.sig := .app "h" [m205] (by decide)
private def m207 : Value sourceTheory.sig := .app "pair" [m206, m92] (by decide)
private def m208 : Value sourceTheory.sig := .app "prf" [m31, m207] (by decide)
private def m209 : Value sourceTheory.sig := .app "pair" [m208, m124] (by decide)
private def m210 : Value sourceTheory.sig := .app "select" [m209, m204] (by decide)
private def m211 : Value sourceTheory.sig := .app "h" [m210] (by decide)
private def m212 : Value sourceTheory.sig := .app "select" [m209, m112] (by decide)
private def m213 : Value sourceTheory.sig := .app "h" [m212] (by decide)
private def m214 : Value sourceTheory.sig := .pub "ar"
private def m215 : Value sourceTheory.sig := .app "select" [m209, m214] (by decide)
private def m216 : Value sourceTheory.sig := .app "h" [m215] (by decide)
private def m217 : Value sourceTheory.sig := .app "select" [m209, m108] (by decide)
private def m218 : Value sourceTheory.sig := .app "h" [m217] (by decide)
private def m219 : Value sourceTheory.sig := .pub "er"
private def m220 : Value sourceTheory.sig := .app "select" [m209, m219] (by decide)
private def m221 : Value sourceTheory.sig := .app "h" [m220] (by decide)
private def m222 : Value sourceTheory.sig := .app "pair" [m218, m221] (by decide)
private def m223 : Value sourceTheory.sig := .app "pair" [m216, m222] (by decide)
private def m224 : Value sourceTheory.sig := .app "pair" [m213, m223] (by decide)
private def m225 : Value sourceTheory.sig := .app "pair" [m211, m224] (by decide)
private def m226 : Value sourceTheory.sig := .app "exp" [m21, m8] (by decide)
private def m227 : Value sourceTheory.sig := .app "prf" [m124, m226] (by decide)
private def m228 : Value sourceTheory.sig := .app "pair" [m227, m130] (by decide)
private def m229 : Value sourceTheory.sig := .app "select" [m228, m204] (by decide)
private def m230 : Value sourceTheory.sig := .app "h" [m229] (by decide)
private def m231 : Value sourceTheory.sig := .app "pair" [m230, m92] (by decide)
private def m232 : Value sourceTheory.sig := .app "prf" [m31, m231] (by decide)
private def m233 : Value sourceTheory.sig := .app "pair" [m232, m124] (by decide)
private def m234 : Value sourceTheory.sig := .app "select" [m233, m204] (by decide)
private def m235 : Value sourceTheory.sig := .app "h" [m234] (by decide)
private def m236 : Value sourceTheory.sig := .app "select" [m233, m112] (by decide)
private def m237 : Value sourceTheory.sig := .app "h" [m236] (by decide)
private def m238 : Value sourceTheory.sig := .app "select" [m233, m214] (by decide)
private def m239 : Value sourceTheory.sig := .app "h" [m238] (by decide)
private def m240 : Value sourceTheory.sig := .app "select" [m233, m108] (by decide)
private def m241 : Value sourceTheory.sig := .app "h" [m240] (by decide)
private def m242 : Value sourceTheory.sig := .app "select" [m233, m219] (by decide)
private def m243 : Value sourceTheory.sig := .app "h" [m242] (by decide)
private def m244 : Value sourceTheory.sig := .app "pair" [m241, m243] (by decide)
private def m245 : Value sourceTheory.sig := .app "pair" [m239, m244] (by decide)
private def m246 : Value sourceTheory.sig := .app "pair" [m237, m245] (by decide)
private def m247 : Value sourceTheory.sig := .app "pair" [m235, m246] (by decide)
private def m248 : Value sourceTheory.sig := .app "exp" [m47, m34] (by decide)
private def m249 : Value sourceTheory.sig := .app "prf" [m159, m248] (by decide)
private def m250 : Value sourceTheory.sig := .app "pair" [m249, m163] (by decide)
private def m251 : Value sourceTheory.sig := .app "select" [m250, m204] (by decide)
private def m252 : Value sourceTheory.sig := .app "h" [m251] (by decide)
private def m253 : Value sourceTheory.sig := .app "pair" [m252, m92] (by decide)
private def m254 : Value sourceTheory.sig := .app "prf" [m31, m253] (by decide)
private def m255 : Value sourceTheory.sig := .app "pair" [m254, m159] (by decide)
private def m256 : Value sourceTheory.sig := .app "select" [m255, m204] (by decide)
private def m257 : Value sourceTheory.sig := .app "h" [m256] (by decide)
private def m258 : Value sourceTheory.sig := .app "select" [m255, m112] (by decide)
private def m259 : Value sourceTheory.sig := .app "h" [m258] (by decide)
private def m260 : Value sourceTheory.sig := .app "select" [m255, m214] (by decide)
private def m261 : Value sourceTheory.sig := .app "h" [m260] (by decide)
private def m262 : Value sourceTheory.sig := .app "select" [m255, m108] (by decide)
private def m263 : Value sourceTheory.sig := .app "h" [m262] (by decide)
private def m264 : Value sourceTheory.sig := .app "select" [m255, m219] (by decide)
private def m265 : Value sourceTheory.sig := .app "h" [m264] (by decide)
private def m266 : Value sourceTheory.sig := .app "pair" [m263, m265] (by decide)
private def m267 : Value sourceTheory.sig := .app "pair" [m261, m266] (by decide)
private def m268 : Value sourceTheory.sig := .app "pair" [m259, m267] (by decide)
private def m269 : Value sourceTheory.sig := .app "pair" [m257, m268] (by decide)
private def m270 : Value sourceTheory.sig := .pub "$R.1"
private def m271 : Value sourceTheory.sig := .app "select" [m88, m204] (by decide)
private def m272 : Value sourceTheory.sig := .app "h" [m271] (by decide)
private def m273 : Value sourceTheory.sig := .app "pair" [m272, m92] (by decide)
private def m274 : Value sourceTheory.sig := .app "prf" [m76, m273] (by decide)
private def m275 : Value sourceTheory.sig := .app "pair" [m274, m83] (by decide)
private def m276 : Value sourceTheory.sig := .app "select" [m275, m204] (by decide)
private def m277 : Value sourceTheory.sig := .app "h" [m276] (by decide)
private def m278 : Value sourceTheory.sig := .app "select" [m275, m112] (by decide)
private def m279 : Value sourceTheory.sig := .app "h" [m278] (by decide)
private def m280 : Value sourceTheory.sig := .app "select" [m275, m214] (by decide)
private def m281 : Value sourceTheory.sig := .app "h" [m280] (by decide)
private def m282 : Value sourceTheory.sig := .app "select" [m275, m108] (by decide)
private def m283 : Value sourceTheory.sig := .app "h" [m282] (by decide)
private def m284 : Value sourceTheory.sig := .app "select" [m275, m219] (by decide)
private def m285 : Value sourceTheory.sig := .app "h" [m284] (by decide)
private def m286 : Value sourceTheory.sig := .app "pair" [m283, m285] (by decide)
private def m287 : Value sourceTheory.sig := .app "pair" [m281, m286] (by decide)
private def m288 : Value sourceTheory.sig := .app "pair" [m279, m287] (by decide)
private def m289 : Value sourceTheory.sig := .app "pair" [m277, m288] (by decide)

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.dhGroup (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel))
    (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "?spiI",
    send sourceTheory m0,
    fresh sourceTheory 2,
    -- enrol_agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ID", 2)],
        publicNames := [("A", "$R")] },
    fresh sourceTheory 5,
    fresh sourceTheory 6,
    fresh sourceTheory 7,
    -- IKE_SA_INIT_I
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("SPI_init", 6), ("e_init", 7), ("n_init", 5)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    fresh sourceTheory 12,
    -- enrol_agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ID", 12)],
        publicNames := [("A", "$I")] },
    fresh sourceTheory 15,
    -- generate_psk
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        fresh := [("psk", 15)],
        messages := [("ID_init", m1), ("ID_resp", m2)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    fresh sourceTheory 19,
    fresh sourceTheory 20,
    -- generate_ppk
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
        fresh := [("id_ppk", 20), ("ppk", 19)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    fresh sourceTheory 24,
    fresh sourceTheory 25,
    fresh sourceTheory 26,
    -- IKE_SA_INIT_I
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("SPI_init", 25), ("e_init", 26), ("n_init", 24)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    observe sourceTheory m17,
    construct sourceTheory "fst" [m17] (by decide +kernel),
    publicName sourceTheory "IKE_SA_INIT",
    publicName sourceTheory "msg1",
    publicName sourceTheory "flag_i",
    construct sourceTheory "snd" [m17] (by decide +kernel),
    construct sourceTheory "snd" [m16] (by decide +kernel),
    construct sourceTheory "snd" [m15] (by decide +kernel),
    construct sourceTheory "snd" [m14] (by decide +kernel),
    construct sourceTheory "fst" [m13] (by decide +kernel),
    construct sourceTheory "snd" [m13] (by decide +kernel),
    construct sourceTheory "fst" [m12] (by decide +kernel),
    publicName sourceTheory "USE_PPK",
    send sourceTheory m17,
    fresh sourceTheory 33,
    fresh sourceTheory 34,
    fresh sourceTheory 35,
    -- IKE_SA_INIT_R
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("SPI_resp", 34), ("e_resp", 35), ("n_resp", 33)],
        messages := [("KEi", m9), ("SPI_init", m3), ("n_init", m10)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    -- reveal_dh
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("k", m18)],
        publicNames := [("I", "$R")] },
    observe sourceTheory m29,
    construct sourceTheory "snd" [m29] (by decide +kernel),
    construct sourceTheory "fst" [m28] (by decide +kernel),
    publicName sourceTheory "flag_r",
    construct sourceTheory "snd" [m28] (by decide +kernel),
    construct sourceTheory "snd" [m27] (by decide +kernel),
    construct sourceTheory "snd" [m26] (by decide +kernel),
    construct sourceTheory "snd" [m25] (by decide +kernel),
    construct sourceTheory "fst" [m24] (by decide +kernel),
    construct sourceTheory "snd" [m24] (by decide +kernel),
    construct sourceTheory "fst" [m23] (by decide +kernel),
    send sourceTheory m29,
    fresh sourceTheory 44,
    -- IKE_AUTH_I
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("SPIi2", 44)],
        messages := [("ID_init", m1), ("ID_resp", m2), ("KEr", m21), ("SPI_init", m3), ("SPI_resp", m19), ("e_init", m8), ("id_ppk", m30), ("msg1", m17), ("n_init", m10), ("n_resp", m22), ("ppk", m31), ("psk", m32)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    fresh sourceTheory 49,
    fresh sourceTheory 50,
    fresh sourceTheory 51,
    -- IKE_SA_INIT_I
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("SPI_init", 50), ("e_init", 51), ("n_init", 49)],
        publicNames := [("I", "$I"), ("R", "$R.1")] },
    fresh sourceTheory 56,
    fresh sourceTheory 57,
    -- generate_ppk
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
        fresh := [("id_ppk", 57), ("ppk", 56)],
        publicNames := [("I", "$I"), ("R", "$R.1")] },
    fresh sourceTheory 61,
    -- enrol_agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ID", 61)],
        publicNames := [("A", "$R.1")] },
    fresh sourceTheory 64,
    -- generate_psk
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        fresh := [("psk", 64)],
        messages := [("ID_init", m1), ("ID_resp", m33)],
        publicNames := [("I", "$I"), ("R", "$R.1")] },
    -- reveal_dh
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("k", m34)],
        publicNames := [("I", "$I")] },
    observe sourceTheory m43,
    construct sourceTheory "fst" [m43] (by decide +kernel),
    publicName sourceTheory "?SPI_resp.1",
    publicName sourceTheory "?z",
    observe sourceTheory m34,
    construct sourceTheory "inv" [m34] (by decide +kernel),
    construct sourceTheory "exp" [m44, m45] (by decide +kernel),
    publicName sourceTheory "?n_resp.1",
    construct sourceTheory "pair" [m46, m11] (by decide +kernel),
    construct sourceTheory "pair" [m47, m48] (by decide +kernel),
    construct sourceTheory "pair" [m20, m49] (by decide +kernel),
    construct sourceTheory "pair" [m5, m50] (by decide +kernel),
    construct sourceTheory "pair" [m4, m51] (by decide +kernel),
    construct sourceTheory "pair" [m52, m53] (by decide +kernel),
    construct sourceTheory "pair" [m35, m54] (by decide +kernel),
    send sourceTheory m55,
    fresh sourceTheory 72,
    -- IKE_AUTH_I
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("SPIi2", 72)],
        messages := [("ID_init", m1), ("ID_resp", m2), ("KEr", m47), ("SPI_init", m35), ("SPI_resp", m52), ("e_init", m34), ("id_ppk", m30), ("msg1", m43), ("n_init", m37), ("n_resp", m46), ("ppk", m31), ("psk", m32)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    observe sourceTheory m65,
    construct sourceTheory "fst" [m65] (by decide +kernel),
    publicName sourceTheory "?SPI_resp.2",
    publicName sourceTheory "g",
    publicName sourceTheory "?n_resp.2",
    construct sourceTheory "pair" [m66, m11] (by decide +kernel),
    construct sourceTheory "pair" [m7, m67] (by decide +kernel),
    construct sourceTheory "pair" [m20, m68] (by decide +kernel),
    construct sourceTheory "pair" [m5, m69] (by decide +kernel),
    construct sourceTheory "pair" [m4, m70] (by decide +kernel),
    construct sourceTheory "pair" [m71, m72] (by decide +kernel),
    construct sourceTheory "pair" [m56, m73] (by decide +kernel),
    send sourceTheory m74,
    fresh sourceTheory 79,
    -- IKE_AUTH_I
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("SPIi2", 79)],
        messages := [("ID_init", m1), ("ID_resp", m33), ("KEr", m7), ("SPI_init", m56), ("SPI_resp", m71), ("e_init", m57), ("id_ppk", m75), ("msg1", m65), ("n_init", m59), ("n_resp", m66), ("ppk", m76), ("psk", m77)],
        publicNames := [("I", "$I"), ("R", "$R.1")] },
    publicName sourceTheory "IKE_AUTH",
    publicName sourceTheory "msg2",
    observe sourceTheory m121,
    construct sourceTheory "snd" [m121] (by decide +kernel),
    construct sourceTheory "snd" [m120] (by decide +kernel),
    construct sourceTheory "snd" [m119] (by decide +kernel),
    construct sourceTheory "snd" [m118] (by decide +kernel),
    construct sourceTheory "snd" [m117] (by decide +kernel),
    construct sourceTheory "fst" [m116] (by decide +kernel),
    construct sourceTheory "snd" [m65] (by decide +kernel),
    construct sourceTheory "snd" [m64] (by decide +kernel),
    construct sourceTheory "snd" [m63] (by decide +kernel),
    construct sourceTheory "snd" [m62] (by decide +kernel),
    construct sourceTheory "snd" [m61] (by decide +kernel),
    construct sourceTheory "fst" [m60] (by decide +kernel),
    construct sourceTheory "pair" [m59, m66] (by decide +kernel),
    construct sourceTheory "fst" [m61] (by decide +kernel),
    construct sourceTheory "prf" [m83, m58] (by decide +kernel),
    construct sourceTheory "pair" [m56, m71] (by decide +kernel),
    construct sourceTheory "pair" [m66, m85] (by decide +kernel),
    construct sourceTheory "pair" [m59, m86] (by decide +kernel),
    construct sourceTheory "pair" [m84, m87] (by decide +kernel),
    publicName sourceTheory "ei",
    construct sourceTheory "select" [m88, m108] (by decide +kernel),
    construct sourceTheory "h" [m109] (by decide +kernel),
    construct sourceTheory "sdec" [m111, m110] (by decide +kernel),
    construct sourceTheory "fst" [m107] (by decide +kernel),
    observe sourceTheory m158,
    construct sourceTheory "snd" [m158] (by decide +kernel),
    construct sourceTheory "snd" [m157] (by decide +kernel),
    construct sourceTheory "snd" [m156] (by decide +kernel),
    construct sourceTheory "snd" [m155] (by decide +kernel),
    construct sourceTheory "snd" [m154] (by decide +kernel),
    construct sourceTheory "fst" [m153] (by decide +kernel),
    construct sourceTheory "pair" [m10, m22] (by decide +kernel),
    observe sourceTheory m18,
    construct sourceTheory "exp" [m9, m18] (by decide +kernel),
    construct sourceTheory "prf" [m124, m126] (by decide +kernel),
    construct sourceTheory "pair" [m3, m19] (by decide +kernel),
    construct sourceTheory "pair" [m22, m128] (by decide +kernel),
    construct sourceTheory "pair" [m10, m129] (by decide +kernel),
    construct sourceTheory "pair" [m127, m130] (by decide +kernel),
    construct sourceTheory "select" [m131, m108] (by decide +kernel),
    construct sourceTheory "h" [m147] (by decide +kernel),
    construct sourceTheory "sdec" [m149, m148] (by decide +kernel),
    construct sourceTheory "snd" [m146] (by decide +kernel),
    construct sourceTheory "fst" [m145] (by decide +kernel),
    publicName sourceTheory "notify_initial_contact",
    publicName sourceTheory "ppk_identity",
    observe sourceTheory m189,
    construct sourceTheory "snd" [m189] (by decide +kernel),
    construct sourceTheory "snd" [m188] (by decide +kernel),
    construct sourceTheory "snd" [m187] (by decide +kernel),
    construct sourceTheory "snd" [m186] (by decide +kernel),
    construct sourceTheory "snd" [m185] (by decide +kernel),
    construct sourceTheory "fst" [m184] (by decide +kernel),
    construct sourceTheory "snd" [m43] (by decide +kernel),
    construct sourceTheory "snd" [m42] (by decide +kernel),
    construct sourceTheory "snd" [m41] (by decide +kernel),
    construct sourceTheory "snd" [m40] (by decide +kernel),
    construct sourceTheory "snd" [m39] (by decide +kernel),
    construct sourceTheory "fst" [m38] (by decide +kernel),
    construct sourceTheory "pair" [m37, m46] (by decide +kernel),
    construct sourceTheory "prf" [m159, m44] (by decide +kernel),
    construct sourceTheory "pair" [m35, m52] (by decide +kernel),
    construct sourceTheory "pair" [m46, m161] (by decide +kernel),
    construct sourceTheory "pair" [m37, m162] (by decide +kernel),
    construct sourceTheory "pair" [m160, m163] (by decide +kernel),
    construct sourceTheory "select" [m164, m108] (by decide +kernel),
    construct sourceTheory "h" [m178] (by decide +kernel),
    construct sourceTheory "sdec" [m180, m179] (by decide +kernel),
    construct sourceTheory "snd" [m177] (by decide +kernel),
    construct sourceTheory "snd" [m176] (by decide +kernel),
    construct sourceTheory "snd" [m175] (by decide +kernel),
    construct sourceTheory "snd" [m143] (by decide +kernel),
    construct sourceTheory "snd" [m142] (by decide +kernel),
    construct sourceTheory "pair" [m0, m143] (by decide +kernel),
    construct sourceTheory "pair" [m140, m190] (by decide +kernel),
    construct sourceTheory "pair" [m1, m191] (by decide +kernel),
    construct sourceTheory "senc" [m192, m148] (by decide +kernel),
    publicName sourceTheory "ai",
    construct sourceTheory "select" [m131, m112] (by decide +kernel),
    construct sourceTheory "h" [m150] (by decide +kernel),
    construct sourceTheory "hmac" [m192, m151] (by decide +kernel),
    construct sourceTheory "pair" [m193, m194] (by decide +kernel),
    construct sourceTheory "pair" [m6, m195] (by decide +kernel),
    construct sourceTheory "pair" [m79, m196] (by decide +kernel),
    construct sourceTheory "pair" [m78, m197] (by decide +kernel),
    construct sourceTheory "pair" [m19, m198] (by decide +kernel),
    construct sourceTheory "pair" [m3, m199] (by decide +kernel),
    send sourceTheory m200,
    fresh sourceTheory 86,
    -- IKE_AUTH_R
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("SPIr2", 86)],
        messages := [("ID_init", m1), ("ID_resp", m2), ("S", m130), ("SKEYSEED", m127), ("SPI_init", m3), ("SPI_resp", m19), ("SPIi2", m0), ("id_ppk", m30), ("msg1", m17), ("msg2", m29), ("n_init", m10), ("n_resp", m22), ("ppk", m31), ("psk", m32)],
        publicNames := [("I", "$I"), ("R", "$R")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_IKE_ChildSA_InitialR {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "IKE_ChildSA_InitialR" xs q) :
    (q = 190 ∧ xs = [cls m0.term, cls m201.term, cls m202.term, cls m203.term, cls m225.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(190, [m0.term, m201.term, m202.term, m203.term, m225.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_IKE_SA_InitialChildPriorI {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "IKE_SA_InitialChildPriorI" xs q) :
    (q = 52 ∧ xs = [cls m141.term, cls m202.term, cls m203.term, cls m247.term]) ∨
    (q = 82 ∧ xs = [cls m174.term, cls m202.term, cls m203.term, cls m269.term]) ∨
    (q = 97 ∧ xs = [cls m100.term, cls m202.term, cls m270.term, cls m289.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(52, [m141.term, m202.term, m203.term, m247.term]), (82, [m174.term, m202.term, m203.term, m269.term]), (97, [m100.term, m202.term, m270.term, m289.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

private theorem possibilities_K {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "K" xs q) :
    (q = 2 ∧ xs = [cls m0.term]) ∨
    (q = 33 ∧ xs = [cls m17.term]) ∨
    (q = 50 ∧ xs = [cls m29.term]) ∨
    (q = 80 ∧ xs = [cls m55.term]) ∨
    (q = 95 ∧ xs = [cls m74.term]) ∨
    (q = 188 ∧ xs = [cls m200.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(2, [m0.term]), (33, [m17.term]), (50, [m29.term]), (80, [m55.term]), (95, [m74.term]), (188, [m200.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))

private theorem possibilities_UniqueID {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UniqueID" xs q) :
    (q = 4 ∧ xs = [cls m203.term, cls m2.term]) ∨
    (q = 10 ∧ xs = [cls m202.term, cls m1.term]) ∨
    (q = 15 ∧ xs = [cls m30.term, cls m31.term]) ∨
    (q = 59 ∧ xs = [cls m75.term, cls m76.term]) ∨
    (q = 61 ∧ xs = [cls m270.term, cls m33.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(4, [m203.term, m2.term]), (10, [m202.term, m1.term]), (15, [m30.term, m31.term]), (59, [m75.term, m76.term]), (61, [m270.term, m33.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))

private theorem possibilities_UniquePSK {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UniquePSK" xs q) :
    (q = 12 ∧ xs = [cls m202.term, cls m203.term, cls m32.term]) ∨
    (q = 63 ∧ xs = [cls m202.term, cls m270.term, cls m77.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(12, [m202.term, m203.term, m32.term]), (63, [m202.term, m270.term, m77.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem rowsA_UniqueID {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "UniqueID" [a0, a1] q) :
    (q = 4 ∧ a0 = cls m203.term ∧ a1 = cls m2.term) ∨
    (q = 10 ∧ a0 = cls m202.term ∧ a1 = cls m1.term) ∨
    (q = 15 ∧ a0 = cls m30.term ∧ a1 = cls m31.term) ∨
    (q = 59 ∧ a0 = cls m75.term ∧ a1 = cls m76.term) ∨
    (q = 61 ∧ a0 = cls m270.term ∧ a1 = cls m33.term) := by
  rcases possibilities_UniqueID h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inl ⟨hq, e0, e1⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inl ⟨hq, e0, e1⟩)
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0, e1⟩))))

private theorem rowsA_UniquePSK {q : Rat} {a0 a1 a2 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "UniquePSK" [a0, a1, a2] q) :
    (q = 12 ∧ a0 = cls m202.term ∧ a1 = cls m203.term ∧ a2 = cls m32.term) ∨
    (q = 63 ∧ a0 = cls m202.term ∧ a1 = cls m270.term ∧ a2 = cls m77.term) := by
  rcases possibilities_UniquePSK h with ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inl ⟨hq, e0, e1, e2⟩
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (⟨hq, e0, e1, e2⟩)

private theorem law_UniqueID : Models sourceTheory.sig (actionsTrace witness) IKEv2PSK_main.UniqueID.deep := by
  intro θ _
  change (∀ (msg_ID : Message), InDomain sourceTheory.sig .msg msg_ID → (∀ (msg_o1 : Message), InDomain sourceTheory.sig .msg msg_o1 → (∀ (msg_o2 : Message), InDomain sourceTheory.sig .msg msg_o2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UniqueID" [cls msg_ID, cls msg_o1] time_i) ∧ (observed "UniqueID" [cls msg_ID, cls msg_o2] time_j)) → (EqE sourceTheory.sig.equations msg_o1 msg_o2)))))))
  intro x_0 _ x_1 _ x_2 _ t_3 t_4
  rintro ⟨h_5, h_6⟩
  rcases rowsA_UniqueID h_5 with ⟨rfl, e_7, e_8⟩ | ⟨rfl, e_19, e_20⟩ | ⟨rfl, e_31, e_32⟩ | ⟨rfl, e_43, e_44⟩ | ⟨rfl, e_55, e_56⟩
  · rcases rowsA_UniqueID h_6 with ⟨rfl, e_9, e_10⟩ | ⟨rfl, e_11, e_12⟩ | ⟨rfl, e_13, e_14⟩ | ⟨rfl, e_15, e_16⟩ | ⟨rfl, e_17, e_18⟩
    · exact Msg.cls_eq_iff.mp (e_8.trans e_10.symm)
    · exact absurd (e_7.symm.trans e_11) (distinctFreeMessages m203.term m202.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_7.symm.trans e_13) (distinctFreeMessages m203.term m30.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_7.symm.trans e_15) (distinctFreeMessages m203.term m75.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_7.symm.trans e_17) (distinctFreeMessages m203.term m270.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_UniqueID h_6 with ⟨rfl, e_21, e_22⟩ | ⟨rfl, e_23, e_24⟩ | ⟨rfl, e_25, e_26⟩ | ⟨rfl, e_27, e_28⟩ | ⟨rfl, e_29, e_30⟩
    · exact absurd (e_19.symm.trans e_21) (distinctFreeMessages m202.term m203.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_20.trans e_24.symm)
    · exact absurd (e_19.symm.trans e_25) (distinctFreeMessages m202.term m30.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_19.symm.trans e_27) (distinctFreeMessages m202.term m75.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_19.symm.trans e_29) (distinctFreeMessages m202.term m270.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_UniqueID h_6 with ⟨rfl, e_33, e_34⟩ | ⟨rfl, e_35, e_36⟩ | ⟨rfl, e_37, e_38⟩ | ⟨rfl, e_39, e_40⟩ | ⟨rfl, e_41, e_42⟩
    · exact absurd (e_31.symm.trans e_33) (distinctFreeMessages m30.term m203.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_31.symm.trans e_35) (distinctFreeMessages m30.term m202.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_32.trans e_38.symm)
    · exact absurd (e_31.symm.trans e_39) (distinctFreeMessages m30.term m75.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_31.symm.trans e_41) (distinctFreeMessages m30.term m270.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_UniqueID h_6 with ⟨rfl, e_45, e_46⟩ | ⟨rfl, e_47, e_48⟩ | ⟨rfl, e_49, e_50⟩ | ⟨rfl, e_51, e_52⟩ | ⟨rfl, e_53, e_54⟩
    · exact absurd (e_43.symm.trans e_45) (distinctFreeMessages m75.term m203.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_43.symm.trans e_47) (distinctFreeMessages m75.term m202.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_43.symm.trans e_49) (distinctFreeMessages m75.term m30.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_44.trans e_52.symm)
    · exact absurd (e_43.symm.trans e_53) (distinctFreeMessages m75.term m270.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_UniqueID h_6 with ⟨rfl, e_57, e_58⟩ | ⟨rfl, e_59, e_60⟩ | ⟨rfl, e_61, e_62⟩ | ⟨rfl, e_63, e_64⟩ | ⟨rfl, e_65, e_66⟩
    · exact absurd (e_55.symm.trans e_57) (distinctFreeMessages m270.term m203.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_55.symm.trans e_59) (distinctFreeMessages m270.term m202.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_55.symm.trans e_61) (distinctFreeMessages m270.term m30.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_55.symm.trans e_63) (distinctFreeMessages m270.term m75.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_56.trans e_66.symm)

private theorem law_UniqueID2 : Models sourceTheory.sig (actionsTrace witness) IKEv2PSK_main.UniqueID2.deep := by
  intro θ _
  change (∀ (msg_ID1 : Message), InDomain sourceTheory.sig .msg msg_ID1 → (∀ (msg_ID2 : Message), InDomain sourceTheory.sig .msg msg_ID2 → (∀ (msg_o : Message), InDomain sourceTheory.sig .msg msg_o → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UniqueID" [cls msg_ID1, cls msg_o] time_i) ∧ (observed "UniqueID" [cls msg_ID2, cls msg_o] time_j)) → (EqE sourceTheory.sig.equations msg_ID1 msg_ID2)))))))
  intro x_67 _ x_68 _ x_69 _ t_70 t_71
  rintro ⟨h_72, h_73⟩
  rcases rowsA_UniqueID h_72 with ⟨rfl, e_74, e_75⟩ | ⟨rfl, e_86, e_87⟩ | ⟨rfl, e_98, e_99⟩ | ⟨rfl, e_110, e_111⟩ | ⟨rfl, e_122, e_123⟩
  · rcases rowsA_UniqueID h_73 with ⟨rfl, e_76, e_77⟩ | ⟨rfl, e_78, e_79⟩ | ⟨rfl, e_80, e_81⟩ | ⟨rfl, e_82, e_83⟩ | ⟨rfl, e_84, e_85⟩
    · exact Msg.cls_eq_iff.mp (e_74.trans e_76.symm)
    · exact absurd (e_75.symm.trans e_79) (distinctFreeMessages m2.term m1.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_75.symm.trans e_81) (distinctFreeMessages m2.term m31.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_75.symm.trans e_83) (distinctFreeMessages m2.term m76.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_75.symm.trans e_85) (distinctFreeMessages m2.term m33.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_UniqueID h_73 with ⟨rfl, e_88, e_89⟩ | ⟨rfl, e_90, e_91⟩ | ⟨rfl, e_92, e_93⟩ | ⟨rfl, e_94, e_95⟩ | ⟨rfl, e_96, e_97⟩
    · exact absurd (e_87.symm.trans e_89) (distinctFreeMessages m1.term m2.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_86.trans e_90.symm)
    · exact absurd (e_87.symm.trans e_93) (distinctFreeMessages m1.term m31.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_87.symm.trans e_95) (distinctFreeMessages m1.term m76.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_87.symm.trans e_97) (distinctFreeMessages m1.term m33.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_UniqueID h_73 with ⟨rfl, e_100, e_101⟩ | ⟨rfl, e_102, e_103⟩ | ⟨rfl, e_104, e_105⟩ | ⟨rfl, e_106, e_107⟩ | ⟨rfl, e_108, e_109⟩
    · exact absurd (e_99.symm.trans e_101) (distinctFreeMessages m31.term m2.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_99.symm.trans e_103) (distinctFreeMessages m31.term m1.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_98.trans e_104.symm)
    · exact absurd (e_99.symm.trans e_107) (distinctFreeMessages m31.term m76.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_99.symm.trans e_109) (distinctFreeMessages m31.term m33.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_UniqueID h_73 with ⟨rfl, e_112, e_113⟩ | ⟨rfl, e_114, e_115⟩ | ⟨rfl, e_116, e_117⟩ | ⟨rfl, e_118, e_119⟩ | ⟨rfl, e_120, e_121⟩
    · exact absurd (e_111.symm.trans e_113) (distinctFreeMessages m76.term m2.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_111.symm.trans e_115) (distinctFreeMessages m76.term m1.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_111.symm.trans e_117) (distinctFreeMessages m76.term m31.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_110.trans e_118.symm)
    · exact absurd (e_111.symm.trans e_121) (distinctFreeMessages m76.term m33.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_UniqueID h_73 with ⟨rfl, e_124, e_125⟩ | ⟨rfl, e_126, e_127⟩ | ⟨rfl, e_128, e_129⟩ | ⟨rfl, e_130, e_131⟩ | ⟨rfl, e_132, e_133⟩
    · exact absurd (e_123.symm.trans e_125) (distinctFreeMessages m33.term m2.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_123.symm.trans e_127) (distinctFreeMessages m33.term m1.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_123.symm.trans e_129) (distinctFreeMessages m33.term m31.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact absurd (e_123.symm.trans e_131) (distinctFreeMessages m33.term m76.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_122.trans e_132.symm)

private theorem law_UniquePSK : Models sourceTheory.sig (actionsTrace witness) IKEv2PSK_main.UniquePSK.deep := by
  intro θ _
  change (∀ (msg_I : Message), InDomain sourceTheory.sig .msg msg_I → (∀ (msg_R : Message), InDomain sourceTheory.sig .msg msg_R → (∀ (msg_psk1 : Message), InDomain sourceTheory.sig .msg msg_psk1 → (∀ (msg_psk2 : Message), InDomain sourceTheory.sig .msg msg_psk2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UniquePSK" [cls msg_I, cls msg_R, cls msg_psk1] time_i) ∧ (observed "UniquePSK" [cls msg_I, cls msg_R, cls msg_psk2] time_j)) → (EqE sourceTheory.sig.equations msg_psk1 msg_psk2))))))))
  intro x_134 _ x_135 _ x_136 _ x_137 _ t_138 t_139
  rintro ⟨h_140, h_141⟩
  rcases rowsA_UniquePSK h_140 with ⟨rfl, e_142, e_143, e_144⟩ | ⟨rfl, e_151, e_152, e_153⟩
  · rcases rowsA_UniquePSK h_141 with ⟨rfl, e_145, e_146, e_147⟩ | ⟨rfl, e_148, e_149, e_150⟩
    · exact Msg.cls_eq_iff.mp (e_144.trans e_147.symm)
    · exact absurd (e_143.symm.trans e_149) (distinctFreeMessages m203.term m270.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_UniquePSK h_141 with ⟨rfl, e_154, e_155, e_156⟩ | ⟨rfl, e_157, e_158, e_159⟩
    · exact absurd (e_152.symm.trans e_155) (distinctFreeMessages m270.term m203.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_153.trans e_159.symm)

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [IKEv2PSK_main.UniqueID.deep, IKEv2PSK_main.UniqueID2.deep, IKEv2PSK_main.UniquePSK.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact law_UniqueID
  · exact law_UniqueID2
  · exact law_UniquePSK

theorem proof : IKEv2PSK_main.Initial_child_non_injective_agreement_R_counterexample := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  change (∃ (msg_spiI : Message), InDomain sourceTheory.sig .msg msg_spiI ∧ (∃ (msg_spiR : Message), InDomain sourceTheory.sig .msg msg_spiR ∧ (∃ (msg_spiI1 : Message), InDomain sourceTheory.sig .msg msg_spiI1 ∧ (∃ (msg_I : Message), InDomain sourceTheory.sig .msg msg_I ∧ (∃ (msg_R : Message), InDomain sourceTheory.sig .msg msg_R ∧ (∃ (msg_Key : Message), InDomain sourceTheory.sig .msg msg_Key ∧ (∃ (time_i : Rat), (∃ (time_j : Rat), (∃ (time_k : Rat), ((observed "IKE_ChildSA_InitialR" [cls msg_spiI, cls msg_spiR, cls msg_I, cls msg_R, cls msg_Key] time_i) ∧ ((observed "IKE_SA_InitialChildPriorI" [cls msg_spiI1, cls msg_I, cls msg_R, cls msg_Key] time_j) ∧ ((time_j < time_i) ∧ ((observed "K" [cls msg_spiI] time_k) ∧ (¬ (EqE sourceTheory.sig.equations msg_spiI1 msg_spiI)))))))))))))))
  refine ⟨m0.term, m0.built, m201.term, m201.built, m141.term, m141.built, m202.term, m202.built, m203.term, m203.built, m225.term, m225.built, 190, 52, 2, ?_⟩
  refine ⟨?_, ?_⟩
  · exact (hasAction_sound (i := 189) (rep := rep) («as» := witness) (name := "IKE_ChildSA_InitialR") (args := [m0.term, m201.term, m202.term, m203.term, m225.term]) (by decide +kernel))
  · refine ⟨?_, ?_⟩
    · exact (hasAction_sound (i := 51) (rep := rep) («as» := witness) (name := "IKE_SA_InitialChildPriorI") (args := [m141.term, m202.term, m203.term, m225.term]) (by decide +kernel))
    · refine ⟨?_, ?_⟩
      · decide
      · refine ⟨?_, ?_⟩
        · exact (hasAction_sound (i := 1) (rep := rep) («as» := witness) (name := "K") (args := [m0.term]) (by decide +kernel))
        · intro h_160
          exact absurd (Msg.cls_eq_iff.mpr h_160) (distinctFreeMessages m141.term m0.term (by decide +kernel) (by decide +kernel) (by decide +kernel))

#tamarin_check_axioms proof

end IKEv2PSK_main.Initial_child_non_injective_agreement_R_counterexample
