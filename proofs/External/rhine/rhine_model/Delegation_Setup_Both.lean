import External.rhine.rhine_model.Trace
import TamarinDyLean.ProtocolProofs.GroundAC

namespace RHINE_Protocol_NSDI23_Revision.Delegation_Setup_Both
open Tamarin.Semantics GroundExecution
open RHINE_Protocol_NSDI23_Revision

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := RHINE_Protocol_NSDI23_Revision.deep

private def m0 : Value sourceTheory.sig := .pub "?apv"
private def m1 : Value sourceTheory.sig := .pub "?rcP"
private def m2 : Value sourceTheory.sig := .pub "$C"
private def m3 : Value sourceTheory.sig := .app "pair" [m0, m1] (by decide)
private def m4 : Value sourceTheory.sig := .pub "$P"
private def m5 : Value sourceTheory.sig := .app "pair" [m2, m3] (by decide)
private def m6 : Value sourceTheory.sig := .app "pair" [m4, m5] (by decide)
private def m7 : Value sourceTheory.sig := .pub "?apv.1"
private def m8 : Value sourceTheory.sig := .pub "?rcP.1"
private def m9 : Value sourceTheory.sig := .pub "$C.1"
private def m10 : Value sourceTheory.sig := .app "pair" [m7, m8] (by decide)
private def m11 : Value sourceTheory.sig := .app "pair" [m9, m10] (by decide)
private def m12 : Value sourceTheory.sig := .app "pair" [m4, m11] (by decide)
private def m13 : Value sourceTheory.sig := .fresh 31
private def m14 : Value sourceTheory.sig := .app "pk" [m13] (by decide)
private def m15 : Value sourceTheory.sig := .fresh 36
private def m16 : Value sourceTheory.sig := .app "pk" [m15] (by decide)
private def m17 : Value sourceTheory.sig := .pub "T1"
private def m18 : Value sourceTheory.sig := .app "epoch" [m17] (by decide)
private def m19 : Value sourceTheory.sig := .pub "RCert"
private def m20 : Value sourceTheory.sig := .pub "TBSCert"
private def m21 : Value sourceTheory.sig := .pub "Parent"
private def m22 : Value sourceTheory.sig := .app "zone" [m21] (by decide)
private def m23 : Value sourceTheory.sig := .fresh 41
private def m24 : Value sourceTheory.sig := .app "pk" [m23] (by decide)
private def m25 : Value sourceTheory.sig := .pub "$CA"
private def m26 : Value sourceTheory.sig := .app "pair" [m24, m25] (by decide)
private def m27 : Value sourceTheory.sig := .app "pair" [m4, m26] (by decide)
private def m28 : Value sourceTheory.sig := .app "pair" [m22, m27] (by decide)
private def m29 : Value sourceTheory.sig := .app "pair" [m20, m28] (by decide)
private def m30 : Value sourceTheory.sig := .pub "$L1"
private def m31 : Value sourceTheory.sig := .pub "$L2"
private def m32 : Value sourceTheory.sig := .app "pair" [m30, m31] (by decide)
private def m33 : Value sourceTheory.sig := .app "pair" [m29, m32] (by decide)
private def m34 : Value sourceTheory.sig := .fresh 4
private def m35 : Value sourceTheory.sig := .app "sign" [m33, m34] (by decide)
private def m36 : Value sourceTheory.sig := .app "pair" [m33, m35] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m19, m36] (by decide)
private def m38 : Value sourceTheory.sig := .pub "ChildY"
private def m39 : Value sourceTheory.sig := .app "zone" [m38] (by decide)
private def m40 : Value sourceTheory.sig := .fresh 9
private def m41 : Value sourceTheory.sig := .app "pk" [m40] (by decide)
private def m42 : Value sourceTheory.sig := .pub "DSum"
private def m43 : Value sourceTheory.sig := .app "h" [m29] (by decide)
private def m44 : Value sourceTheory.sig := .pub "Delegations"
private def m45 : Value sourceTheory.sig := .pub "nil"
private def m46 : Value sourceTheory.sig := .app "zone" [m45] (by decide)
private def m47 : Value sourceTheory.sig := .app "pair" [m46, m46] (by decide)
private def m48 : Value sourceTheory.sig := .app "pair" [m44, m47] (by decide)
private def m49 : Value sourceTheory.sig := .app "pair" [m43, m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "pair" [m22, m49] (by decide)
private def m51 : Value sourceTheory.sig := .app "pair" [m42, m50] (by decide)
private def m52 : Value sourceTheory.sig := .fresh 16
private def m53 : Value sourceTheory.sig := .app "pk" [m52] (by decide)
private def m54 : Value sourceTheory.sig := .fresh 21
private def m55 : Value sourceTheory.sig := .app "pk" [m54] (by decide)
private def m56 : Value sourceTheory.sig := .fresh 26
private def m57 : Value sourceTheory.sig := .app "pk" [m56] (by decide)
private def m58 : Value sourceTheory.sig := .pub "SDReq"
private def m59 : Value sourceTheory.sig := .pub "$CA.2"
private def m60 : Value sourceTheory.sig := .pub "$L1.2"
private def m61 : Value sourceTheory.sig := .pub "$L2.2"
private def m62 : Value sourceTheory.sig := .app "pair" [m60, m61] (by decide)
private def m63 : Value sourceTheory.sig := .app "pair" [m59, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "pair" [m4, m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "pair" [m41, m64] (by decide)
private def m66 : Value sourceTheory.sig := .app "pair" [m9, m65] (by decide)
private def m67 : Value sourceTheory.sig := .app "pair" [m39, m66] (by decide)
private def m68 : Value sourceTheory.sig := .app "pair" [m18, m67] (by decide)
private def m69 : Value sourceTheory.sig := .app "pair" [m58, m68] (by decide)
private def m70 : Value sourceTheory.sig := .app "sign" [m69, m40] (by decide)
private def m71 : Value sourceTheory.sig := .pub "T0"
private def m72 : Value sourceTheory.sig := .app "epoch" [m71] (by decide)
private def m73 : Value sourceTheory.sig := .pub "ChildX"
private def m74 : Value sourceTheory.sig := .app "zone" [m73] (by decide)
private def m75 : Value sourceTheory.sig := .fresh 62
private def m76 : Value sourceTheory.sig := .app "pk" [m75] (by decide)
private def m77 : Value sourceTheory.sig := .app "pair" [m69, m70] (by decide)
private def m78 : Value sourceTheory.sig := .app "pair" [m4, m77] (by decide)
private def m79 : Value sourceTheory.sig := .app "pair" [m9, m78] (by decide)
private def m80 : Value sourceTheory.sig := .fresh 75
private def m81 : Value sourceTheory.sig := .app "pk" [m80] (by decide)
private def m82 : Value sourceTheory.sig := .fresh 82
private def m83 : Value sourceTheory.sig := .app "pk" [m82] (by decide)
private def m84 : Value sourceTheory.sig := .fresh 94
private def m85 : Value sourceTheory.sig := .app "pk" [m84] (by decide)
private def m86 : Value sourceTheory.sig := .pub "$CA.1"
private def m87 : Value sourceTheory.sig := .pub "$L1.1"
private def m88 : Value sourceTheory.sig := .pub "$L2.1"
private def m89 : Value sourceTheory.sig := .app "pair" [m87, m88] (by decide)
private def m90 : Value sourceTheory.sig := .app "pair" [m86, m89] (by decide)
private def m91 : Value sourceTheory.sig := .app "pair" [m4, m90] (by decide)
private def m92 : Value sourceTheory.sig := .app "pair" [m76, m91] (by decide)
private def m93 : Value sourceTheory.sig := .app "pair" [m2, m92] (by decide)
private def m94 : Value sourceTheory.sig := .app "pair" [m74, m93] (by decide)
private def m95 : Value sourceTheory.sig := .app "pair" [m72, m94] (by decide)
private def m96 : Value sourceTheory.sig := .app "pair" [m58, m95] (by decide)
private def m97 : Value sourceTheory.sig := .app "sign" [m96, m75] (by decide)
private def m98 : Value sourceTheory.sig := .app "pair" [m96, m97] (by decide)
private def m99 : Value sourceTheory.sig := .app "pair" [m4, m98] (by decide)
private def m100 : Value sourceTheory.sig := .app "pair" [m2, m99] (by decide)
private def m101 : Value sourceTheory.sig := .pub "SDApproval"
private def m102 : Value sourceTheory.sig := .app "h" [m77] (by decide)
private def m103 : Value sourceTheory.sig := .app "pair" [m101, m102] (by decide)
private def m104 : Value sourceTheory.sig := .app "sign" [m103, m23] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m104, m37] (by decide)
private def m106 : Value sourceTheory.sig := .app "pair" [m9, m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "pair" [m4, m106] (by decide)
private def m108 : Value sourceTheory.sig := .app "h" [m98] (by decide)
private def m109 : Value sourceTheory.sig := .app "pair" [m101, m108] (by decide)
private def m110 : Value sourceTheory.sig := .app "sign" [m109, m23] (by decide)
private def m111 : Value sourceTheory.sig := .app "pair" [m110, m37] (by decide)
private def m112 : Value sourceTheory.sig := .app "pair" [m2, m111] (by decide)
private def m113 : Value sourceTheory.sig := .app "pair" [m4, m112] (by decide)
private def m114 : Value sourceTheory.sig := .pub "$L1_P.2"
private def m115 : Value sourceTheory.sig := .pub "$L2_P.2"
private def m116 : Value sourceTheory.sig := .app "pair" [m114, m115] (by decide)
private def m117 : Value sourceTheory.sig := .app "pair" [m29, m116] (by decide)
private def m118 : Value sourceTheory.sig := .pub "?rcP_sig.2"
private def m119 : Value sourceTheory.sig := .app "pair" [m117, m118] (by decide)
private def m120 : Value sourceTheory.sig := .app "pair" [m19, m119] (by decide)
private def m121 : Value sourceTheory.sig := .app "pair" [m104, m120] (by decide)
private def m122 : Value sourceTheory.sig := .app "pair" [m77, m121] (by decide)
private def m123 : Value sourceTheory.sig := .app "pair" [m59, m122] (by decide)
private def m124 : Value sourceTheory.sig := .app "pair" [m9, m123] (by decide)
private def m125 : Value sourceTheory.sig := .pub "$L1_P"
private def m126 : Value sourceTheory.sig := .pub "$L2_P"
private def m127 : Value sourceTheory.sig := .app "pair" [m125, m126] (by decide)
private def m128 : Value sourceTheory.sig := .app "pair" [m29, m127] (by decide)
private def m129 : Value sourceTheory.sig := .pub "?rcP_sig"
private def m130 : Value sourceTheory.sig := .app "pair" [m128, m129] (by decide)
private def m131 : Value sourceTheory.sig := .app "pair" [m19, m130] (by decide)
private def m132 : Value sourceTheory.sig := .app "pair" [m110, m131] (by decide)
private def m133 : Value sourceTheory.sig := .app "pair" [m98, m132] (by decide)
private def m134 : Value sourceTheory.sig := .app "pair" [m86, m133] (by decide)
private def m135 : Value sourceTheory.sig := .app "pair" [m2, m134] (by decide)
private def m136 : Value sourceTheory.sig := .app "pair" [m51, m72] (by decide)
private def m137 : Value sourceTheory.sig := .app "sign" [m136, m82] (by decide)
private def m138 : Value sourceTheory.sig := .app "sign" [m136, m84] (by decide)
private def m139 : Value sourceTheory.sig := .pub "PreLog"
private def m140 : Value sourceTheory.sig := .app "pair" [m76, m86] (by decide)
private def m141 : Value sourceTheory.sig := .app "pair" [m2, m140] (by decide)
private def m142 : Value sourceTheory.sig := .app "pair" [m74, m141] (by decide)
private def m143 : Value sourceTheory.sig := .app "pair" [m20, m142] (by decide)
private def m144 : Value sourceTheory.sig := .app "pair" [m110, m143] (by decide)
private def m145 : Value sourceTheory.sig := .app "pair" [m98, m144] (by decide)
private def m146 : Value sourceTheory.sig := .app "pair" [m139, m145] (by decide)
private def m147 : Value sourceTheory.sig := .app "sign" [m146, m80] (by decide)
private def m148 : Value sourceTheory.sig := .app "pair" [m146, m147] (by decide)
private def m149 : Value sourceTheory.sig := .app "pair" [m88, m148] (by decide)
private def m150 : Value sourceTheory.sig := .app "pair" [m87, m149] (by decide)
private def m151 : Value sourceTheory.sig := .app "pair" [m86, m150] (by decide)
private def m152 : Value sourceTheory.sig := .pub "$L1_P.1"
private def m153 : Value sourceTheory.sig := .pub "$L2_P.1"
private def m154 : Value sourceTheory.sig := .app "pair" [m152, m153] (by decide)
private def m155 : Value sourceTheory.sig := .app "pair" [m29, m154] (by decide)
private def m156 : Value sourceTheory.sig := .pub "?rcP_sig.1"
private def m157 : Value sourceTheory.sig := .app "pair" [m155, m156] (by decide)
private def m158 : Value sourceTheory.sig := .app "pair" [m19, m157] (by decide)
private def m159 : Value sourceTheory.sig := .app "pair" [m148, m158] (by decide)
private def m160 : Value sourceTheory.sig := .app "pair" [m88, m159] (by decide)
private def m161 : Value sourceTheory.sig := .app "pair" [m87, m160] (by decide)
private def m162 : Value sourceTheory.sig := .app "pair" [m86, m161] (by decide)
private def m163 : Value sourceTheory.sig := .pub "LogAttest"
private def m164 : Value sourceTheory.sig := .app "h" [m143] (by decide)
private def m165 : Value sourceTheory.sig := .app "pair" [m74, m164] (by decide)
private def m166 : Value sourceTheory.sig := .app "pair" [m88, m165] (by decide)
private def m167 : Value sourceTheory.sig := .app "pair" [m87, m166] (by decide)
private def m168 : Value sourceTheory.sig := .app "pair" [m86, m167] (by decide)
private def m169 : Value sourceTheory.sig := .app "pair" [m72, m168] (by decide)
private def m170 : Value sourceTheory.sig := .app "pair" [m87, m169] (by decide)
private def m171 : Value sourceTheory.sig := .app "h" [m170] (by decide)
private def m172 : Value sourceTheory.sig := .app "pair" [m163, m171] (by decide)
private def m173 : Value sourceTheory.sig := .app "sign" [m172, m82] (by decide)
private def m174 : Value sourceTheory.sig := .app "pair" [m88, m169] (by decide)
private def m175 : Value sourceTheory.sig := .app "h" [m174] (by decide)
private def m176 : Value sourceTheory.sig := .app "pair" [m163, m175] (by decide)
private def m177 : Value sourceTheory.sig := .app "sign" [m176, m84] (by decide)
private def m178 : Value sourceTheory.sig := .app "pair" [m173, m177] (by decide)
private def m179 : Value sourceTheory.sig := .app "pair" [m86, m178] (by decide)
private def m180 : Value sourceTheory.sig := .app "pair" [m88, m179] (by decide)
private def m181 : Value sourceTheory.sig := .app "pair" [m87, m180] (by decide)
private def m182 : Value sourceTheory.sig := .pub "DTAdd"
private def m183 : Value sourceTheory.sig := .app "pair" [m169, m178] (by decide)
private def m184 : Value sourceTheory.sig := .app "pair" [m87, m183] (by decide)
private def m185 : Value sourceTheory.sig := .app "pair" [m182, m184] (by decide)
private def m186 : Value sourceTheory.sig := .app "sign" [m185, m80] (by decide)
private def m187 : Value sourceTheory.sig := .app "pair" [m185, m186] (by decide)
private def m188 : Value sourceTheory.sig := .app "pair" [m87, m187] (by decide)
private def m189 : Value sourceTheory.sig := .app "pair" [m86, m188] (by decide)
private def m190 : Value sourceTheory.sig := .app "pair" [m74, m46] (by decide)
private def m191 : Value sourceTheory.sig := .app "pair" [m44, m190] (by decide)
private def m192 : Value sourceTheory.sig := .app "pair" [m164, m48] (by decide)
private def m193 : Value sourceTheory.sig := .app "pair" [m74, m192] (by decide)
private def m194 : Value sourceTheory.sig := .app "pair" [m42, m193] (by decide)
private def m195 : Value sourceTheory.sig := .app "pair" [m43, m191] (by decide)
private def m196 : Value sourceTheory.sig := .app "pair" [m22, m195] (by decide)
private def m197 : Value sourceTheory.sig := .app "pair" [m42, m196] (by decide)
private def m198 : Value sourceTheory.sig := .app "pair" [m197, m18] (by decide)
private def m199 : Value sourceTheory.sig := .app "sign" [m198, m54] (by decide)
private def m200 : Value sourceTheory.sig := .app "sign" [m198, m56] (by decide)
private def m201 : Value sourceTheory.sig := .app "pair" [m41, m59] (by decide)
private def m202 : Value sourceTheory.sig := .app "pair" [m9, m201] (by decide)
private def m203 : Value sourceTheory.sig := .app "pair" [m39, m202] (by decide)
private def m204 : Value sourceTheory.sig := .app "pair" [m20, m203] (by decide)
private def m205 : Value sourceTheory.sig := .app "pair" [m104, m204] (by decide)
private def m206 : Value sourceTheory.sig := .app "pair" [m77, m205] (by decide)
private def m207 : Value sourceTheory.sig := .app "pair" [m139, m206] (by decide)
private def m208 : Value sourceTheory.sig := .app "sign" [m207, m52] (by decide)
private def m209 : Value sourceTheory.sig := .app "pair" [m207, m208] (by decide)
private def m210 : Value sourceTheory.sig := .app "pair" [m61, m209] (by decide)
private def m211 : Value sourceTheory.sig := .app "pair" [m60, m210] (by decide)
private def m212 : Value sourceTheory.sig := .app "pair" [m59, m211] (by decide)
private def m213 : Value sourceTheory.sig := .pub "$L1_P.3"
private def m214 : Value sourceTheory.sig := .pub "$L2_P.3"
private def m215 : Value sourceTheory.sig := .app "pair" [m213, m214] (by decide)
private def m216 : Value sourceTheory.sig := .app "pair" [m29, m215] (by decide)
private def m217 : Value sourceTheory.sig := .pub "?rcP_sig.3"
private def m218 : Value sourceTheory.sig := .app "pair" [m216, m217] (by decide)
private def m219 : Value sourceTheory.sig := .app "pair" [m19, m218] (by decide)
private def m220 : Value sourceTheory.sig := .app "pair" [m209, m219] (by decide)
private def m221 : Value sourceTheory.sig := .app "pair" [m61, m220] (by decide)
private def m222 : Value sourceTheory.sig := .app "pair" [m60, m221] (by decide)
private def m223 : Value sourceTheory.sig := .app "pair" [m59, m222] (by decide)
private def m224 : Value sourceTheory.sig := .app "h" [m204] (by decide)
private def m225 : Value sourceTheory.sig := .app "pair" [m39, m224] (by decide)
private def m226 : Value sourceTheory.sig := .app "pair" [m61, m225] (by decide)
private def m227 : Value sourceTheory.sig := .app "pair" [m60, m226] (by decide)
private def m228 : Value sourceTheory.sig := .app "pair" [m59, m227] (by decide)
private def m229 : Value sourceTheory.sig := .app "pair" [m18, m228] (by decide)
private def m230 : Value sourceTheory.sig := .app "pair" [m60, m229] (by decide)
private def m231 : Value sourceTheory.sig := .app "h" [m230] (by decide)
private def m232 : Value sourceTheory.sig := .app "pair" [m163, m231] (by decide)
private def m233 : Value sourceTheory.sig := .app "sign" [m232, m54] (by decide)
private def m234 : Value sourceTheory.sig := .app "pair" [m61, m229] (by decide)
private def m235 : Value sourceTheory.sig := .app "h" [m234] (by decide)
private def m236 : Value sourceTheory.sig := .app "pair" [m163, m235] (by decide)
private def m237 : Value sourceTheory.sig := .app "sign" [m236, m56] (by decide)
private def m238 : Value sourceTheory.sig := .app "pair" [m233, m237] (by decide)
private def m239 : Value sourceTheory.sig := .app "pair" [m59, m238] (by decide)
private def m240 : Value sourceTheory.sig := .app "pair" [m61, m239] (by decide)
private def m241 : Value sourceTheory.sig := .app "pair" [m60, m240] (by decide)
private def m242 : Value sourceTheory.sig := .app "pair" [m229, m238] (by decide)
private def m243 : Value sourceTheory.sig := .app "pair" [m60, m242] (by decide)
private def m244 : Value sourceTheory.sig := .app "pair" [m182, m243] (by decide)
private def m245 : Value sourceTheory.sig := .app "sign" [m244, m52] (by decide)
private def m246 : Value sourceTheory.sig := .app "pair" [m244, m245] (by decide)
private def m247 : Value sourceTheory.sig := .app "pair" [m60, m246] (by decide)
private def m248 : Value sourceTheory.sig := .app "pair" [m59, m247] (by decide)
private def m249 : Value sourceTheory.sig := .pub "LogCfm"
private def m250 : Value sourceTheory.sig := .app "h" [m169] (by decide)
private def m251 : Value sourceTheory.sig := .app "pair" [m87, m250] (by decide)
private def m252 : Value sourceTheory.sig := .app "pair" [m249, m251] (by decide)
private def m253 : Value sourceTheory.sig := .app "sign" [m252, m82] (by decide)
private def m254 : Value sourceTheory.sig := .app "pair" [m252, m253] (by decide)
private def m255 : Value sourceTheory.sig := .app "pair" [m86, m254] (by decide)
private def m256 : Value sourceTheory.sig := .app "pair" [m87, m255] (by decide)
private def m257 : Value sourceTheory.sig := .app "pair" [m143, m89] (by decide)
private def m258 : Value sourceTheory.sig := .app "sign" [m257, m80] (by decide)
private def m259 : Value sourceTheory.sig := .app "pair" [m257, m258] (by decide)
private def m260 : Value sourceTheory.sig := .app "pair" [m19, m259] (by decide)
private def m261 : Value sourceTheory.sig := .app "pair" [m2, m260] (by decide)
private def m262 : Value sourceTheory.sig := .app "pair" [m86, m261] (by decide)
private def m263 : Value sourceTheory.sig := .app "pair" [m177, m254] (by decide)
private def m264 : Value sourceTheory.sig := .app "pair" [m173, m263] (by decide)
private def m265 : Value sourceTheory.sig := .app "pair" [m260, m264] (by decide)
private def m266 : Value sourceTheory.sig := .app "pair" [m2, m265] (by decide)
private def m267 : Value sourceTheory.sig := .app "pair" [m86, m266] (by decide)
private def m268 : Value sourceTheory.sig := .app "h" [m229] (by decide)
private def m269 : Value sourceTheory.sig := .app "pair" [m60, m268] (by decide)
private def m270 : Value sourceTheory.sig := .app "pair" [m249, m269] (by decide)
private def m271 : Value sourceTheory.sig := .app "sign" [m270, m54] (by decide)
private def m272 : Value sourceTheory.sig := .app "pair" [m270, m271] (by decide)
private def m273 : Value sourceTheory.sig := .app "pair" [m59, m272] (by decide)
private def m274 : Value sourceTheory.sig := .app "pair" [m60, m273] (by decide)
private def m275 : Value sourceTheory.sig := .app "pair" [m204, m62] (by decide)
private def m276 : Value sourceTheory.sig := .app "sign" [m275, m52] (by decide)
private def m277 : Value sourceTheory.sig := .app "pair" [m275, m276] (by decide)
private def m278 : Value sourceTheory.sig := .app "pair" [m19, m277] (by decide)
private def m279 : Value sourceTheory.sig := .app "pair" [m9, m278] (by decide)
private def m280 : Value sourceTheory.sig := .app "pair" [m59, m279] (by decide)
private def m281 : Value sourceTheory.sig := .app "pair" [m237, m272] (by decide)
private def m282 : Value sourceTheory.sig := .app "pair" [m233, m281] (by decide)
private def m283 : Value sourceTheory.sig := .app "pair" [m278, m282] (by decide)
private def m284 : Value sourceTheory.sig := .app "pair" [m9, m283] (by decide)
private def m285 : Value sourceTheory.sig := .app "pair" [m59, m284] (by decide)
private def m286 : Value sourceTheory.sig := .app "verify" [m70, m69, m41] (by decide)
private def m287 : Value sourceTheory.sig := .app "true" [] (by decide)
private def m288 : Value sourceTheory.sig := .app "verify" [m97, m96, m76] (by decide)
private def m289 : Value sourceTheory.sig := .app "verify" [m104, m103, m24] (by decide)
private def m290 : Value sourceTheory.sig := .app "verify" [m110, m109, m24] (by decide)
private def m291 : Value sourceTheory.sig := .app "verify" [m137, m136, m83] (by decide)
private def m292 : Value sourceTheory.sig := .app "verify" [m138, m136, m85] (by decide)
private def m293 : Value sourceTheory.sig := .app "verify" [m147, m146, m81] (by decide)
private def m294 : Value sourceTheory.sig := .app "verify" [m173, m172, m83] (by decide)
private def m295 : Value sourceTheory.sig := .app "verify" [m177, m176, m85] (by decide)
private def m296 : Value sourceTheory.sig := .app "verify" [m186, m185, m81] (by decide)
private def m297 : Value sourceTheory.sig := .app "verify" [m199, m198, m55] (by decide)
private def m298 : Value sourceTheory.sig := .app "verify" [m200, m198, m57] (by decide)
private def m299 : Value sourceTheory.sig := .app "verify" [m208, m207, m53] (by decide)
private def m300 : Value sourceTheory.sig := .app "verify" [m233, m232, m55] (by decide)
private def m301 : Value sourceTheory.sig := .app "verify" [m237, m236, m57] (by decide)
private def m302 : Value sourceTheory.sig := .app "verify" [m245, m244, m53] (by decide)
private def m303 : Value sourceTheory.sig := .app "verify" [m253, m252, m83] (by decide)
private def m304 : Value sourceTheory.sig := .app "verify" [m258, m257, m81] (by decide)
private def m305 : Value sourceTheory.sig := .app "verify" [m271, m270, m55] (by decide)
private def m306 : Value sourceTheory.sig := .app "verify" [m276, m275, m53] (by decide)
private def m307 : Value sourceTheory.sig := .pub "Role_Zone"
private def m308 : Value sourceTheory.sig := .pub "Role_CA"
private def m309 : Value sourceTheory.sig := .pub "Role_Logger"
private def m310 : Value sourceTheory.sig := .pub "Child_Init"
private def m311 : Value sourceTheory.sig := .app "pair" [m310, m40] (by decide)
private def m312 : Value sourceTheory.sig := .pub "Child_Init_Select_T1_Y"
private def m313 : Value sourceTheory.sig := .pub "Parent_Init"
private def m314 : Value sourceTheory.sig := .pub "Child_Key_Registered"
private def m315 : Value sourceTheory.sig := .app "pair" [m314, m39] (by decide)
private def m316 : Value sourceTheory.sig := .pub "DT_Global_Init_Log"
private def m317 : Value sourceTheory.sig := .pub "CA_Init"
private def m318 : Value sourceTheory.sig := .app "pair" [m317, m52] (by decide)
private def m319 : Value sourceTheory.sig := .app "pair" [m310, m75] (by decide)
private def m320 : Value sourceTheory.sig := .app "pair" [m314, m74] (by decide)
private def m321 : Value sourceTheory.sig := .pub "Logger_Init"
private def m322 : Value sourceTheory.sig := .app "pair" [m321, m54] (by decide)
private def m323 : Value sourceTheory.sig := .app "pair" [m321, m56] (by decide)
private def m324 : Value sourceTheory.sig := .app "pair" [m317, m80] (by decide)
private def m325 : Value sourceTheory.sig := .app "pair" [m321, m82] (by decide)
private def m326 : Value sourceTheory.sig := .app "pair" [m321, m84] (by decide)
private def m327 : Value sourceTheory.sig := .pub "CA_Preissuance_1"
private def m328 : Value sourceTheory.sig := .app "pair" [m327, m18] (by decide)
private def m329 : Value sourceTheory.sig := .app "pair" [m327, m72] (by decide)
private def m330 : Value sourceTheory.sig := .pub "DSP_Retrieval"
private def m331 : Value sourceTheory.sig := .fresh 119
private def m332 : Value sourceTheory.sig := .app "pair" [m330, m331] (by decide)
private def m333 : Value sourceTheory.sig := .pub "CA_Preissuance_2"
private def m334 : Value sourceTheory.sig := .app "pair" [m333, m72] (by decide)
private def m335 : Value sourceTheory.sig := .pub "Logger_Attest"
private def m336 : Value sourceTheory.sig := .app "pair" [m335, m72] (by decide)
private def m337 : Value sourceTheory.sig := .pub "CA_Request_Logging"
private def m338 : Value sourceTheory.sig := .app "pair" [m337, m72] (by decide)
private def m339 : Value sourceTheory.sig := .pub "DT_Aggregate_T0"
private def m340 : Value sourceTheory.sig := .pub "Logger_Confirm"
private def m341 : Value sourceTheory.sig := .app "pair" [m340, m72] (by decide)
private def m342 : Value sourceTheory.sig := .fresh 113
private def m343 : Value sourceTheory.sig := .app "pair" [m330, m342] (by decide)
private def m344 : Value sourceTheory.sig := .app "pair" [m333, m18] (by decide)
private def m345 : Value sourceTheory.sig := .app "pair" [m335, m18] (by decide)
private def m346 : Value sourceTheory.sig := .app "pair" [m337, m18] (by decide)
private def m347 : Value sourceTheory.sig := .pub "DT_Aggregate_T1"
private def m348 : Value sourceTheory.sig := .app "pair" [m340, m18] (by decide)
private def m349 : Value sourceTheory.sig := .pub "CA_Issuance"
private def m350 : Value sourceTheory.sig := .app "pair" [m349, m72] (by decide)
private def m351 : Value sourceTheory.sig := .pub "Child_Accept"
private def m352 : Value sourceTheory.sig := .app "pair" [m351, m72] (by decide)
private def m353 : Value sourceTheory.sig := .app "pair" [m349, m18] (by decide)
private def m354 : Value sourceTheory.sig := .app "pair" [m351, m18] (by decide)

private def rep : Representatives sourceTheory.sig.equations :=
  (GroundAC.extend (RootReducer.pairing (by decide +kernel) (by decide +kernel))
    "union" (by decide +kernel) (by decide +kernel) 32
    GroundAC.ordered).representatives

private def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "$P",
    publicName sourceTheory "$C",
    publicName sourceTheory "?apv",
    publicName sourceTheory "?rcP",
    construct sourceTheory "pair" [m0, m1] (by decide +kernel),
    construct sourceTheory "pair" [m2, m3] (by decide +kernel),
    construct sourceTheory "pair" [m4, m5] (by decide +kernel),
    send sourceTheory m6,
    publicName sourceTheory "$C.1",
    publicName sourceTheory "?apv.1",
    publicName sourceTheory "?rcP.1",
    construct sourceTheory "pair" [m7, m8] (by decide +kernel),
    construct sourceTheory "pair" [m9, m10] (by decide +kernel),
    construct sourceTheory "pair" [m4, m11] (by decide +kernel),
    send sourceTheory m12,
    fresh sourceTheory 4,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 4)],
        publicNames := [("A", "$CA")] },
    fresh sourceTheory 9,
    -- Child_Init
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("zskC", 9)],
        publicNames := [("C", "$C.1")] },
    -- Child_Init_Select_T1_Y
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("zskC", 9)],
        publicNames := [("C", "$C.1")] },
    fresh sourceTheory 16,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 16)],
        publicNames := [("A", "$CA.2")] },
    fresh sourceTheory 21,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 21)],
        publicNames := [("A", "$L1.2")] },
    fresh sourceTheory 26,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 26)],
        publicNames := [("A", "$L2.2")] },
    fresh sourceTheory 31,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 31)],
        publicNames := [("A", "$L1")] },
    fresh sourceTheory 36,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 36)],
        publicNames := [("A", "$L2")] },
    fresh sourceTheory 41,
    -- Parent_Init
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("skCA", 4), ("zskP", 41)],
        messages := [("pkL1", m14), ("pkL2", m16)],
        publicNames := [("CA", "$CA"), ("L1", "$L1"), ("L2", "$L2"), ("P", "$P")] },
    -- Parent_ChildRegister
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("zskP", 41)],
        messages := [("epoch", m18), ("rcP", m37), ("zone", m39), ("zpkC", m41)],
        publicNames := [("C", "$C.1"), ("P", "$P")] },
    -- DT_Global_Init_Log
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
        messages := [("dsum_P", m51)] },
    -- Child_Submit_SDR
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("zskC", 9)],
        messages := [("epoch", m18), ("pkCA", m53), ("pkL1", m55), ("pkL2", m57), ("zone", m39), ("zpkP", m24)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.2"), ("L1", "$L1.2"), ("L2", "$L2.2"), ("P", "$P")] },
    -- Child_Send_Approved_SDR
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("zskC", 9)],
        messages := [("apv", m7), ("epoch", m18), ("rcP", m8), ("sdr_sig", m70), ("zone", m39), ("zpkC", m41), ("zpkP", m24)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.2"), ("L1", "$L1.2"), ("L2", "$L2.2"), ("P", "$P")] },
    -- CA_Init
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("skCA", 16)],
        publicNames := [("CA", "$CA.2")] },
    fresh sourceTheory 62,
    -- Child_Init
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("zskC", 62)],
        publicNames := [("C", "$C")] },
    -- Child_Init_Select_T0_X
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("zskC", 62)],
        publicNames := [("C", "$C")] },
    -- Parent_ChildRegister
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("zskP", 41)],
        messages := [("epoch", m72), ("rcP", m37), ("zone", m74), ("zpkC", m76)],
        publicNames := [("C", "$C"), ("P", "$P")] },
    -- Logger_Init
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("skL", 21)],
        publicNames := [("L", "$L1.2")] },
    -- Logger_Init
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("skL", 26)],
        publicNames := [("L", "$L2.2")] },
    fresh sourceTheory 75,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 75)],
        publicNames := [("A", "$CA.1")] },
    -- CA_Init
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("skCA", 75)],
        publicNames := [("CA", "$CA.1")] },
    fresh sourceTheory 82,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 82)],
        publicNames := [("A", "$L1.1")] },
    -- Logger_Init
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("skL", 82)],
        publicNames := [("L", "$L1.1")] },
    observe sourceTheory m79,
    send sourceTheory m79,
    -- Parent_Approve_SDR
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("zskP", 41)],
        messages := [("epoch", m18), ("rcP", m37), ("sdr_sig", m70), ("zone", m39), ("zpkC", m41)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.2"), ("L1", "$L1.2"), ("L2", "$L2.2"), ("P", "$P")] },
    fresh sourceTheory 94,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 94)],
        publicNames := [("A", "$L2.1")] },
    -- Logger_Init
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("skL", 94)],
        publicNames := [("L", "$L2.1")] },
    -- Child_Submit_SDR
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("zskC", 62)],
        messages := [("epoch", m72), ("pkCA", m81), ("pkL1", m83), ("pkL2", m85), ("zone", m74), ("zpkP", m24)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    -- Child_Send_Approved_SDR
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("zskC", 62)],
        messages := [("apv", m0), ("epoch", m72), ("rcP", m1), ("sdr_sig", m97), ("zone", m74), ("zpkC", m76), ("zpkP", m24)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    observe sourceTheory m100,
    send sourceTheory m100,
    -- Parent_Approve_SDR
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("zskP", 41)],
        messages := [("epoch", m72), ("rcP", m37), ("sdr_sig", m97), ("zone", m74), ("zpkC", m76)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    publicName sourceTheory "$CA.2",
    construct sourceTheory "snd" [m79] (by decide +kernel),
    construct sourceTheory "snd" [m78] (by decide +kernel),
    observe sourceTheory m107,
    construct sourceTheory "snd" [m107] (by decide +kernel),
    construct sourceTheory "snd" [m106] (by decide +kernel),
    construct sourceTheory "fst" [m105] (by decide +kernel),
    publicName sourceTheory "RCert",
    observe sourceTheory m113,
    construct sourceTheory "snd" [m113] (by decide +kernel),
    construct sourceTheory "snd" [m112] (by decide +kernel),
    construct sourceTheory "snd" [m111] (by decide +kernel),
    construct sourceTheory "snd" [m37] (by decide +kernel),
    construct sourceTheory "fst" [m36] (by decide +kernel),
    construct sourceTheory "fst" [m33] (by decide +kernel),
    publicName sourceTheory "$L1_P.2",
    publicName sourceTheory "$L2_P.2",
    construct sourceTheory "pair" [m114, m115] (by decide +kernel),
    construct sourceTheory "pair" [m29, m116] (by decide +kernel),
    publicName sourceTheory "?rcP_sig.2",
    construct sourceTheory "pair" [m117, m118] (by decide +kernel),
    construct sourceTheory "pair" [m19, m119] (by decide +kernel),
    construct sourceTheory "pair" [m104, m120] (by decide +kernel),
    construct sourceTheory "pair" [m77, m121] (by decide +kernel),
    construct sourceTheory "pair" [m59, m122] (by decide +kernel),
    construct sourceTheory "pair" [m9, m123] (by decide +kernel),
    send sourceTheory m124,
    fresh sourceTheory 113,
    -- CA_Preissuance_1
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("dsrid", 113), ("skCA", 16)],
        messages := [("apv", m104), ("epoch", m18), ("rcP", m120), ("sdr_sig", m70), ("zone", m39), ("zpkC", m41), ("zpkP", m24)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.2"), ("L1", "$L1.2"), ("L2", "$L2.2"), ("P", "$P")] },
    publicName sourceTheory "$CA.1",
    construct sourceTheory "snd" [m100] (by decide +kernel),
    construct sourceTheory "snd" [m99] (by decide +kernel),
    construct sourceTheory "fst" [m111] (by decide +kernel),
    publicName sourceTheory "$L1_P",
    publicName sourceTheory "$L2_P",
    construct sourceTheory "pair" [m125, m126] (by decide +kernel),
    construct sourceTheory "pair" [m29, m127] (by decide +kernel),
    publicName sourceTheory "?rcP_sig",
    construct sourceTheory "pair" [m128, m129] (by decide +kernel),
    construct sourceTheory "pair" [m19, m130] (by decide +kernel),
    construct sourceTheory "pair" [m110, m131] (by decide +kernel),
    construct sourceTheory "pair" [m98, m132] (by decide +kernel),
    construct sourceTheory "pair" [m86, m133] (by decide +kernel),
    construct sourceTheory "pair" [m2, m134] (by decide +kernel),
    send sourceTheory m135,
    fresh sourceTheory 119,
    -- CA_Preissuance_1
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("dsrid", 119), ("skCA", 75)],
        messages := [("apv", m110), ("epoch", m72), ("rcP", m131), ("sdr_sig", m97), ("zone", m74), ("zpkC", m76), ("zpkP", m24)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    -- DSP_Retrieval
    GroundBindings.protocolStep sourceTheory 33 (by decide) {
        fresh := [("dsrid", 119), ("skL1", 82), ("skL2", 94)],
        messages := [("dlgts", m48), ("epoch", m72), ("htbs", m43), ("rest", m45), ("zone", m22)],
        publicNames := [("Client", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1")] },
    -- CA_Preissuance_2
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
        fresh := [("dsrid", 119), ("skCA", 75)],
        messages := [("apv", m110), ("dlgt1", m46), ("dlgt2", m46), ("dsp_sig1", m137), ("dsp_sig2", m138), ("epoch", m72), ("htbsP", m43), ("pkL1", m83), ("pkL2", m85), ("rcP_sig", m129), ("sdr_sig", m97), ("tbsP", m29), ("zone", m74), ("zpkC", m76)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L1_P", "$L1_P"), ("L2", "$L2.1"), ("L2_P", "$L2_P"), ("P", "$P")] },
    publicName sourceTheory "$L1.1",
    publicName sourceTheory "$L2.1",
    observe sourceTheory m151,
    construct sourceTheory "snd" [m151] (by decide +kernel),
    construct sourceTheory "snd" [m150] (by decide +kernel),
    construct sourceTheory "snd" [m149] (by decide +kernel),
    publicName sourceTheory "$L1_P.1",
    publicName sourceTheory "$L2_P.1",
    construct sourceTheory "pair" [m152, m153] (by decide +kernel),
    construct sourceTheory "pair" [m29, m154] (by decide +kernel),
    publicName sourceTheory "?rcP_sig.1",
    construct sourceTheory "pair" [m155, m156] (by decide +kernel),
    construct sourceTheory "pair" [m19, m157] (by decide +kernel),
    construct sourceTheory "pair" [m148, m158] (by decide +kernel),
    construct sourceTheory "pair" [m88, m159] (by decide +kernel),
    construct sourceTheory "pair" [m87, m160] (by decide +kernel),
    construct sourceTheory "pair" [m86, m161] (by decide +kernel),
    send sourceTheory m162,
    -- Logger_Attest
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("skL1", 82), ("skL2", 94)],
        messages := [("apv", m110), ("dlgt1", m46), ("dlgt2", m46), ("epoch", m72), ("hrcp", m43), ("pkCA", m81), ("prl_sig", m147), ("rcP_sig", m156), ("rest", m45), ("sdr_sig", m97), ("tbsP", m29), ("zone", m74), ("zpkC", m76), ("zpkP", m24)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L1_P", "$L1_P.1"), ("L2", "$L2.1"), ("L2_P", "$L2_P.1"), ("P", "$P")] },
    observe sourceTheory m181,
    send sourceTheory m181,
    -- CA_Request_Logging
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("skCA", 75)],
        messages := [("att1", m173), ("att2", m177), ("epoch", m72), ("pkL1", m83), ("pkL2", m85), ("sdr_sig", m97), ("tbsrc", m143), ("zone", m74), ("zpkC", m76)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    observe sourceTheory m189,
    construct sourceTheory "snd" [m189] (by decide +kernel),
    send sourceTheory m188,
    send sourceTheory m189,
    -- DT_Aggregate_T0_New
    GroundBindings.protocolStep sourceTheory 34 (by decide) {
        messages := [("att1", m173), ("att2", m177), ("htbs", m164), ("htbsP", m43), ("lreq_sig", m186), ("pkCA", m81), ("pkL1", m83), ("pkL2", m85), ("zone", m74)],
        publicNames := [("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1")] },
    -- Logger_Confirm
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
        fresh := [("skL1", 82)],
        messages := [("att1", m173), ("att2", m177), ("epoch", m72), ("htbs", m164), ("lreq_sig", m186), ("pkCA", m81), ("pkL1", m83), ("pkL2", m85), ("zone", m74)],
        publicNames := [("C", "$C.2"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P.2")] },
    -- DSP_Retrieval
    GroundBindings.protocolStep sourceTheory 33 (by decide) {
        fresh := [("dsrid", 113), ("skL1", 21), ("skL2", 26)],
        messages := [("dlgts", m191), ("epoch", m18), ("htbs", m43), ("rest", m194), ("zone", m22)],
        publicNames := [("Client", "$CA.2"), ("L1", "$L1.2"), ("L2", "$L2.2")] },
    -- CA_Preissuance_2
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
        fresh := [("dsrid", 113), ("skCA", 16)],
        messages := [("apv", m104), ("dlgt1", m74), ("dlgt2", m46), ("dsp_sig1", m199), ("dsp_sig2", m200), ("epoch", m18), ("htbsP", m43), ("pkL1", m55), ("pkL2", m57), ("rcP_sig", m118), ("sdr_sig", m70), ("tbsP", m29), ("zone", m39), ("zpkC", m41)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.2"), ("L1", "$L1.2"), ("L1_P", "$L1_P.2"), ("L2", "$L2.2"), ("L2_P", "$L2_P.2"), ("P", "$P")] },
    publicName sourceTheory "$L1.2",
    publicName sourceTheory "$L2.2",
    observe sourceTheory m212,
    construct sourceTheory "snd" [m212] (by decide +kernel),
    construct sourceTheory "snd" [m211] (by decide +kernel),
    construct sourceTheory "snd" [m210] (by decide +kernel),
    publicName sourceTheory "$L1_P.3",
    publicName sourceTheory "$L2_P.3",
    construct sourceTheory "pair" [m213, m214] (by decide +kernel),
    construct sourceTheory "pair" [m29, m215] (by decide +kernel),
    publicName sourceTheory "?rcP_sig.3",
    construct sourceTheory "pair" [m216, m217] (by decide +kernel),
    construct sourceTheory "pair" [m19, m218] (by decide +kernel),
    construct sourceTheory "pair" [m209, m219] (by decide +kernel),
    construct sourceTheory "pair" [m61, m220] (by decide +kernel),
    construct sourceTheory "pair" [m60, m221] (by decide +kernel),
    construct sourceTheory "pair" [m59, m222] (by decide +kernel),
    send sourceTheory m223,
    -- Logger_Attest
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("skL1", 21), ("skL2", 26)],
        messages := [("apv", m104), ("dlgt1", m74), ("dlgt2", m46), ("epoch", m18), ("hrcp", m43), ("pkCA", m53), ("prl_sig", m208), ("rcP_sig", m217), ("rest", m194), ("sdr_sig", m70), ("tbsP", m29), ("zone", m39), ("zpkC", m41), ("zpkP", m24)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.2"), ("L1", "$L1.2"), ("L1_P", "$L1_P.3"), ("L2", "$L2.2"), ("L2_P", "$L2_P.3"), ("P", "$P")] },
    observe sourceTheory m241,
    send sourceTheory m241,
    -- CA_Request_Logging
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("skCA", 16)],
        messages := [("att1", m233), ("att2", m237), ("epoch", m18), ("pkL1", m55), ("pkL2", m57), ("sdr_sig", m70), ("tbsrc", m204), ("zone", m39), ("zpkC", m41)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.2"), ("L1", "$L1.2"), ("L2", "$L2.2"), ("P", "$P")] },
    observe sourceTheory m248,
    construct sourceTheory "snd" [m248] (by decide +kernel),
    send sourceTheory m247,
    send sourceTheory m248,
    -- DT_Aggregate_T1_New
    GroundBindings.protocolStep sourceTheory 35 (by decide) {
        messages := [("att1", m233), ("att2", m237), ("existing_dlgt", m74), ("htbs", m224), ("htbsC", m164), ("htbsP", m43), ("lreq_sig", m245), ("pkCA", m53), ("pkL1", m55), ("pkL2", m57), ("zone", m39)],
        publicNames := [("CA", "$CA.2"), ("L1", "$L1.2"), ("L2", "$L2.2")] },
    -- Logger_Confirm
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
        fresh := [("skL1", 21)],
        messages := [("att1", m233), ("att2", m237), ("epoch", m18), ("htbs", m224), ("lreq_sig", m245), ("pkCA", m53), ("pkL1", m55), ("pkL2", m57), ("zone", m39)],
        publicNames := [("C", "$C.3"), ("CA", "$CA.2"), ("L1", "$L1.2"), ("L2", "$L2.2"), ("P", "$P.4")] },
    observe sourceTheory m256,
    send sourceTheory m256,
    -- CA_Issuance
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
        fresh := [("skCA", 75)],
        messages := [("att1", m173), ("att2", m177), ("epoch", m72), ("hnds", m250), ("htbs", m164), ("lcfm_sig", m253), ("lreq", m187), ("pkL1", m83), ("zone", m74), ("zpkC", m76)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P.1")] },
    observe sourceTheory m262,
    construct sourceTheory "snd" [m262] (by decide +kernel),
    construct sourceTheory "snd" [m261] (by decide +kernel),
    construct sourceTheory "snd" [m181] (by decide +kernel),
    construct sourceTheory "snd" [m180] (by decide +kernel),
    construct sourceTheory "snd" [m179] (by decide +kernel),
    construct sourceTheory "fst" [m178] (by decide +kernel),
    construct sourceTheory "snd" [m178] (by decide +kernel),
    construct sourceTheory "snd" [m256] (by decide +kernel),
    construct sourceTheory "snd" [m255] (by decide +kernel),
    construct sourceTheory "pair" [m177, m254] (by decide +kernel),
    construct sourceTheory "pair" [m173, m263] (by decide +kernel),
    construct sourceTheory "pair" [m260, m264] (by decide +kernel),
    construct sourceTheory "pair" [m2, m265] (by decide +kernel),
    construct sourceTheory "pair" [m86, m266] (by decide +kernel),
    send sourceTheory m267,
    -- Child_Accept
    GroundBindings.protocolStep sourceTheory 21 (by decide) {
        fresh := [("zskC", 62)],
        messages := [("att1", m173), ("att2", m177), ("epoch", m72), ("hnds", m250), ("lcfm_sig", m253), ("logged_htbs", m164), ("pkCA", m81), ("pkL1", m83), ("pkL2", m85), ("rcert_sig", m258), ("sdr_sig", m97), ("zone", m74), ("zpkC", m76)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    observe sourceTheory m274,
    send sourceTheory m274,
    -- CA_Issuance
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
        fresh := [("skCA", 16)],
        messages := [("att1", m233), ("att2", m237), ("epoch", m18), ("hnds", m268), ("htbs", m224), ("lcfm_sig", m271), ("lreq", m246), ("pkL1", m55), ("zone", m39), ("zpkC", m41)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.2"), ("L1", "$L1.2"), ("L2", "$L2.2"), ("P", "$P.3")] },
    observe sourceTheory m280,
    construct sourceTheory "snd" [m280] (by decide +kernel),
    construct sourceTheory "snd" [m279] (by decide +kernel),
    construct sourceTheory "snd" [m241] (by decide +kernel),
    construct sourceTheory "snd" [m240] (by decide +kernel),
    construct sourceTheory "snd" [m239] (by decide +kernel),
    construct sourceTheory "fst" [m238] (by decide +kernel),
    construct sourceTheory "snd" [m238] (by decide +kernel),
    construct sourceTheory "snd" [m274] (by decide +kernel),
    construct sourceTheory "snd" [m273] (by decide +kernel),
    construct sourceTheory "pair" [m237, m272] (by decide +kernel),
    construct sourceTheory "pair" [m233, m281] (by decide +kernel),
    construct sourceTheory "pair" [m278, m282] (by decide +kernel),
    construct sourceTheory "pair" [m9, m283] (by decide +kernel),
    construct sourceTheory "pair" [m59, m284] (by decide +kernel),
    send sourceTheory m285,
    -- Child_Accept
    GroundBindings.protocolStep sourceTheory 21 (by decide) {
        fresh := [("zskC", 9)],
        messages := [("att1", m233), ("att2", m237), ("epoch", m18), ("hnds", m268), ("lcfm_sig", m271), ("logged_htbs", m224), ("pkCA", m53), ("pkL1", m55), ("pkL2", m57), ("rcert_sig", m276), ("sdr_sig", m70), ("zone", m39), ("zpkC", m41)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.2"), ("L1", "$L1.2"), ("L2", "$L2.2"), ("P", "$P")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_ChildKeyRegistered {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ChildKeyRegistered" xs q) :
    (q = 33 ∧ xs = [cls m18.term, cls m39.term, cls m4.term, cls m9.term, cls m41.term]) ∨
    (q = 41 ∧ xs = [cls m72.term, cls m74.term, cls m4.term, cls m2.term, cls m76.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(33, [m18.term, m39.term, m4.term, m9.term, m41.term]), (41, [m72.term, m74.term, m4.term, m2.term, m76.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_ChildRCertRequested {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ChildRCertRequested" xs q) :
    (q = 36 ∧ xs = [cls m18.term, cls m39.term, cls m4.term, cls m9.term, cls m40.term, cls m59.term, cls m60.term, cls m61.term]) ∨
    (q = 57 ∧ xs = [cls m72.term, cls m74.term, cls m4.term, cls m2.term, cls m75.term, cls m86.term, cls m87.term, cls m88.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(36, [m18.term, m39.term, m4.term, m9.term, m40.term, m59.term, m60.term, m61.term]), (57, [m72.term, m74.term, m4.term, m2.term, m75.term, m86.term, m87.term, m88.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_ChildZoneDelegated {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ChildZoneDelegated" xs q) :
    (q = 187 ∧ xs = [cls m72.term, cls m74.term, cls m4.term, cls m2.term, cls m75.term, cls m86.term, cls m87.term, cls m88.term]) ∨
    (q = 207 ∧ xs = [cls m18.term, cls m39.term, cls m4.term, cls m9.term, cls m40.term, cls m59.term, cls m60.term, cls m61.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(187, [m72.term, m74.term, m4.term, m2.term, m75.term, m86.term, m87.term, m88.term]), (207, [m18.term, m39.term, m4.term, m9.term, m40.term, m59.term, m60.term, m61.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_Eq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Eq" xs q) :
    (q = 52 ∧ xs = [cls m286.term, cls m287.term]) ∨
    (q = 60 ∧ xs = [cls m288.term, cls m287.term]) ∨
    (q = 89 ∧ xs = [cls m289.term, cls m287.term]) ∨
    (q = 89 ∧ xs = [cls m286.term, cls m287.term]) ∨
    (q = 107 ∧ xs = [cls m290.term, cls m287.term]) ∨
    (q = 107 ∧ xs = [cls m288.term, cls m287.term]) ∨
    (q = 109 ∧ xs = [cls m291.term, cls m287.term]) ∨
    (q = 109 ∧ xs = [cls m292.term, cls m287.term]) ∨
    (q = 109 ∧ xs = [cls m43.term, cls m43.term]) ∨
    (q = 128 ∧ xs = [cls m293.term, cls m287.term]) ∨
    (q = 128 ∧ xs = [cls m290.term, cls m287.term]) ∨
    (q = 128 ∧ xs = [cls m288.term, cls m287.term]) ∨
    (q = 128 ∧ xs = [cls m43.term, cls m43.term]) ∨
    (q = 131 ∧ xs = [cls m294.term, cls m287.term]) ∨
    (q = 131 ∧ xs = [cls m295.term, cls m287.term]) ∨
    (q = 136 ∧ xs = [cls m296.term, cls m287.term]) ∨
    (q = 136 ∧ xs = [cls m294.term, cls m287.term]) ∨
    (q = 136 ∧ xs = [cls m295.term, cls m287.term]) ∨
    (q = 137 ∧ xs = [cls m296.term, cls m287.term]) ∨
    (q = 137 ∧ xs = [cls m294.term, cls m287.term]) ∨
    (q = 137 ∧ xs = [cls m295.term, cls m287.term]) ∨
    (q = 139 ∧ xs = [cls m297.term, cls m287.term]) ∨
    (q = 139 ∧ xs = [cls m298.term, cls m287.term]) ∨
    (q = 139 ∧ xs = [cls m43.term, cls m43.term]) ∨
    (q = 158 ∧ xs = [cls m299.term, cls m287.term]) ∨
    (q = 158 ∧ xs = [cls m289.term, cls m287.term]) ∨
    (q = 158 ∧ xs = [cls m286.term, cls m287.term]) ∨
    (q = 158 ∧ xs = [cls m43.term, cls m43.term]) ∨
    (q = 161 ∧ xs = [cls m300.term, cls m287.term]) ∨
    (q = 161 ∧ xs = [cls m301.term, cls m287.term]) ∨
    (q = 166 ∧ xs = [cls m302.term, cls m287.term]) ∨
    (q = 166 ∧ xs = [cls m300.term, cls m287.term]) ∨
    (q = 166 ∧ xs = [cls m301.term, cls m287.term]) ∨
    (q = 167 ∧ xs = [cls m302.term, cls m287.term]) ∨
    (q = 167 ∧ xs = [cls m300.term, cls m287.term]) ∨
    (q = 167 ∧ xs = [cls m301.term, cls m287.term]) ∨
    (q = 170 ∧ xs = [cls m303.term, cls m287.term]) ∨
    (q = 170 ∧ xs = [cls m250.term, cls m250.term]) ∨
    (q = 187 ∧ xs = [cls m304.term, cls m287.term]) ∨
    (q = 187 ∧ xs = [cls m294.term, cls m287.term]) ∨
    (q = 187 ∧ xs = [cls m295.term, cls m287.term]) ∨
    (q = 187 ∧ xs = [cls m303.term, cls m287.term]) ∨
    (q = 187 ∧ xs = [cls m250.term, cls m250.term]) ∨
    (q = 187 ∧ xs = [cls m164.term, cls m164.term]) ∨
    (q = 190 ∧ xs = [cls m305.term, cls m287.term]) ∨
    (q = 190 ∧ xs = [cls m268.term, cls m268.term]) ∨
    (q = 207 ∧ xs = [cls m306.term, cls m287.term]) ∨
    (q = 207 ∧ xs = [cls m300.term, cls m287.term]) ∨
    (q = 207 ∧ xs = [cls m301.term, cls m287.term]) ∨
    (q = 207 ∧ xs = [cls m305.term, cls m287.term]) ∨
    (q = 207 ∧ xs = [cls m268.term, cls m268.term]) ∨
    (q = 207 ∧ xs = [cls m224.term, cls m224.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(52, [m286.term, m287.term]), (60, [m288.term, m287.term]), (89, [m289.term, m287.term]), (89, [m286.term, m287.term]), (107, [m290.term, m287.term]), (107, [m288.term, m287.term]), (109, [m291.term, m287.term]), (109, [m292.term, m287.term]), (109, [m43.term, m43.term]), (128, [m293.term, m287.term]), (128, [m290.term, m287.term]), (128, [m288.term, m287.term]), (128, [m43.term, m43.term]), (131, [m294.term, m287.term]), (131, [m295.term, m287.term]), (136, [m296.term, m287.term]), (136, [m294.term, m287.term]), (136, [m295.term, m287.term]), (137, [m296.term, m287.term]), (137, [m294.term, m287.term]), (137, [m295.term, m287.term]), (139, [m297.term, m287.term]), (139, [m298.term, m287.term]), (139, [m43.term, m43.term]), (158, [m299.term, m287.term]), (158, [m289.term, m287.term]), (158, [m286.term, m287.term]), (158, [m43.term, m43.term]), (161, [m300.term, m287.term]), (161, [m301.term, m287.term]), (166, [m302.term, m287.term]), (166, [m300.term, m287.term]), (166, [m301.term, m287.term]), (167, [m302.term, m287.term]), (167, [m300.term, m287.term]), (167, [m301.term, m287.term]), (170, [m303.term, m287.term]), (170, [m250.term, m250.term]), (187, [m304.term, m287.term]), (187, [m294.term, m287.term]), (187, [m295.term, m287.term]), (187, [m303.term, m287.term]), (187, [m250.term, m250.term]), (187, [m164.term, m164.term]), (190, [m305.term, m287.term]), (190, [m268.term, m268.term]), (207, [m306.term, m287.term]), (207, [m300.term, m287.term]), (207, [m301.term, m287.term]), (207, [m305.term, m287.term]), (207, [m268.term, m268.term]), (207, [m224.term, m224.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem possibilities_IsType {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "IsType" xs q) :
    (q = 19 ∧ xs = [cls m307.term, cls m9.term]) ∨
    (q = 32 ∧ xs = [cls m307.term, cls m4.term]) ∨
    (q = 32 ∧ xs = [cls m308.term, cls m25.term]) ∨
    (q = 32 ∧ xs = [cls m309.term, cls m30.term]) ∨
    (q = 32 ∧ xs = [cls m309.term, cls m31.term]) ∨
    (q = 35 ∧ xs = [cls m308.term, cls m59.term]) ∨
    (q = 35 ∧ xs = [cls m309.term, cls m60.term]) ∨
    (q = 35 ∧ xs = [cls m309.term, cls m61.term]) ∨
    (q = 37 ∧ xs = [cls m308.term, cls m59.term]) ∨
    (q = 39 ∧ xs = [cls m307.term, cls m2.term]) ∨
    (q = 42 ∧ xs = [cls m309.term, cls m60.term]) ∨
    (q = 43 ∧ xs = [cls m309.term, cls m61.term]) ∨
    (q = 46 ∧ xs = [cls m308.term, cls m86.term]) ∨
    (q = 49 ∧ xs = [cls m309.term, cls m87.term]) ∨
    (q = 52 ∧ xs = [cls m308.term, cls m59.term]) ∨
    (q = 52 ∧ xs = [cls m309.term, cls m60.term]) ∨
    (q = 52 ∧ xs = [cls m309.term, cls m61.term]) ∨
    (q = 55 ∧ xs = [cls m309.term, cls m88.term]) ∨
    (q = 56 ∧ xs = [cls m308.term, cls m86.term]) ∨
    (q = 56 ∧ xs = [cls m309.term, cls m87.term]) ∨
    (q = 56 ∧ xs = [cls m309.term, cls m88.term]) ∨
    (q = 60 ∧ xs = [cls m308.term, cls m86.term]) ∨
    (q = 60 ∧ xs = [cls m309.term, cls m87.term]) ∨
    (q = 60 ∧ xs = [cls m309.term, cls m88.term]) ∨
    (q = 89 ∧ xs = [cls m307.term, cls m9.term]) ∨
    (q = 89 ∧ xs = [cls m307.term, cls m4.term]) ∨
    (q = 89 ∧ xs = [cls m308.term, cls m59.term]) ∨
    (q = 89 ∧ xs = [cls m309.term, cls m60.term]) ∨
    (q = 89 ∧ xs = [cls m309.term, cls m61.term]) ∨
    (q = 107 ∧ xs = [cls m307.term, cls m2.term]) ∨
    (q = 107 ∧ xs = [cls m307.term, cls m4.term]) ∨
    (q = 107 ∧ xs = [cls m308.term, cls m86.term]) ∨
    (q = 107 ∧ xs = [cls m309.term, cls m87.term]) ∨
    (q = 107 ∧ xs = [cls m309.term, cls m88.term]) ∨
    (q = 108 ∧ xs = [cls m309.term, cls m87.term]) ∨
    (q = 108 ∧ xs = [cls m309.term, cls m88.term]) ∨
    (q = 128 ∧ xs = [cls m307.term, cls m2.term]) ∨
    (q = 128 ∧ xs = [cls m307.term, cls m4.term]) ∨
    (q = 128 ∧ xs = [cls m308.term, cls m86.term]) ∨
    (q = 128 ∧ xs = [cls m309.term, cls m87.term]) ∨
    (q = 128 ∧ xs = [cls m309.term, cls m88.term]) ∨
    (q = 136 ∧ xs = [cls m308.term, cls m86.term]) ∨
    (q = 136 ∧ xs = [cls m309.term, cls m87.term]) ∨
    (q = 136 ∧ xs = [cls m309.term, cls m88.term]) ∨
    (q = 138 ∧ xs = [cls m309.term, cls m60.term]) ∨
    (q = 138 ∧ xs = [cls m309.term, cls m61.term]) ∨
    (q = 158 ∧ xs = [cls m307.term, cls m9.term]) ∨
    (q = 158 ∧ xs = [cls m307.term, cls m4.term]) ∨
    (q = 158 ∧ xs = [cls m308.term, cls m59.term]) ∨
    (q = 158 ∧ xs = [cls m309.term, cls m60.term]) ∨
    (q = 158 ∧ xs = [cls m309.term, cls m61.term]) ∨
    (q = 166 ∧ xs = [cls m308.term, cls m59.term]) ∨
    (q = 166 ∧ xs = [cls m309.term, cls m60.term]) ∨
    (q = 166 ∧ xs = [cls m309.term, cls m61.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(19, [m307.term, m9.term]), (32, [m307.term, m4.term]), (32, [m308.term, m25.term]), (32, [m309.term, m30.term]), (32, [m309.term, m31.term]), (35, [m308.term, m59.term]), (35, [m309.term, m60.term]), (35, [m309.term, m61.term]), (37, [m308.term, m59.term]), (39, [m307.term, m2.term]), (42, [m309.term, m60.term]), (43, [m309.term, m61.term]), (46, [m308.term, m86.term]), (49, [m309.term, m87.term]), (52, [m308.term, m59.term]), (52, [m309.term, m60.term]), (52, [m309.term, m61.term]), (55, [m309.term, m88.term]), (56, [m308.term, m86.term]), (56, [m309.term, m87.term]), (56, [m309.term, m88.term]), (60, [m308.term, m86.term]), (60, [m309.term, m87.term]), (60, [m309.term, m88.term]), (89, [m307.term, m9.term]), (89, [m307.term, m4.term]), (89, [m308.term, m59.term]), (89, [m309.term, m60.term]), (89, [m309.term, m61.term]), (107, [m307.term, m2.term]), (107, [m307.term, m4.term]), (107, [m308.term, m86.term]), (107, [m309.term, m87.term]), (107, [m309.term, m88.term]), (108, [m309.term, m87.term]), (108, [m309.term, m88.term]), (128, [m307.term, m2.term]), (128, [m307.term, m4.term]), (128, [m308.term, m86.term]), (128, [m309.term, m87.term]), (128, [m309.term, m88.term]), (136, [m308.term, m86.term]), (136, [m309.term, m87.term]), (136, [m309.term, m88.term]), (138, [m309.term, m60.term]), (138, [m309.term, m61.term]), (158, [m307.term, m9.term]), (158, [m307.term, m4.term]), (158, [m308.term, m59.term]), (158, [m309.term, m60.term]), (158, [m309.term, m61.term]), (166, [m308.term, m59.term]), (166, [m309.term, m60.term]), (166, [m309.term, m61.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem possibilities_KeyGen {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "KeyGen" xs q) :
    (q = 17 ∧ xs = [cls m25.term, cls m34.term]) ∨
    (q = 19 ∧ xs = [cls m9.term, cls m40.term]) ∨
    (q = 22 ∧ xs = [cls m59.term, cls m52.term]) ∨
    (q = 24 ∧ xs = [cls m60.term, cls m54.term]) ∨
    (q = 26 ∧ xs = [cls m61.term, cls m56.term]) ∨
    (q = 28 ∧ xs = [cls m30.term, cls m13.term]) ∨
    (q = 30 ∧ xs = [cls m31.term, cls m15.term]) ∨
    (q = 39 ∧ xs = [cls m2.term, cls m75.term]) ∨
    (q = 45 ∧ xs = [cls m86.term, cls m80.term]) ∨
    (q = 48 ∧ xs = [cls m87.term, cls m82.term]) ∨
    (q = 54 ∧ xs = [cls m88.term, cls m84.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(17, [m25.term, m34.term]), (19, [m9.term, m40.term]), (22, [m59.term, m52.term]), (24, [m60.term, m54.term]), (26, [m61.term, m56.term]), (28, [m30.term, m13.term]), (30, [m31.term, m15.term]), (39, [m2.term, m75.term]), (45, [m86.term, m80.term]), (48, [m87.term, m82.term]), (54, [m88.term, m84.term])] at hr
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

private theorem possibilities_NotEq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "NotEq" xs q) :
    (q = 32 ∧ xs = [cls m25.term, cls m30.term]) ∨
    (q = 32 ∧ xs = [cls m25.term, cls m31.term]) ∨
    (q = 32 ∧ xs = [cls m30.term, cls m31.term]) ∨
    (q = 35 ∧ xs = [cls m59.term, cls m60.term]) ∨
    (q = 35 ∧ xs = [cls m59.term, cls m61.term]) ∨
    (q = 35 ∧ xs = [cls m60.term, cls m61.term]) ∨
    (q = 52 ∧ xs = [cls m59.term, cls m60.term]) ∨
    (q = 52 ∧ xs = [cls m59.term, cls m61.term]) ∨
    (q = 52 ∧ xs = [cls m60.term, cls m61.term]) ∨
    (q = 56 ∧ xs = [cls m86.term, cls m87.term]) ∨
    (q = 56 ∧ xs = [cls m86.term, cls m88.term]) ∨
    (q = 56 ∧ xs = [cls m87.term, cls m88.term]) ∨
    (q = 60 ∧ xs = [cls m86.term, cls m87.term]) ∨
    (q = 60 ∧ xs = [cls m86.term, cls m88.term]) ∨
    (q = 60 ∧ xs = [cls m87.term, cls m88.term]) ∨
    (q = 89 ∧ xs = [cls m59.term, cls m60.term]) ∨
    (q = 89 ∧ xs = [cls m59.term, cls m61.term]) ∨
    (q = 89 ∧ xs = [cls m60.term, cls m61.term]) ∨
    (q = 107 ∧ xs = [cls m86.term, cls m87.term]) ∨
    (q = 107 ∧ xs = [cls m86.term, cls m88.term]) ∨
    (q = 107 ∧ xs = [cls m87.term, cls m88.term]) ∨
    (q = 108 ∧ xs = [cls m87.term, cls m88.term]) ∨
    (q = 109 ∧ xs = [cls m46.term, cls m74.term]) ∨
    (q = 109 ∧ xs = [cls m46.term, cls m74.term]) ∨
    (q = 128 ∧ xs = [cls m86.term, cls m87.term]) ∨
    (q = 128 ∧ xs = [cls m86.term, cls m88.term]) ∨
    (q = 128 ∧ xs = [cls m87.term, cls m88.term]) ∨
    (q = 128 ∧ xs = [cls m46.term, cls m74.term]) ∨
    (q = 128 ∧ xs = [cls m46.term, cls m74.term]) ∨
    (q = 136 ∧ xs = [cls m86.term, cls m87.term]) ∨
    (q = 136 ∧ xs = [cls m86.term, cls m88.term]) ∨
    (q = 136 ∧ xs = [cls m87.term, cls m88.term]) ∨
    (q = 138 ∧ xs = [cls m60.term, cls m61.term]) ∨
    (q = 139 ∧ xs = [cls m74.term, cls m39.term]) ∨
    (q = 139 ∧ xs = [cls m46.term, cls m39.term]) ∨
    (q = 158 ∧ xs = [cls m59.term, cls m60.term]) ∨
    (q = 158 ∧ xs = [cls m59.term, cls m61.term]) ∨
    (q = 158 ∧ xs = [cls m60.term, cls m61.term]) ∨
    (q = 158 ∧ xs = [cls m74.term, cls m39.term]) ∨
    (q = 158 ∧ xs = [cls m46.term, cls m39.term]) ∨
    (q = 166 ∧ xs = [cls m59.term, cls m60.term]) ∨
    (q = 166 ∧ xs = [cls m59.term, cls m61.term]) ∨
    (q = 166 ∧ xs = [cls m60.term, cls m61.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(32, [m25.term, m30.term]), (32, [m25.term, m31.term]), (32, [m30.term, m31.term]), (35, [m59.term, m60.term]), (35, [m59.term, m61.term]), (35, [m60.term, m61.term]), (52, [m59.term, m60.term]), (52, [m59.term, m61.term]), (52, [m60.term, m61.term]), (56, [m86.term, m87.term]), (56, [m86.term, m88.term]), (56, [m87.term, m88.term]), (60, [m86.term, m87.term]), (60, [m86.term, m88.term]), (60, [m87.term, m88.term]), (89, [m59.term, m60.term]), (89, [m59.term, m61.term]), (89, [m60.term, m61.term]), (107, [m86.term, m87.term]), (107, [m86.term, m88.term]), (107, [m87.term, m88.term]), (108, [m87.term, m88.term]), (109, [m46.term, m74.term]), (109, [m46.term, m74.term]), (128, [m86.term, m87.term]), (128, [m86.term, m88.term]), (128, [m87.term, m88.term]), (128, [m46.term, m74.term]), (128, [m46.term, m74.term]), (136, [m86.term, m87.term]), (136, [m86.term, m88.term]), (136, [m87.term, m88.term]), (138, [m60.term, m61.term]), (139, [m74.term, m39.term]), (139, [m46.term, m39.term]), (158, [m59.term, m60.term]), (158, [m59.term, m61.term]), (158, [m60.term, m61.term]), (158, [m74.term, m39.term]), (158, [m46.term, m39.term]), (166, [m59.term, m60.term]), (166, [m59.term, m61.term]), (166, [m60.term, m61.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))))))))))

private theorem possibilities_OnlyOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyOnce" xs q) :
    (q = 19 ∧ xs = [cls m311.term]) ∨
    (q = 20 ∧ xs = [cls m312.term]) ∨
    (q = 32 ∧ xs = [cls m313.term]) ∨
    (q = 33 ∧ xs = [cls m315.term]) ∨
    (q = 34 ∧ xs = [cls m316.term]) ∨
    (q = 37 ∧ xs = [cls m318.term]) ∨
    (q = 39 ∧ xs = [cls m319.term]) ∨
    (q = 41 ∧ xs = [cls m320.term]) ∨
    (q = 42 ∧ xs = [cls m322.term]) ∨
    (q = 43 ∧ xs = [cls m323.term]) ∨
    (q = 46 ∧ xs = [cls m324.term]) ∨
    (q = 49 ∧ xs = [cls m325.term]) ∨
    (q = 55 ∧ xs = [cls m326.term]) ∨
    (q = 89 ∧ xs = [cls m328.term]) ∨
    (q = 107 ∧ xs = [cls m329.term]) ∨
    (q = 108 ∧ xs = [cls m332.term]) ∨
    (q = 109 ∧ xs = [cls m334.term]) ∨
    (q = 128 ∧ xs = [cls m336.term]) ∨
    (q = 131 ∧ xs = [cls m338.term]) ∨
    (q = 136 ∧ xs = [cls m339.term]) ∨
    (q = 137 ∧ xs = [cls m341.term]) ∨
    (q = 138 ∧ xs = [cls m343.term]) ∨
    (q = 139 ∧ xs = [cls m344.term]) ∨
    (q = 158 ∧ xs = [cls m345.term]) ∨
    (q = 161 ∧ xs = [cls m346.term]) ∨
    (q = 166 ∧ xs = [cls m347.term]) ∨
    (q = 167 ∧ xs = [cls m348.term]) ∨
    (q = 170 ∧ xs = [cls m350.term]) ∨
    (q = 187 ∧ xs = [cls m352.term]) ∨
    (q = 190 ∧ xs = [cls m353.term]) ∨
    (q = 207 ∧ xs = [cls m354.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(19, [m311.term]), (20, [m312.term]), (32, [m313.term]), (33, [m315.term]), (34, [m316.term]), (37, [m318.term]), (39, [m319.term]), (41, [m320.term]), (42, [m322.term]), (43, [m323.term]), (46, [m324.term]), (49, [m325.term]), (55, [m326.term]), (89, [m328.term]), (107, [m329.term]), (108, [m332.term]), (109, [m334.term]), (128, [m336.term]), (131, [m338.term]), (136, [m339.term]), (137, [m341.term]), (138, [m343.term]), (139, [m344.term]), (158, [m345.term]), (161, [m346.term]), (166, [m347.term]), (167, [m348.term]), (170, [m350.term]), (187, [m352.term]), (190, [m353.term]), (207, [m354.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))))))))))))))))))))))))))))

private theorem law_Equality : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.Equality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Eq" [cls msg_x, cls msg_y] time_i) → (EqE sourceTheory.sig.equations msg_x msg_y)))))
  intro msg_x _ msg_y _ time_i
  rintro h0
  have rows_h0 := possibilities_Eq h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have verified6 : cls m297.term = cls m287.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m198.term else m54.term))
  have verified7 : cls m298.term = cls m287.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m198.term else m56.term))
  have verified8 : cls m291.term = cls m287.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m136.term else m82.term))
  have verified9 : cls m292.term = cls m287.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m136.term else m84.term))
  have verified10 : cls m304.term = cls m287.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m257.term else m80.term))
  have verified11 : cls m306.term = cls m287.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m275.term else m52.term))
  have verified12 : cls m296.term = cls m287.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m185.term else m80.term))
  have verified13 : cls m302.term = cls m287.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m244.term else m52.term))
  have verified14 : cls m294.term = cls m287.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m172.term else m82.term))
  have verified15 : cls m300.term = cls m287.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m232.term else m54.term))
  have verified16 : cls m295.term = cls m287.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m176.term else m84.term))
  have verified17 : cls m301.term = cls m287.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m236.term else m56.term))
  have verified18 : cls m303.term = cls m287.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m252.term else m82.term))
  have verified19 : cls m305.term = cls m287.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m270.term else m54.term))
  have verified20 : cls m293.term = cls m287.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m146.term else m80.term))
  have verified21 : cls m299.term = cls m287.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m207.term else m52.term))
  have verified22 : cls m290.term = cls m287.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m109.term else m23.term))
  have verified23 : cls m289.term = cls m287.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m103.term else m23.term))
  have verified24 : cls m288.term = cls m287.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m96.term else m75.term))
  have verified25 : cls m286.term = cls m287.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m69.term else m40.term))
  have apart0 : cls m250.term ≠ cls m268.term :=
    distinctMessages m250.term m268.term (by decide +kernel)
  have apart1 : cls m250.term ≠ cls m164.term :=
    distinctMessages m250.term m164.term (by decide +kernel)
  have apart2 : cls m250.term ≠ cls m224.term :=
    distinctMessages m250.term m224.term (by decide +kernel)
  have apart3 : cls m250.term ≠ cls m43.term :=
    distinctMessages m250.term m43.term (by decide +kernel)
  have apart4 : cls m250.term ≠ cls m287.term :=
    distinctMessages m250.term m287.term (by decide +kernel)
  have apart5 : cls m250.term ≠ cls m297.term :=
    distinctMessages m250.term m297.term (by decide +kernel)
  have apart6 : cls m250.term ≠ cls m298.term :=
    distinctMessages m250.term m298.term (by decide +kernel)
  have apart7 : cls m250.term ≠ cls m291.term :=
    distinctMessages m250.term m291.term (by decide +kernel)
  have apart8 : cls m250.term ≠ cls m292.term :=
    distinctMessages m250.term m292.term (by decide +kernel)
  have apart9 : cls m250.term ≠ cls m304.term :=
    distinctMessages m250.term m304.term (by decide +kernel)
  have apart10 : cls m250.term ≠ cls m306.term :=
    distinctMessages m250.term m306.term (by decide +kernel)
  have apart11 : cls m250.term ≠ cls m296.term :=
    distinctMessages m250.term m296.term (by decide +kernel)
  have apart12 : cls m250.term ≠ cls m302.term :=
    distinctMessages m250.term m302.term (by decide +kernel)
  have apart13 : cls m250.term ≠ cls m294.term :=
    distinctMessages m250.term m294.term (by decide +kernel)
  have apart14 : cls m250.term ≠ cls m300.term :=
    distinctMessages m250.term m300.term (by decide +kernel)
  have apart15 : cls m250.term ≠ cls m295.term :=
    distinctMessages m250.term m295.term (by decide +kernel)
  have apart16 : cls m250.term ≠ cls m301.term :=
    distinctMessages m250.term m301.term (by decide +kernel)
  have apart17 : cls m250.term ≠ cls m303.term :=
    distinctMessages m250.term m303.term (by decide +kernel)
  have apart18 : cls m250.term ≠ cls m305.term :=
    distinctMessages m250.term m305.term (by decide +kernel)
  have apart19 : cls m250.term ≠ cls m293.term :=
    distinctMessages m250.term m293.term (by decide +kernel)
  have apart20 : cls m250.term ≠ cls m299.term :=
    distinctMessages m250.term m299.term (by decide +kernel)
  have apart21 : cls m250.term ≠ cls m290.term :=
    distinctMessages m250.term m290.term (by decide +kernel)
  have apart22 : cls m250.term ≠ cls m289.term :=
    distinctMessages m250.term m289.term (by decide +kernel)
  have apart23 : cls m250.term ≠ cls m288.term :=
    distinctMessages m250.term m288.term (by decide +kernel)
  have apart24 : cls m250.term ≠ cls m286.term :=
    distinctMessages m250.term m286.term (by decide +kernel)
  have apart25 : cls m268.term ≠ cls m164.term :=
    distinctMessages m268.term m164.term (by decide +kernel)
  have apart26 : cls m268.term ≠ cls m224.term :=
    distinctMessages m268.term m224.term (by decide +kernel)
  have apart27 : cls m268.term ≠ cls m43.term :=
    distinctMessages m268.term m43.term (by decide +kernel)
  have apart28 : cls m268.term ≠ cls m287.term :=
    distinctMessages m268.term m287.term (by decide +kernel)
  have apart29 : cls m268.term ≠ cls m297.term :=
    distinctMessages m268.term m297.term (by decide +kernel)
  have apart30 : cls m268.term ≠ cls m298.term :=
    distinctMessages m268.term m298.term (by decide +kernel)
  have apart31 : cls m268.term ≠ cls m291.term :=
    distinctMessages m268.term m291.term (by decide +kernel)
  have apart32 : cls m268.term ≠ cls m292.term :=
    distinctMessages m268.term m292.term (by decide +kernel)
  have apart33 : cls m268.term ≠ cls m304.term :=
    distinctMessages m268.term m304.term (by decide +kernel)
  have apart34 : cls m268.term ≠ cls m306.term :=
    distinctMessages m268.term m306.term (by decide +kernel)
  have apart35 : cls m268.term ≠ cls m296.term :=
    distinctMessages m268.term m296.term (by decide +kernel)
  have apart36 : cls m268.term ≠ cls m302.term :=
    distinctMessages m268.term m302.term (by decide +kernel)
  have apart37 : cls m268.term ≠ cls m294.term :=
    distinctMessages m268.term m294.term (by decide +kernel)
  have apart38 : cls m268.term ≠ cls m300.term :=
    distinctMessages m268.term m300.term (by decide +kernel)
  have apart39 : cls m268.term ≠ cls m295.term :=
    distinctMessages m268.term m295.term (by decide +kernel)
  have apart40 : cls m268.term ≠ cls m301.term :=
    distinctMessages m268.term m301.term (by decide +kernel)
  have apart41 : cls m268.term ≠ cls m303.term :=
    distinctMessages m268.term m303.term (by decide +kernel)
  have apart42 : cls m268.term ≠ cls m305.term :=
    distinctMessages m268.term m305.term (by decide +kernel)
  have apart43 : cls m268.term ≠ cls m293.term :=
    distinctMessages m268.term m293.term (by decide +kernel)
  have apart44 : cls m268.term ≠ cls m299.term :=
    distinctMessages m268.term m299.term (by decide +kernel)
  have apart45 : cls m268.term ≠ cls m290.term :=
    distinctMessages m268.term m290.term (by decide +kernel)
  have apart46 : cls m268.term ≠ cls m289.term :=
    distinctMessages m268.term m289.term (by decide +kernel)
  have apart47 : cls m268.term ≠ cls m288.term :=
    distinctMessages m268.term m288.term (by decide +kernel)
  have apart48 : cls m268.term ≠ cls m286.term :=
    distinctMessages m268.term m286.term (by decide +kernel)
  have apart49 : cls m164.term ≠ cls m224.term :=
    distinctMessages m164.term m224.term (by decide +kernel)
  have apart50 : cls m164.term ≠ cls m43.term :=
    distinctMessages m164.term m43.term (by decide +kernel)
  have apart51 : cls m164.term ≠ cls m287.term :=
    distinctMessages m164.term m287.term (by decide +kernel)
  have apart52 : cls m164.term ≠ cls m297.term :=
    distinctMessages m164.term m297.term (by decide +kernel)
  have apart53 : cls m164.term ≠ cls m298.term :=
    distinctMessages m164.term m298.term (by decide +kernel)
  have apart54 : cls m164.term ≠ cls m291.term :=
    distinctMessages m164.term m291.term (by decide +kernel)
  have apart55 : cls m164.term ≠ cls m292.term :=
    distinctMessages m164.term m292.term (by decide +kernel)
  have apart56 : cls m164.term ≠ cls m304.term :=
    distinctMessages m164.term m304.term (by decide +kernel)
  have apart57 : cls m164.term ≠ cls m306.term :=
    distinctMessages m164.term m306.term (by decide +kernel)
  have apart58 : cls m164.term ≠ cls m296.term :=
    distinctMessages m164.term m296.term (by decide +kernel)
  have apart59 : cls m164.term ≠ cls m302.term :=
    distinctMessages m164.term m302.term (by decide +kernel)
  have apart60 : cls m164.term ≠ cls m294.term :=
    distinctMessages m164.term m294.term (by decide +kernel)
  have apart61 : cls m164.term ≠ cls m300.term :=
    distinctMessages m164.term m300.term (by decide +kernel)
  have apart62 : cls m164.term ≠ cls m295.term :=
    distinctMessages m164.term m295.term (by decide +kernel)
  have apart63 : cls m164.term ≠ cls m301.term :=
    distinctMessages m164.term m301.term (by decide +kernel)
  have apart64 : cls m164.term ≠ cls m303.term :=
    distinctMessages m164.term m303.term (by decide +kernel)
  have apart65 : cls m164.term ≠ cls m305.term :=
    distinctMessages m164.term m305.term (by decide +kernel)
  have apart66 : cls m164.term ≠ cls m293.term :=
    distinctMessages m164.term m293.term (by decide +kernel)
  have apart67 : cls m164.term ≠ cls m299.term :=
    distinctMessages m164.term m299.term (by decide +kernel)
  have apart68 : cls m164.term ≠ cls m290.term :=
    distinctMessages m164.term m290.term (by decide +kernel)
  have apart69 : cls m164.term ≠ cls m289.term :=
    distinctMessages m164.term m289.term (by decide +kernel)
  have apart70 : cls m164.term ≠ cls m288.term :=
    distinctMessages m164.term m288.term (by decide +kernel)
  have apart71 : cls m164.term ≠ cls m286.term :=
    distinctMessages m164.term m286.term (by decide +kernel)
  have apart72 : cls m224.term ≠ cls m43.term :=
    distinctMessages m224.term m43.term (by decide +kernel)
  have apart73 : cls m224.term ≠ cls m287.term :=
    distinctMessages m224.term m287.term (by decide +kernel)
  have apart74 : cls m224.term ≠ cls m297.term :=
    distinctMessages m224.term m297.term (by decide +kernel)
  have apart75 : cls m224.term ≠ cls m298.term :=
    distinctMessages m224.term m298.term (by decide +kernel)
  have apart76 : cls m224.term ≠ cls m291.term :=
    distinctMessages m224.term m291.term (by decide +kernel)
  have apart77 : cls m224.term ≠ cls m292.term :=
    distinctMessages m224.term m292.term (by decide +kernel)
  have apart78 : cls m224.term ≠ cls m304.term :=
    distinctMessages m224.term m304.term (by decide +kernel)
  have apart79 : cls m224.term ≠ cls m306.term :=
    distinctMessages m224.term m306.term (by decide +kernel)
  have apart80 : cls m224.term ≠ cls m296.term :=
    distinctMessages m224.term m296.term (by decide +kernel)
  have apart81 : cls m224.term ≠ cls m302.term :=
    distinctMessages m224.term m302.term (by decide +kernel)
  have apart82 : cls m224.term ≠ cls m294.term :=
    distinctMessages m224.term m294.term (by decide +kernel)
  have apart83 : cls m224.term ≠ cls m300.term :=
    distinctMessages m224.term m300.term (by decide +kernel)
  have apart84 : cls m224.term ≠ cls m295.term :=
    distinctMessages m224.term m295.term (by decide +kernel)
  have apart85 : cls m224.term ≠ cls m301.term :=
    distinctMessages m224.term m301.term (by decide +kernel)
  have apart86 : cls m224.term ≠ cls m303.term :=
    distinctMessages m224.term m303.term (by decide +kernel)
  have apart87 : cls m224.term ≠ cls m305.term :=
    distinctMessages m224.term m305.term (by decide +kernel)
  have apart88 : cls m224.term ≠ cls m293.term :=
    distinctMessages m224.term m293.term (by decide +kernel)
  have apart89 : cls m224.term ≠ cls m299.term :=
    distinctMessages m224.term m299.term (by decide +kernel)
  have apart90 : cls m224.term ≠ cls m290.term :=
    distinctMessages m224.term m290.term (by decide +kernel)
  have apart91 : cls m224.term ≠ cls m289.term :=
    distinctMessages m224.term m289.term (by decide +kernel)
  have apart92 : cls m224.term ≠ cls m288.term :=
    distinctMessages m224.term m288.term (by decide +kernel)
  have apart93 : cls m224.term ≠ cls m286.term :=
    distinctMessages m224.term m286.term (by decide +kernel)
  have apart94 : cls m43.term ≠ cls m287.term :=
    distinctMessages m43.term m287.term (by decide +kernel)
  have apart95 : cls m43.term ≠ cls m297.term :=
    distinctMessages m43.term m297.term (by decide +kernel)
  have apart96 : cls m43.term ≠ cls m298.term :=
    distinctMessages m43.term m298.term (by decide +kernel)
  have apart97 : cls m43.term ≠ cls m291.term :=
    distinctMessages m43.term m291.term (by decide +kernel)
  have apart98 : cls m43.term ≠ cls m292.term :=
    distinctMessages m43.term m292.term (by decide +kernel)
  have apart99 : cls m43.term ≠ cls m304.term :=
    distinctMessages m43.term m304.term (by decide +kernel)
  have apart100 : cls m43.term ≠ cls m306.term :=
    distinctMessages m43.term m306.term (by decide +kernel)
  have apart101 : cls m43.term ≠ cls m296.term :=
    distinctMessages m43.term m296.term (by decide +kernel)
  have apart102 : cls m43.term ≠ cls m302.term :=
    distinctMessages m43.term m302.term (by decide +kernel)
  have apart103 : cls m43.term ≠ cls m294.term :=
    distinctMessages m43.term m294.term (by decide +kernel)
  have apart104 : cls m43.term ≠ cls m300.term :=
    distinctMessages m43.term m300.term (by decide +kernel)
  have apart105 : cls m43.term ≠ cls m295.term :=
    distinctMessages m43.term m295.term (by decide +kernel)
  have apart106 : cls m43.term ≠ cls m301.term :=
    distinctMessages m43.term m301.term (by decide +kernel)
  have apart107 : cls m43.term ≠ cls m303.term :=
    distinctMessages m43.term m303.term (by decide +kernel)
  have apart108 : cls m43.term ≠ cls m305.term :=
    distinctMessages m43.term m305.term (by decide +kernel)
  have apart109 : cls m43.term ≠ cls m293.term :=
    distinctMessages m43.term m293.term (by decide +kernel)
  have apart110 : cls m43.term ≠ cls m299.term :=
    distinctMessages m43.term m299.term (by decide +kernel)
  have apart111 : cls m43.term ≠ cls m290.term :=
    distinctMessages m43.term m290.term (by decide +kernel)
  have apart112 : cls m43.term ≠ cls m289.term :=
    distinctMessages m43.term m289.term (by decide +kernel)
  have apart113 : cls m43.term ≠ cls m288.term :=
    distinctMessages m43.term m288.term (by decide +kernel)
  have apart114 : cls m43.term ≠ cls m286.term :=
    distinctMessages m43.term m286.term (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_Inequality : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.Inequality.deep := by
  intro θ _
  change (¬ (∃ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x ∧ (∃ (time_i : Rat), (observed "NotEq" [cls msg_x, cls msg_x] time_i))))
  rintro ⟨msg_x, _, time_i, h0⟩
  have rows_h0 := possibilities_NotEq h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have apart0 : cls m74.term ≠ cls m39.term :=
    distinctMessages m74.term m39.term (by decide +kernel)
  have apart1 : cls m74.term ≠ cls m46.term :=
    distinctMessages m74.term m46.term (by decide +kernel)
  have apart2 : cls m74.term ≠ cls m25.term :=
    distinctMessages m74.term m25.term (by decide +kernel)
  have apart3 : cls m74.term ≠ cls m86.term :=
    distinctMessages m74.term m86.term (by decide +kernel)
  have apart4 : cls m74.term ≠ cls m59.term :=
    distinctMessages m74.term m59.term (by decide +kernel)
  have apart5 : cls m74.term ≠ cls m30.term :=
    distinctMessages m74.term m30.term (by decide +kernel)
  have apart6 : cls m74.term ≠ cls m87.term :=
    distinctMessages m74.term m87.term (by decide +kernel)
  have apart7 : cls m74.term ≠ cls m60.term :=
    distinctMessages m74.term m60.term (by decide +kernel)
  have apart8 : cls m74.term ≠ cls m31.term :=
    distinctMessages m74.term m31.term (by decide +kernel)
  have apart9 : cls m74.term ≠ cls m88.term :=
    distinctMessages m74.term m88.term (by decide +kernel)
  have apart10 : cls m74.term ≠ cls m61.term :=
    distinctMessages m74.term m61.term (by decide +kernel)
  have apart11 : cls m39.term ≠ cls m46.term :=
    distinctMessages m39.term m46.term (by decide +kernel)
  have apart12 : cls m39.term ≠ cls m25.term :=
    distinctMessages m39.term m25.term (by decide +kernel)
  have apart13 : cls m39.term ≠ cls m86.term :=
    distinctMessages m39.term m86.term (by decide +kernel)
  have apart14 : cls m39.term ≠ cls m59.term :=
    distinctMessages m39.term m59.term (by decide +kernel)
  have apart15 : cls m39.term ≠ cls m30.term :=
    distinctMessages m39.term m30.term (by decide +kernel)
  have apart16 : cls m39.term ≠ cls m87.term :=
    distinctMessages m39.term m87.term (by decide +kernel)
  have apart17 : cls m39.term ≠ cls m60.term :=
    distinctMessages m39.term m60.term (by decide +kernel)
  have apart18 : cls m39.term ≠ cls m31.term :=
    distinctMessages m39.term m31.term (by decide +kernel)
  have apart19 : cls m39.term ≠ cls m88.term :=
    distinctMessages m39.term m88.term (by decide +kernel)
  have apart20 : cls m39.term ≠ cls m61.term :=
    distinctMessages m39.term m61.term (by decide +kernel)
  have apart21 : cls m46.term ≠ cls m25.term :=
    distinctMessages m46.term m25.term (by decide +kernel)
  have apart22 : cls m46.term ≠ cls m86.term :=
    distinctMessages m46.term m86.term (by decide +kernel)
  have apart23 : cls m46.term ≠ cls m59.term :=
    distinctMessages m46.term m59.term (by decide +kernel)
  have apart24 : cls m46.term ≠ cls m30.term :=
    distinctMessages m46.term m30.term (by decide +kernel)
  have apart25 : cls m46.term ≠ cls m87.term :=
    distinctMessages m46.term m87.term (by decide +kernel)
  have apart26 : cls m46.term ≠ cls m60.term :=
    distinctMessages m46.term m60.term (by decide +kernel)
  have apart27 : cls m46.term ≠ cls m31.term :=
    distinctMessages m46.term m31.term (by decide +kernel)
  have apart28 : cls m46.term ≠ cls m88.term :=
    distinctMessages m46.term m88.term (by decide +kernel)
  have apart29 : cls m46.term ≠ cls m61.term :=
    distinctMessages m46.term m61.term (by decide +kernel)
  have apart30 : cls m25.term ≠ cls m86.term :=
    distinctMessages m25.term m86.term (by decide +kernel)
  have apart31 : cls m25.term ≠ cls m59.term :=
    distinctMessages m25.term m59.term (by decide +kernel)
  have apart32 : cls m25.term ≠ cls m30.term :=
    distinctMessages m25.term m30.term (by decide +kernel)
  have apart33 : cls m25.term ≠ cls m87.term :=
    distinctMessages m25.term m87.term (by decide +kernel)
  have apart34 : cls m25.term ≠ cls m60.term :=
    distinctMessages m25.term m60.term (by decide +kernel)
  have apart35 : cls m25.term ≠ cls m31.term :=
    distinctMessages m25.term m31.term (by decide +kernel)
  have apart36 : cls m25.term ≠ cls m88.term :=
    distinctMessages m25.term m88.term (by decide +kernel)
  have apart37 : cls m25.term ≠ cls m61.term :=
    distinctMessages m25.term m61.term (by decide +kernel)
  have apart38 : cls m86.term ≠ cls m59.term :=
    distinctMessages m86.term m59.term (by decide +kernel)
  have apart39 : cls m86.term ≠ cls m30.term :=
    distinctMessages m86.term m30.term (by decide +kernel)
  have apart40 : cls m86.term ≠ cls m87.term :=
    distinctMessages m86.term m87.term (by decide +kernel)
  have apart41 : cls m86.term ≠ cls m60.term :=
    distinctMessages m86.term m60.term (by decide +kernel)
  have apart42 : cls m86.term ≠ cls m31.term :=
    distinctMessages m86.term m31.term (by decide +kernel)
  have apart43 : cls m86.term ≠ cls m88.term :=
    distinctMessages m86.term m88.term (by decide +kernel)
  have apart44 : cls m86.term ≠ cls m61.term :=
    distinctMessages m86.term m61.term (by decide +kernel)
  have apart45 : cls m59.term ≠ cls m30.term :=
    distinctMessages m59.term m30.term (by decide +kernel)
  have apart46 : cls m59.term ≠ cls m87.term :=
    distinctMessages m59.term m87.term (by decide +kernel)
  have apart47 : cls m59.term ≠ cls m60.term :=
    distinctMessages m59.term m60.term (by decide +kernel)
  have apart48 : cls m59.term ≠ cls m31.term :=
    distinctMessages m59.term m31.term (by decide +kernel)
  have apart49 : cls m59.term ≠ cls m88.term :=
    distinctMessages m59.term m88.term (by decide +kernel)
  have apart50 : cls m59.term ≠ cls m61.term :=
    distinctMessages m59.term m61.term (by decide +kernel)
  have apart51 : cls m30.term ≠ cls m87.term :=
    distinctMessages m30.term m87.term (by decide +kernel)
  have apart52 : cls m30.term ≠ cls m60.term :=
    distinctMessages m30.term m60.term (by decide +kernel)
  have apart53 : cls m30.term ≠ cls m31.term :=
    distinctMessages m30.term m31.term (by decide +kernel)
  have apart54 : cls m30.term ≠ cls m88.term :=
    distinctMessages m30.term m88.term (by decide +kernel)
  have apart55 : cls m30.term ≠ cls m61.term :=
    distinctMessages m30.term m61.term (by decide +kernel)
  have apart56 : cls m87.term ≠ cls m60.term :=
    distinctMessages m87.term m60.term (by decide +kernel)
  have apart57 : cls m87.term ≠ cls m31.term :=
    distinctMessages m87.term m31.term (by decide +kernel)
  have apart58 : cls m87.term ≠ cls m88.term :=
    distinctMessages m87.term m88.term (by decide +kernel)
  have apart59 : cls m87.term ≠ cls m61.term :=
    distinctMessages m87.term m61.term (by decide +kernel)
  have apart60 : cls m60.term ≠ cls m31.term :=
    distinctMessages m60.term m31.term (by decide +kernel)
  have apart61 : cls m60.term ≠ cls m88.term :=
    distinctMessages m60.term m88.term (by decide +kernel)
  have apart62 : cls m60.term ≠ cls m61.term :=
    distinctMessages m60.term m61.term (by decide +kernel)
  have apart63 : cls m31.term ≠ cls m88.term :=
    distinctMessages m31.term m88.term (by decide +kernel)
  have apart64 : cls m31.term ≠ cls m61.term :=
    distinctMessages m31.term m61.term (by decide +kernel)
  have apart65 : cls m88.term ≠ cls m61.term :=
    distinctMessages m88.term m61.term (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_OnlyOnce : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.OnlyOnce.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyOnce" [cls msg_x] time_i) ∧ (observed "OnlyOnce" [cls msg_x] time_j)) → (time_i = time_j)))))
  intro msg_x _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_OnlyOnce h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_OnlyOnce h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m324.term ≠ cls m318.term :=
    distinctMessages m324.term m318.term (by decide +kernel)
  have apart1 : cls m324.term ≠ cls m350.term :=
    distinctMessages m324.term m350.term (by decide +kernel)
  have apart2 : cls m324.term ≠ cls m353.term :=
    distinctMessages m324.term m353.term (by decide +kernel)
  have apart3 : cls m324.term ≠ cls m329.term :=
    distinctMessages m324.term m329.term (by decide +kernel)
  have apart4 : cls m324.term ≠ cls m328.term :=
    distinctMessages m324.term m328.term (by decide +kernel)
  have apart5 : cls m324.term ≠ cls m334.term :=
    distinctMessages m324.term m334.term (by decide +kernel)
  have apart6 : cls m324.term ≠ cls m344.term :=
    distinctMessages m324.term m344.term (by decide +kernel)
  have apart7 : cls m324.term ≠ cls m338.term :=
    distinctMessages m324.term m338.term (by decide +kernel)
  have apart8 : cls m324.term ≠ cls m346.term :=
    distinctMessages m324.term m346.term (by decide +kernel)
  have apart9 : cls m324.term ≠ cls m352.term :=
    distinctMessages m324.term m352.term (by decide +kernel)
  have apart10 : cls m324.term ≠ cls m354.term :=
    distinctMessages m324.term m354.term (by decide +kernel)
  have apart11 : cls m324.term ≠ cls m319.term :=
    distinctMessages m324.term m319.term (by decide +kernel)
  have apart12 : cls m324.term ≠ cls m311.term :=
    distinctMessages m324.term m311.term (by decide +kernel)
  have apart13 : cls m324.term ≠ cls m320.term :=
    distinctMessages m324.term m320.term (by decide +kernel)
  have apart14 : cls m324.term ≠ cls m315.term :=
    distinctMessages m324.term m315.term (by decide +kernel)
  have apart15 : cls m324.term ≠ cls m332.term :=
    distinctMessages m324.term m332.term (by decide +kernel)
  have apart16 : cls m324.term ≠ cls m343.term :=
    distinctMessages m324.term m343.term (by decide +kernel)
  have apart17 : cls m324.term ≠ cls m336.term :=
    distinctMessages m324.term m336.term (by decide +kernel)
  have apart18 : cls m324.term ≠ cls m345.term :=
    distinctMessages m324.term m345.term (by decide +kernel)
  have apart19 : cls m324.term ≠ cls m341.term :=
    distinctMessages m324.term m341.term (by decide +kernel)
  have apart20 : cls m324.term ≠ cls m348.term :=
    distinctMessages m324.term m348.term (by decide +kernel)
  have apart21 : cls m324.term ≠ cls m325.term :=
    distinctMessages m324.term m325.term (by decide +kernel)
  have apart22 : cls m324.term ≠ cls m326.term :=
    distinctMessages m324.term m326.term (by decide +kernel)
  have apart23 : cls m324.term ≠ cls m322.term :=
    distinctMessages m324.term m322.term (by decide +kernel)
  have apart24 : cls m324.term ≠ cls m323.term :=
    distinctMessages m324.term m323.term (by decide +kernel)
  have apart25 : cls m324.term ≠ cls m312.term :=
    distinctMessages m324.term m312.term (by decide +kernel)
  have apart26 : cls m324.term ≠ cls m339.term :=
    distinctMessages m324.term m339.term (by decide +kernel)
  have apart27 : cls m324.term ≠ cls m347.term :=
    distinctMessages m324.term m347.term (by decide +kernel)
  have apart28 : cls m324.term ≠ cls m316.term :=
    distinctMessages m324.term m316.term (by decide +kernel)
  have apart29 : cls m324.term ≠ cls m313.term :=
    distinctMessages m324.term m313.term (by decide +kernel)
  have apart30 : cls m318.term ≠ cls m350.term :=
    distinctMessages m318.term m350.term (by decide +kernel)
  have apart31 : cls m318.term ≠ cls m353.term :=
    distinctMessages m318.term m353.term (by decide +kernel)
  have apart32 : cls m318.term ≠ cls m329.term :=
    distinctMessages m318.term m329.term (by decide +kernel)
  have apart33 : cls m318.term ≠ cls m328.term :=
    distinctMessages m318.term m328.term (by decide +kernel)
  have apart34 : cls m318.term ≠ cls m334.term :=
    distinctMessages m318.term m334.term (by decide +kernel)
  have apart35 : cls m318.term ≠ cls m344.term :=
    distinctMessages m318.term m344.term (by decide +kernel)
  have apart36 : cls m318.term ≠ cls m338.term :=
    distinctMessages m318.term m338.term (by decide +kernel)
  have apart37 : cls m318.term ≠ cls m346.term :=
    distinctMessages m318.term m346.term (by decide +kernel)
  have apart38 : cls m318.term ≠ cls m352.term :=
    distinctMessages m318.term m352.term (by decide +kernel)
  have apart39 : cls m318.term ≠ cls m354.term :=
    distinctMessages m318.term m354.term (by decide +kernel)
  have apart40 : cls m318.term ≠ cls m319.term :=
    distinctMessages m318.term m319.term (by decide +kernel)
  have apart41 : cls m318.term ≠ cls m311.term :=
    distinctMessages m318.term m311.term (by decide +kernel)
  have apart42 : cls m318.term ≠ cls m320.term :=
    distinctMessages m318.term m320.term (by decide +kernel)
  have apart43 : cls m318.term ≠ cls m315.term :=
    distinctMessages m318.term m315.term (by decide +kernel)
  have apart44 : cls m318.term ≠ cls m332.term :=
    distinctMessages m318.term m332.term (by decide +kernel)
  have apart45 : cls m318.term ≠ cls m343.term :=
    distinctMessages m318.term m343.term (by decide +kernel)
  have apart46 : cls m318.term ≠ cls m336.term :=
    distinctMessages m318.term m336.term (by decide +kernel)
  have apart47 : cls m318.term ≠ cls m345.term :=
    distinctMessages m318.term m345.term (by decide +kernel)
  have apart48 : cls m318.term ≠ cls m341.term :=
    distinctMessages m318.term m341.term (by decide +kernel)
  have apart49 : cls m318.term ≠ cls m348.term :=
    distinctMessages m318.term m348.term (by decide +kernel)
  have apart50 : cls m318.term ≠ cls m325.term :=
    distinctMessages m318.term m325.term (by decide +kernel)
  have apart51 : cls m318.term ≠ cls m326.term :=
    distinctMessages m318.term m326.term (by decide +kernel)
  have apart52 : cls m318.term ≠ cls m322.term :=
    distinctMessages m318.term m322.term (by decide +kernel)
  have apart53 : cls m318.term ≠ cls m323.term :=
    distinctMessages m318.term m323.term (by decide +kernel)
  have apart54 : cls m318.term ≠ cls m312.term :=
    distinctMessages m318.term m312.term (by decide +kernel)
  have apart55 : cls m318.term ≠ cls m339.term :=
    distinctMessages m318.term m339.term (by decide +kernel)
  have apart56 : cls m318.term ≠ cls m347.term :=
    distinctMessages m318.term m347.term (by decide +kernel)
  have apart57 : cls m318.term ≠ cls m316.term :=
    distinctMessages m318.term m316.term (by decide +kernel)
  have apart58 : cls m318.term ≠ cls m313.term :=
    distinctMessages m318.term m313.term (by decide +kernel)
  have apart59 : cls m350.term ≠ cls m353.term :=
    distinctMessages m350.term m353.term (by decide +kernel)
  have apart60 : cls m350.term ≠ cls m329.term :=
    distinctMessages m350.term m329.term (by decide +kernel)
  have apart61 : cls m350.term ≠ cls m328.term :=
    distinctMessages m350.term m328.term (by decide +kernel)
  have apart62 : cls m350.term ≠ cls m334.term :=
    distinctMessages m350.term m334.term (by decide +kernel)
  have apart63 : cls m350.term ≠ cls m344.term :=
    distinctMessages m350.term m344.term (by decide +kernel)
  have apart64 : cls m350.term ≠ cls m338.term :=
    distinctMessages m350.term m338.term (by decide +kernel)
  have apart65 : cls m350.term ≠ cls m346.term :=
    distinctMessages m350.term m346.term (by decide +kernel)
  have apart66 : cls m350.term ≠ cls m352.term :=
    distinctMessages m350.term m352.term (by decide +kernel)
  have apart67 : cls m350.term ≠ cls m354.term :=
    distinctMessages m350.term m354.term (by decide +kernel)
  have apart68 : cls m350.term ≠ cls m319.term :=
    distinctMessages m350.term m319.term (by decide +kernel)
  have apart69 : cls m350.term ≠ cls m311.term :=
    distinctMessages m350.term m311.term (by decide +kernel)
  have apart70 : cls m350.term ≠ cls m320.term :=
    distinctMessages m350.term m320.term (by decide +kernel)
  have apart71 : cls m350.term ≠ cls m315.term :=
    distinctMessages m350.term m315.term (by decide +kernel)
  have apart72 : cls m350.term ≠ cls m332.term :=
    distinctMessages m350.term m332.term (by decide +kernel)
  have apart73 : cls m350.term ≠ cls m343.term :=
    distinctMessages m350.term m343.term (by decide +kernel)
  have apart74 : cls m350.term ≠ cls m336.term :=
    distinctMessages m350.term m336.term (by decide +kernel)
  have apart75 : cls m350.term ≠ cls m345.term :=
    distinctMessages m350.term m345.term (by decide +kernel)
  have apart76 : cls m350.term ≠ cls m341.term :=
    distinctMessages m350.term m341.term (by decide +kernel)
  have apart77 : cls m350.term ≠ cls m348.term :=
    distinctMessages m350.term m348.term (by decide +kernel)
  have apart78 : cls m350.term ≠ cls m325.term :=
    distinctMessages m350.term m325.term (by decide +kernel)
  have apart79 : cls m350.term ≠ cls m326.term :=
    distinctMessages m350.term m326.term (by decide +kernel)
  have apart80 : cls m350.term ≠ cls m322.term :=
    distinctMessages m350.term m322.term (by decide +kernel)
  have apart81 : cls m350.term ≠ cls m323.term :=
    distinctMessages m350.term m323.term (by decide +kernel)
  have apart82 : cls m350.term ≠ cls m312.term :=
    distinctMessages m350.term m312.term (by decide +kernel)
  have apart83 : cls m350.term ≠ cls m339.term :=
    distinctMessages m350.term m339.term (by decide +kernel)
  have apart84 : cls m350.term ≠ cls m347.term :=
    distinctMessages m350.term m347.term (by decide +kernel)
  have apart85 : cls m350.term ≠ cls m316.term :=
    distinctMessages m350.term m316.term (by decide +kernel)
  have apart86 : cls m350.term ≠ cls m313.term :=
    distinctMessages m350.term m313.term (by decide +kernel)
  have apart87 : cls m353.term ≠ cls m329.term :=
    distinctMessages m353.term m329.term (by decide +kernel)
  have apart88 : cls m353.term ≠ cls m328.term :=
    distinctMessages m353.term m328.term (by decide +kernel)
  have apart89 : cls m353.term ≠ cls m334.term :=
    distinctMessages m353.term m334.term (by decide +kernel)
  have apart90 : cls m353.term ≠ cls m344.term :=
    distinctMessages m353.term m344.term (by decide +kernel)
  have apart91 : cls m353.term ≠ cls m338.term :=
    distinctMessages m353.term m338.term (by decide +kernel)
  have apart92 : cls m353.term ≠ cls m346.term :=
    distinctMessages m353.term m346.term (by decide +kernel)
  have apart93 : cls m353.term ≠ cls m352.term :=
    distinctMessages m353.term m352.term (by decide +kernel)
  have apart94 : cls m353.term ≠ cls m354.term :=
    distinctMessages m353.term m354.term (by decide +kernel)
  have apart95 : cls m353.term ≠ cls m319.term :=
    distinctMessages m353.term m319.term (by decide +kernel)
  have apart96 : cls m353.term ≠ cls m311.term :=
    distinctMessages m353.term m311.term (by decide +kernel)
  have apart97 : cls m353.term ≠ cls m320.term :=
    distinctMessages m353.term m320.term (by decide +kernel)
  have apart98 : cls m353.term ≠ cls m315.term :=
    distinctMessages m353.term m315.term (by decide +kernel)
  have apart99 : cls m353.term ≠ cls m332.term :=
    distinctMessages m353.term m332.term (by decide +kernel)
  have apart100 : cls m353.term ≠ cls m343.term :=
    distinctMessages m353.term m343.term (by decide +kernel)
  have apart101 : cls m353.term ≠ cls m336.term :=
    distinctMessages m353.term m336.term (by decide +kernel)
  have apart102 : cls m353.term ≠ cls m345.term :=
    distinctMessages m353.term m345.term (by decide +kernel)
  have apart103 : cls m353.term ≠ cls m341.term :=
    distinctMessages m353.term m341.term (by decide +kernel)
  have apart104 : cls m353.term ≠ cls m348.term :=
    distinctMessages m353.term m348.term (by decide +kernel)
  have apart105 : cls m353.term ≠ cls m325.term :=
    distinctMessages m353.term m325.term (by decide +kernel)
  have apart106 : cls m353.term ≠ cls m326.term :=
    distinctMessages m353.term m326.term (by decide +kernel)
  have apart107 : cls m353.term ≠ cls m322.term :=
    distinctMessages m353.term m322.term (by decide +kernel)
  have apart108 : cls m353.term ≠ cls m323.term :=
    distinctMessages m353.term m323.term (by decide +kernel)
  have apart109 : cls m353.term ≠ cls m312.term :=
    distinctMessages m353.term m312.term (by decide +kernel)
  have apart110 : cls m353.term ≠ cls m339.term :=
    distinctMessages m353.term m339.term (by decide +kernel)
  have apart111 : cls m353.term ≠ cls m347.term :=
    distinctMessages m353.term m347.term (by decide +kernel)
  have apart112 : cls m353.term ≠ cls m316.term :=
    distinctMessages m353.term m316.term (by decide +kernel)
  have apart113 : cls m353.term ≠ cls m313.term :=
    distinctMessages m353.term m313.term (by decide +kernel)
  have apart114 : cls m329.term ≠ cls m328.term :=
    distinctMessages m329.term m328.term (by decide +kernel)
  have apart115 : cls m329.term ≠ cls m334.term :=
    distinctMessages m329.term m334.term (by decide +kernel)
  have apart116 : cls m329.term ≠ cls m344.term :=
    distinctMessages m329.term m344.term (by decide +kernel)
  have apart117 : cls m329.term ≠ cls m338.term :=
    distinctMessages m329.term m338.term (by decide +kernel)
  have apart118 : cls m329.term ≠ cls m346.term :=
    distinctMessages m329.term m346.term (by decide +kernel)
  have apart119 : cls m329.term ≠ cls m352.term :=
    distinctMessages m329.term m352.term (by decide +kernel)
  have apart120 : cls m329.term ≠ cls m354.term :=
    distinctMessages m329.term m354.term (by decide +kernel)
  have apart121 : cls m329.term ≠ cls m319.term :=
    distinctMessages m329.term m319.term (by decide +kernel)
  have apart122 : cls m329.term ≠ cls m311.term :=
    distinctMessages m329.term m311.term (by decide +kernel)
  have apart123 : cls m329.term ≠ cls m320.term :=
    distinctMessages m329.term m320.term (by decide +kernel)
  have apart124 : cls m329.term ≠ cls m315.term :=
    distinctMessages m329.term m315.term (by decide +kernel)
  have apart125 : cls m329.term ≠ cls m332.term :=
    distinctMessages m329.term m332.term (by decide +kernel)
  have apart126 : cls m329.term ≠ cls m343.term :=
    distinctMessages m329.term m343.term (by decide +kernel)
  have apart127 : cls m329.term ≠ cls m336.term :=
    distinctMessages m329.term m336.term (by decide +kernel)
  have apart128 : cls m329.term ≠ cls m345.term :=
    distinctMessages m329.term m345.term (by decide +kernel)
  have apart129 : cls m329.term ≠ cls m341.term :=
    distinctMessages m329.term m341.term (by decide +kernel)
  have apart130 : cls m329.term ≠ cls m348.term :=
    distinctMessages m329.term m348.term (by decide +kernel)
  have apart131 : cls m329.term ≠ cls m325.term :=
    distinctMessages m329.term m325.term (by decide +kernel)
  have apart132 : cls m329.term ≠ cls m326.term :=
    distinctMessages m329.term m326.term (by decide +kernel)
  have apart133 : cls m329.term ≠ cls m322.term :=
    distinctMessages m329.term m322.term (by decide +kernel)
  have apart134 : cls m329.term ≠ cls m323.term :=
    distinctMessages m329.term m323.term (by decide +kernel)
  have apart135 : cls m329.term ≠ cls m312.term :=
    distinctMessages m329.term m312.term (by decide +kernel)
  have apart136 : cls m329.term ≠ cls m339.term :=
    distinctMessages m329.term m339.term (by decide +kernel)
  have apart137 : cls m329.term ≠ cls m347.term :=
    distinctMessages m329.term m347.term (by decide +kernel)
  have apart138 : cls m329.term ≠ cls m316.term :=
    distinctMessages m329.term m316.term (by decide +kernel)
  have apart139 : cls m329.term ≠ cls m313.term :=
    distinctMessages m329.term m313.term (by decide +kernel)
  have apart140 : cls m328.term ≠ cls m334.term :=
    distinctMessages m328.term m334.term (by decide +kernel)
  have apart141 : cls m328.term ≠ cls m344.term :=
    distinctMessages m328.term m344.term (by decide +kernel)
  have apart142 : cls m328.term ≠ cls m338.term :=
    distinctMessages m328.term m338.term (by decide +kernel)
  have apart143 : cls m328.term ≠ cls m346.term :=
    distinctMessages m328.term m346.term (by decide +kernel)
  have apart144 : cls m328.term ≠ cls m352.term :=
    distinctMessages m328.term m352.term (by decide +kernel)
  have apart145 : cls m328.term ≠ cls m354.term :=
    distinctMessages m328.term m354.term (by decide +kernel)
  have apart146 : cls m328.term ≠ cls m319.term :=
    distinctMessages m328.term m319.term (by decide +kernel)
  have apart147 : cls m328.term ≠ cls m311.term :=
    distinctMessages m328.term m311.term (by decide +kernel)
  have apart148 : cls m328.term ≠ cls m320.term :=
    distinctMessages m328.term m320.term (by decide +kernel)
  have apart149 : cls m328.term ≠ cls m315.term :=
    distinctMessages m328.term m315.term (by decide +kernel)
  have apart150 : cls m328.term ≠ cls m332.term :=
    distinctMessages m328.term m332.term (by decide +kernel)
  have apart151 : cls m328.term ≠ cls m343.term :=
    distinctMessages m328.term m343.term (by decide +kernel)
  have apart152 : cls m328.term ≠ cls m336.term :=
    distinctMessages m328.term m336.term (by decide +kernel)
  have apart153 : cls m328.term ≠ cls m345.term :=
    distinctMessages m328.term m345.term (by decide +kernel)
  have apart154 : cls m328.term ≠ cls m341.term :=
    distinctMessages m328.term m341.term (by decide +kernel)
  have apart155 : cls m328.term ≠ cls m348.term :=
    distinctMessages m328.term m348.term (by decide +kernel)
  have apart156 : cls m328.term ≠ cls m325.term :=
    distinctMessages m328.term m325.term (by decide +kernel)
  have apart157 : cls m328.term ≠ cls m326.term :=
    distinctMessages m328.term m326.term (by decide +kernel)
  have apart158 : cls m328.term ≠ cls m322.term :=
    distinctMessages m328.term m322.term (by decide +kernel)
  have apart159 : cls m328.term ≠ cls m323.term :=
    distinctMessages m328.term m323.term (by decide +kernel)
  have apart160 : cls m328.term ≠ cls m312.term :=
    distinctMessages m328.term m312.term (by decide +kernel)
  have apart161 : cls m328.term ≠ cls m339.term :=
    distinctMessages m328.term m339.term (by decide +kernel)
  have apart162 : cls m328.term ≠ cls m347.term :=
    distinctMessages m328.term m347.term (by decide +kernel)
  have apart163 : cls m328.term ≠ cls m316.term :=
    distinctMessages m328.term m316.term (by decide +kernel)
  have apart164 : cls m328.term ≠ cls m313.term :=
    distinctMessages m328.term m313.term (by decide +kernel)
  have apart165 : cls m334.term ≠ cls m344.term :=
    distinctMessages m334.term m344.term (by decide +kernel)
  have apart166 : cls m334.term ≠ cls m338.term :=
    distinctMessages m334.term m338.term (by decide +kernel)
  have apart167 : cls m334.term ≠ cls m346.term :=
    distinctMessages m334.term m346.term (by decide +kernel)
  have apart168 : cls m334.term ≠ cls m352.term :=
    distinctMessages m334.term m352.term (by decide +kernel)
  have apart169 : cls m334.term ≠ cls m354.term :=
    distinctMessages m334.term m354.term (by decide +kernel)
  have apart170 : cls m334.term ≠ cls m319.term :=
    distinctMessages m334.term m319.term (by decide +kernel)
  have apart171 : cls m334.term ≠ cls m311.term :=
    distinctMessages m334.term m311.term (by decide +kernel)
  have apart172 : cls m334.term ≠ cls m320.term :=
    distinctMessages m334.term m320.term (by decide +kernel)
  have apart173 : cls m334.term ≠ cls m315.term :=
    distinctMessages m334.term m315.term (by decide +kernel)
  have apart174 : cls m334.term ≠ cls m332.term :=
    distinctMessages m334.term m332.term (by decide +kernel)
  have apart175 : cls m334.term ≠ cls m343.term :=
    distinctMessages m334.term m343.term (by decide +kernel)
  have apart176 : cls m334.term ≠ cls m336.term :=
    distinctMessages m334.term m336.term (by decide +kernel)
  have apart177 : cls m334.term ≠ cls m345.term :=
    distinctMessages m334.term m345.term (by decide +kernel)
  have apart178 : cls m334.term ≠ cls m341.term :=
    distinctMessages m334.term m341.term (by decide +kernel)
  have apart179 : cls m334.term ≠ cls m348.term :=
    distinctMessages m334.term m348.term (by decide +kernel)
  have apart180 : cls m334.term ≠ cls m325.term :=
    distinctMessages m334.term m325.term (by decide +kernel)
  have apart181 : cls m334.term ≠ cls m326.term :=
    distinctMessages m334.term m326.term (by decide +kernel)
  have apart182 : cls m334.term ≠ cls m322.term :=
    distinctMessages m334.term m322.term (by decide +kernel)
  have apart183 : cls m334.term ≠ cls m323.term :=
    distinctMessages m334.term m323.term (by decide +kernel)
  have apart184 : cls m334.term ≠ cls m312.term :=
    distinctMessages m334.term m312.term (by decide +kernel)
  have apart185 : cls m334.term ≠ cls m339.term :=
    distinctMessages m334.term m339.term (by decide +kernel)
  have apart186 : cls m334.term ≠ cls m347.term :=
    distinctMessages m334.term m347.term (by decide +kernel)
  have apart187 : cls m334.term ≠ cls m316.term :=
    distinctMessages m334.term m316.term (by decide +kernel)
  have apart188 : cls m334.term ≠ cls m313.term :=
    distinctMessages m334.term m313.term (by decide +kernel)
  have apart189 : cls m344.term ≠ cls m338.term :=
    distinctMessages m344.term m338.term (by decide +kernel)
  have apart190 : cls m344.term ≠ cls m346.term :=
    distinctMessages m344.term m346.term (by decide +kernel)
  have apart191 : cls m344.term ≠ cls m352.term :=
    distinctMessages m344.term m352.term (by decide +kernel)
  have apart192 : cls m344.term ≠ cls m354.term :=
    distinctMessages m344.term m354.term (by decide +kernel)
  have apart193 : cls m344.term ≠ cls m319.term :=
    distinctMessages m344.term m319.term (by decide +kernel)
  have apart194 : cls m344.term ≠ cls m311.term :=
    distinctMessages m344.term m311.term (by decide +kernel)
  have apart195 : cls m344.term ≠ cls m320.term :=
    distinctMessages m344.term m320.term (by decide +kernel)
  have apart196 : cls m344.term ≠ cls m315.term :=
    distinctMessages m344.term m315.term (by decide +kernel)
  have apart197 : cls m344.term ≠ cls m332.term :=
    distinctMessages m344.term m332.term (by decide +kernel)
  have apart198 : cls m344.term ≠ cls m343.term :=
    distinctMessages m344.term m343.term (by decide +kernel)
  have apart199 : cls m344.term ≠ cls m336.term :=
    distinctMessages m344.term m336.term (by decide +kernel)
  have apart200 : cls m344.term ≠ cls m345.term :=
    distinctMessages m344.term m345.term (by decide +kernel)
  have apart201 : cls m344.term ≠ cls m341.term :=
    distinctMessages m344.term m341.term (by decide +kernel)
  have apart202 : cls m344.term ≠ cls m348.term :=
    distinctMessages m344.term m348.term (by decide +kernel)
  have apart203 : cls m344.term ≠ cls m325.term :=
    distinctMessages m344.term m325.term (by decide +kernel)
  have apart204 : cls m344.term ≠ cls m326.term :=
    distinctMessages m344.term m326.term (by decide +kernel)
  have apart205 : cls m344.term ≠ cls m322.term :=
    distinctMessages m344.term m322.term (by decide +kernel)
  have apart206 : cls m344.term ≠ cls m323.term :=
    distinctMessages m344.term m323.term (by decide +kernel)
  have apart207 : cls m344.term ≠ cls m312.term :=
    distinctMessages m344.term m312.term (by decide +kernel)
  have apart208 : cls m344.term ≠ cls m339.term :=
    distinctMessages m344.term m339.term (by decide +kernel)
  have apart209 : cls m344.term ≠ cls m347.term :=
    distinctMessages m344.term m347.term (by decide +kernel)
  have apart210 : cls m344.term ≠ cls m316.term :=
    distinctMessages m344.term m316.term (by decide +kernel)
  have apart211 : cls m344.term ≠ cls m313.term :=
    distinctMessages m344.term m313.term (by decide +kernel)
  have apart212 : cls m338.term ≠ cls m346.term :=
    distinctMessages m338.term m346.term (by decide +kernel)
  have apart213 : cls m338.term ≠ cls m352.term :=
    distinctMessages m338.term m352.term (by decide +kernel)
  have apart214 : cls m338.term ≠ cls m354.term :=
    distinctMessages m338.term m354.term (by decide +kernel)
  have apart215 : cls m338.term ≠ cls m319.term :=
    distinctMessages m338.term m319.term (by decide +kernel)
  have apart216 : cls m338.term ≠ cls m311.term :=
    distinctMessages m338.term m311.term (by decide +kernel)
  have apart217 : cls m338.term ≠ cls m320.term :=
    distinctMessages m338.term m320.term (by decide +kernel)
  have apart218 : cls m338.term ≠ cls m315.term :=
    distinctMessages m338.term m315.term (by decide +kernel)
  have apart219 : cls m338.term ≠ cls m332.term :=
    distinctMessages m338.term m332.term (by decide +kernel)
  have apart220 : cls m338.term ≠ cls m343.term :=
    distinctMessages m338.term m343.term (by decide +kernel)
  have apart221 : cls m338.term ≠ cls m336.term :=
    distinctMessages m338.term m336.term (by decide +kernel)
  have apart222 : cls m338.term ≠ cls m345.term :=
    distinctMessages m338.term m345.term (by decide +kernel)
  have apart223 : cls m338.term ≠ cls m341.term :=
    distinctMessages m338.term m341.term (by decide +kernel)
  have apart224 : cls m338.term ≠ cls m348.term :=
    distinctMessages m338.term m348.term (by decide +kernel)
  have apart225 : cls m338.term ≠ cls m325.term :=
    distinctMessages m338.term m325.term (by decide +kernel)
  have apart226 : cls m338.term ≠ cls m326.term :=
    distinctMessages m338.term m326.term (by decide +kernel)
  have apart227 : cls m338.term ≠ cls m322.term :=
    distinctMessages m338.term m322.term (by decide +kernel)
  have apart228 : cls m338.term ≠ cls m323.term :=
    distinctMessages m338.term m323.term (by decide +kernel)
  have apart229 : cls m338.term ≠ cls m312.term :=
    distinctMessages m338.term m312.term (by decide +kernel)
  have apart230 : cls m338.term ≠ cls m339.term :=
    distinctMessages m338.term m339.term (by decide +kernel)
  have apart231 : cls m338.term ≠ cls m347.term :=
    distinctMessages m338.term m347.term (by decide +kernel)
  have apart232 : cls m338.term ≠ cls m316.term :=
    distinctMessages m338.term m316.term (by decide +kernel)
  have apart233 : cls m338.term ≠ cls m313.term :=
    distinctMessages m338.term m313.term (by decide +kernel)
  have apart234 : cls m346.term ≠ cls m352.term :=
    distinctMessages m346.term m352.term (by decide +kernel)
  have apart235 : cls m346.term ≠ cls m354.term :=
    distinctMessages m346.term m354.term (by decide +kernel)
  have apart236 : cls m346.term ≠ cls m319.term :=
    distinctMessages m346.term m319.term (by decide +kernel)
  have apart237 : cls m346.term ≠ cls m311.term :=
    distinctMessages m346.term m311.term (by decide +kernel)
  have apart238 : cls m346.term ≠ cls m320.term :=
    distinctMessages m346.term m320.term (by decide +kernel)
  have apart239 : cls m346.term ≠ cls m315.term :=
    distinctMessages m346.term m315.term (by decide +kernel)
  have apart240 : cls m346.term ≠ cls m332.term :=
    distinctMessages m346.term m332.term (by decide +kernel)
  have apart241 : cls m346.term ≠ cls m343.term :=
    distinctMessages m346.term m343.term (by decide +kernel)
  have apart242 : cls m346.term ≠ cls m336.term :=
    distinctMessages m346.term m336.term (by decide +kernel)
  have apart243 : cls m346.term ≠ cls m345.term :=
    distinctMessages m346.term m345.term (by decide +kernel)
  have apart244 : cls m346.term ≠ cls m341.term :=
    distinctMessages m346.term m341.term (by decide +kernel)
  have apart245 : cls m346.term ≠ cls m348.term :=
    distinctMessages m346.term m348.term (by decide +kernel)
  have apart246 : cls m346.term ≠ cls m325.term :=
    distinctMessages m346.term m325.term (by decide +kernel)
  have apart247 : cls m346.term ≠ cls m326.term :=
    distinctMessages m346.term m326.term (by decide +kernel)
  have apart248 : cls m346.term ≠ cls m322.term :=
    distinctMessages m346.term m322.term (by decide +kernel)
  have apart249 : cls m346.term ≠ cls m323.term :=
    distinctMessages m346.term m323.term (by decide +kernel)
  have apart250 : cls m346.term ≠ cls m312.term :=
    distinctMessages m346.term m312.term (by decide +kernel)
  have apart251 : cls m346.term ≠ cls m339.term :=
    distinctMessages m346.term m339.term (by decide +kernel)
  have apart252 : cls m346.term ≠ cls m347.term :=
    distinctMessages m346.term m347.term (by decide +kernel)
  have apart253 : cls m346.term ≠ cls m316.term :=
    distinctMessages m346.term m316.term (by decide +kernel)
  have apart254 : cls m346.term ≠ cls m313.term :=
    distinctMessages m346.term m313.term (by decide +kernel)
  have apart255 : cls m352.term ≠ cls m354.term :=
    distinctMessages m352.term m354.term (by decide +kernel)
  have apart256 : cls m352.term ≠ cls m319.term :=
    distinctMessages m352.term m319.term (by decide +kernel)
  have apart257 : cls m352.term ≠ cls m311.term :=
    distinctMessages m352.term m311.term (by decide +kernel)
  have apart258 : cls m352.term ≠ cls m320.term :=
    distinctMessages m352.term m320.term (by decide +kernel)
  have apart259 : cls m352.term ≠ cls m315.term :=
    distinctMessages m352.term m315.term (by decide +kernel)
  have apart260 : cls m352.term ≠ cls m332.term :=
    distinctMessages m352.term m332.term (by decide +kernel)
  have apart261 : cls m352.term ≠ cls m343.term :=
    distinctMessages m352.term m343.term (by decide +kernel)
  have apart262 : cls m352.term ≠ cls m336.term :=
    distinctMessages m352.term m336.term (by decide +kernel)
  have apart263 : cls m352.term ≠ cls m345.term :=
    distinctMessages m352.term m345.term (by decide +kernel)
  have apart264 : cls m352.term ≠ cls m341.term :=
    distinctMessages m352.term m341.term (by decide +kernel)
  have apart265 : cls m352.term ≠ cls m348.term :=
    distinctMessages m352.term m348.term (by decide +kernel)
  have apart266 : cls m352.term ≠ cls m325.term :=
    distinctMessages m352.term m325.term (by decide +kernel)
  have apart267 : cls m352.term ≠ cls m326.term :=
    distinctMessages m352.term m326.term (by decide +kernel)
  have apart268 : cls m352.term ≠ cls m322.term :=
    distinctMessages m352.term m322.term (by decide +kernel)
  have apart269 : cls m352.term ≠ cls m323.term :=
    distinctMessages m352.term m323.term (by decide +kernel)
  have apart270 : cls m352.term ≠ cls m312.term :=
    distinctMessages m352.term m312.term (by decide +kernel)
  have apart271 : cls m352.term ≠ cls m339.term :=
    distinctMessages m352.term m339.term (by decide +kernel)
  have apart272 : cls m352.term ≠ cls m347.term :=
    distinctMessages m352.term m347.term (by decide +kernel)
  have apart273 : cls m352.term ≠ cls m316.term :=
    distinctMessages m352.term m316.term (by decide +kernel)
  have apart274 : cls m352.term ≠ cls m313.term :=
    distinctMessages m352.term m313.term (by decide +kernel)
  have apart275 : cls m354.term ≠ cls m319.term :=
    distinctMessages m354.term m319.term (by decide +kernel)
  have apart276 : cls m354.term ≠ cls m311.term :=
    distinctMessages m354.term m311.term (by decide +kernel)
  have apart277 : cls m354.term ≠ cls m320.term :=
    distinctMessages m354.term m320.term (by decide +kernel)
  have apart278 : cls m354.term ≠ cls m315.term :=
    distinctMessages m354.term m315.term (by decide +kernel)
  have apart279 : cls m354.term ≠ cls m332.term :=
    distinctMessages m354.term m332.term (by decide +kernel)
  have apart280 : cls m354.term ≠ cls m343.term :=
    distinctMessages m354.term m343.term (by decide +kernel)
  have apart281 : cls m354.term ≠ cls m336.term :=
    distinctMessages m354.term m336.term (by decide +kernel)
  have apart282 : cls m354.term ≠ cls m345.term :=
    distinctMessages m354.term m345.term (by decide +kernel)
  have apart283 : cls m354.term ≠ cls m341.term :=
    distinctMessages m354.term m341.term (by decide +kernel)
  have apart284 : cls m354.term ≠ cls m348.term :=
    distinctMessages m354.term m348.term (by decide +kernel)
  have apart285 : cls m354.term ≠ cls m325.term :=
    distinctMessages m354.term m325.term (by decide +kernel)
  have apart286 : cls m354.term ≠ cls m326.term :=
    distinctMessages m354.term m326.term (by decide +kernel)
  have apart287 : cls m354.term ≠ cls m322.term :=
    distinctMessages m354.term m322.term (by decide +kernel)
  have apart288 : cls m354.term ≠ cls m323.term :=
    distinctMessages m354.term m323.term (by decide +kernel)
  have apart289 : cls m354.term ≠ cls m312.term :=
    distinctMessages m354.term m312.term (by decide +kernel)
  have apart290 : cls m354.term ≠ cls m339.term :=
    distinctMessages m354.term m339.term (by decide +kernel)
  have apart291 : cls m354.term ≠ cls m347.term :=
    distinctMessages m354.term m347.term (by decide +kernel)
  have apart292 : cls m354.term ≠ cls m316.term :=
    distinctMessages m354.term m316.term (by decide +kernel)
  have apart293 : cls m354.term ≠ cls m313.term :=
    distinctMessages m354.term m313.term (by decide +kernel)
  have apart294 : cls m319.term ≠ cls m311.term :=
    distinctMessages m319.term m311.term (by decide +kernel)
  have apart295 : cls m319.term ≠ cls m320.term :=
    distinctMessages m319.term m320.term (by decide +kernel)
  have apart296 : cls m319.term ≠ cls m315.term :=
    distinctMessages m319.term m315.term (by decide +kernel)
  have apart297 : cls m319.term ≠ cls m332.term :=
    distinctMessages m319.term m332.term (by decide +kernel)
  have apart298 : cls m319.term ≠ cls m343.term :=
    distinctMessages m319.term m343.term (by decide +kernel)
  have apart299 : cls m319.term ≠ cls m336.term :=
    distinctMessages m319.term m336.term (by decide +kernel)
  have apart300 : cls m319.term ≠ cls m345.term :=
    distinctMessages m319.term m345.term (by decide +kernel)
  have apart301 : cls m319.term ≠ cls m341.term :=
    distinctMessages m319.term m341.term (by decide +kernel)
  have apart302 : cls m319.term ≠ cls m348.term :=
    distinctMessages m319.term m348.term (by decide +kernel)
  have apart303 : cls m319.term ≠ cls m325.term :=
    distinctMessages m319.term m325.term (by decide +kernel)
  have apart304 : cls m319.term ≠ cls m326.term :=
    distinctMessages m319.term m326.term (by decide +kernel)
  have apart305 : cls m319.term ≠ cls m322.term :=
    distinctMessages m319.term m322.term (by decide +kernel)
  have apart306 : cls m319.term ≠ cls m323.term :=
    distinctMessages m319.term m323.term (by decide +kernel)
  have apart307 : cls m319.term ≠ cls m312.term :=
    distinctMessages m319.term m312.term (by decide +kernel)
  have apart308 : cls m319.term ≠ cls m339.term :=
    distinctMessages m319.term m339.term (by decide +kernel)
  have apart309 : cls m319.term ≠ cls m347.term :=
    distinctMessages m319.term m347.term (by decide +kernel)
  have apart310 : cls m319.term ≠ cls m316.term :=
    distinctMessages m319.term m316.term (by decide +kernel)
  have apart311 : cls m319.term ≠ cls m313.term :=
    distinctMessages m319.term m313.term (by decide +kernel)
  have apart312 : cls m311.term ≠ cls m320.term :=
    distinctMessages m311.term m320.term (by decide +kernel)
  have apart313 : cls m311.term ≠ cls m315.term :=
    distinctMessages m311.term m315.term (by decide +kernel)
  have apart314 : cls m311.term ≠ cls m332.term :=
    distinctMessages m311.term m332.term (by decide +kernel)
  have apart315 : cls m311.term ≠ cls m343.term :=
    distinctMessages m311.term m343.term (by decide +kernel)
  have apart316 : cls m311.term ≠ cls m336.term :=
    distinctMessages m311.term m336.term (by decide +kernel)
  have apart317 : cls m311.term ≠ cls m345.term :=
    distinctMessages m311.term m345.term (by decide +kernel)
  have apart318 : cls m311.term ≠ cls m341.term :=
    distinctMessages m311.term m341.term (by decide +kernel)
  have apart319 : cls m311.term ≠ cls m348.term :=
    distinctMessages m311.term m348.term (by decide +kernel)
  have apart320 : cls m311.term ≠ cls m325.term :=
    distinctMessages m311.term m325.term (by decide +kernel)
  have apart321 : cls m311.term ≠ cls m326.term :=
    distinctMessages m311.term m326.term (by decide +kernel)
  have apart322 : cls m311.term ≠ cls m322.term :=
    distinctMessages m311.term m322.term (by decide +kernel)
  have apart323 : cls m311.term ≠ cls m323.term :=
    distinctMessages m311.term m323.term (by decide +kernel)
  have apart324 : cls m311.term ≠ cls m312.term :=
    distinctMessages m311.term m312.term (by decide +kernel)
  have apart325 : cls m311.term ≠ cls m339.term :=
    distinctMessages m311.term m339.term (by decide +kernel)
  have apart326 : cls m311.term ≠ cls m347.term :=
    distinctMessages m311.term m347.term (by decide +kernel)
  have apart327 : cls m311.term ≠ cls m316.term :=
    distinctMessages m311.term m316.term (by decide +kernel)
  have apart328 : cls m311.term ≠ cls m313.term :=
    distinctMessages m311.term m313.term (by decide +kernel)
  have apart329 : cls m320.term ≠ cls m315.term :=
    distinctMessages m320.term m315.term (by decide +kernel)
  have apart330 : cls m320.term ≠ cls m332.term :=
    distinctMessages m320.term m332.term (by decide +kernel)
  have apart331 : cls m320.term ≠ cls m343.term :=
    distinctMessages m320.term m343.term (by decide +kernel)
  have apart332 : cls m320.term ≠ cls m336.term :=
    distinctMessages m320.term m336.term (by decide +kernel)
  have apart333 : cls m320.term ≠ cls m345.term :=
    distinctMessages m320.term m345.term (by decide +kernel)
  have apart334 : cls m320.term ≠ cls m341.term :=
    distinctMessages m320.term m341.term (by decide +kernel)
  have apart335 : cls m320.term ≠ cls m348.term :=
    distinctMessages m320.term m348.term (by decide +kernel)
  have apart336 : cls m320.term ≠ cls m325.term :=
    distinctMessages m320.term m325.term (by decide +kernel)
  have apart337 : cls m320.term ≠ cls m326.term :=
    distinctMessages m320.term m326.term (by decide +kernel)
  have apart338 : cls m320.term ≠ cls m322.term :=
    distinctMessages m320.term m322.term (by decide +kernel)
  have apart339 : cls m320.term ≠ cls m323.term :=
    distinctMessages m320.term m323.term (by decide +kernel)
  have apart340 : cls m320.term ≠ cls m312.term :=
    distinctMessages m320.term m312.term (by decide +kernel)
  have apart341 : cls m320.term ≠ cls m339.term :=
    distinctMessages m320.term m339.term (by decide +kernel)
  have apart342 : cls m320.term ≠ cls m347.term :=
    distinctMessages m320.term m347.term (by decide +kernel)
  have apart343 : cls m320.term ≠ cls m316.term :=
    distinctMessages m320.term m316.term (by decide +kernel)
  have apart344 : cls m320.term ≠ cls m313.term :=
    distinctMessages m320.term m313.term (by decide +kernel)
  have apart345 : cls m315.term ≠ cls m332.term :=
    distinctMessages m315.term m332.term (by decide +kernel)
  have apart346 : cls m315.term ≠ cls m343.term :=
    distinctMessages m315.term m343.term (by decide +kernel)
  have apart347 : cls m315.term ≠ cls m336.term :=
    distinctMessages m315.term m336.term (by decide +kernel)
  have apart348 : cls m315.term ≠ cls m345.term :=
    distinctMessages m315.term m345.term (by decide +kernel)
  have apart349 : cls m315.term ≠ cls m341.term :=
    distinctMessages m315.term m341.term (by decide +kernel)
  have apart350 : cls m315.term ≠ cls m348.term :=
    distinctMessages m315.term m348.term (by decide +kernel)
  have apart351 : cls m315.term ≠ cls m325.term :=
    distinctMessages m315.term m325.term (by decide +kernel)
  have apart352 : cls m315.term ≠ cls m326.term :=
    distinctMessages m315.term m326.term (by decide +kernel)
  have apart353 : cls m315.term ≠ cls m322.term :=
    distinctMessages m315.term m322.term (by decide +kernel)
  have apart354 : cls m315.term ≠ cls m323.term :=
    distinctMessages m315.term m323.term (by decide +kernel)
  have apart355 : cls m315.term ≠ cls m312.term :=
    distinctMessages m315.term m312.term (by decide +kernel)
  have apart356 : cls m315.term ≠ cls m339.term :=
    distinctMessages m315.term m339.term (by decide +kernel)
  have apart357 : cls m315.term ≠ cls m347.term :=
    distinctMessages m315.term m347.term (by decide +kernel)
  have apart358 : cls m315.term ≠ cls m316.term :=
    distinctMessages m315.term m316.term (by decide +kernel)
  have apart359 : cls m315.term ≠ cls m313.term :=
    distinctMessages m315.term m313.term (by decide +kernel)
  have apart360 : cls m332.term ≠ cls m343.term :=
    distinctMessages m332.term m343.term (by decide +kernel)
  have apart361 : cls m332.term ≠ cls m336.term :=
    distinctMessages m332.term m336.term (by decide +kernel)
  have apart362 : cls m332.term ≠ cls m345.term :=
    distinctMessages m332.term m345.term (by decide +kernel)
  have apart363 : cls m332.term ≠ cls m341.term :=
    distinctMessages m332.term m341.term (by decide +kernel)
  have apart364 : cls m332.term ≠ cls m348.term :=
    distinctMessages m332.term m348.term (by decide +kernel)
  have apart365 : cls m332.term ≠ cls m325.term :=
    distinctMessages m332.term m325.term (by decide +kernel)
  have apart366 : cls m332.term ≠ cls m326.term :=
    distinctMessages m332.term m326.term (by decide +kernel)
  have apart367 : cls m332.term ≠ cls m322.term :=
    distinctMessages m332.term m322.term (by decide +kernel)
  have apart368 : cls m332.term ≠ cls m323.term :=
    distinctMessages m332.term m323.term (by decide +kernel)
  have apart369 : cls m332.term ≠ cls m312.term :=
    distinctMessages m332.term m312.term (by decide +kernel)
  have apart370 : cls m332.term ≠ cls m339.term :=
    distinctMessages m332.term m339.term (by decide +kernel)
  have apart371 : cls m332.term ≠ cls m347.term :=
    distinctMessages m332.term m347.term (by decide +kernel)
  have apart372 : cls m332.term ≠ cls m316.term :=
    distinctMessages m332.term m316.term (by decide +kernel)
  have apart373 : cls m332.term ≠ cls m313.term :=
    distinctMessages m332.term m313.term (by decide +kernel)
  have apart374 : cls m343.term ≠ cls m336.term :=
    distinctMessages m343.term m336.term (by decide +kernel)
  have apart375 : cls m343.term ≠ cls m345.term :=
    distinctMessages m343.term m345.term (by decide +kernel)
  have apart376 : cls m343.term ≠ cls m341.term :=
    distinctMessages m343.term m341.term (by decide +kernel)
  have apart377 : cls m343.term ≠ cls m348.term :=
    distinctMessages m343.term m348.term (by decide +kernel)
  have apart378 : cls m343.term ≠ cls m325.term :=
    distinctMessages m343.term m325.term (by decide +kernel)
  have apart379 : cls m343.term ≠ cls m326.term :=
    distinctMessages m343.term m326.term (by decide +kernel)
  have apart380 : cls m343.term ≠ cls m322.term :=
    distinctMessages m343.term m322.term (by decide +kernel)
  have apart381 : cls m343.term ≠ cls m323.term :=
    distinctMessages m343.term m323.term (by decide +kernel)
  have apart382 : cls m343.term ≠ cls m312.term :=
    distinctMessages m343.term m312.term (by decide +kernel)
  have apart383 : cls m343.term ≠ cls m339.term :=
    distinctMessages m343.term m339.term (by decide +kernel)
  have apart384 : cls m343.term ≠ cls m347.term :=
    distinctMessages m343.term m347.term (by decide +kernel)
  have apart385 : cls m343.term ≠ cls m316.term :=
    distinctMessages m343.term m316.term (by decide +kernel)
  have apart386 : cls m343.term ≠ cls m313.term :=
    distinctMessages m343.term m313.term (by decide +kernel)
  have apart387 : cls m336.term ≠ cls m345.term :=
    distinctMessages m336.term m345.term (by decide +kernel)
  have apart388 : cls m336.term ≠ cls m341.term :=
    distinctMessages m336.term m341.term (by decide +kernel)
  have apart389 : cls m336.term ≠ cls m348.term :=
    distinctMessages m336.term m348.term (by decide +kernel)
  have apart390 : cls m336.term ≠ cls m325.term :=
    distinctMessages m336.term m325.term (by decide +kernel)
  have apart391 : cls m336.term ≠ cls m326.term :=
    distinctMessages m336.term m326.term (by decide +kernel)
  have apart392 : cls m336.term ≠ cls m322.term :=
    distinctMessages m336.term m322.term (by decide +kernel)
  have apart393 : cls m336.term ≠ cls m323.term :=
    distinctMessages m336.term m323.term (by decide +kernel)
  have apart394 : cls m336.term ≠ cls m312.term :=
    distinctMessages m336.term m312.term (by decide +kernel)
  have apart395 : cls m336.term ≠ cls m339.term :=
    distinctMessages m336.term m339.term (by decide +kernel)
  have apart396 : cls m336.term ≠ cls m347.term :=
    distinctMessages m336.term m347.term (by decide +kernel)
  have apart397 : cls m336.term ≠ cls m316.term :=
    distinctMessages m336.term m316.term (by decide +kernel)
  have apart398 : cls m336.term ≠ cls m313.term :=
    distinctMessages m336.term m313.term (by decide +kernel)
  have apart399 : cls m345.term ≠ cls m341.term :=
    distinctMessages m345.term m341.term (by decide +kernel)
  have apart400 : cls m345.term ≠ cls m348.term :=
    distinctMessages m345.term m348.term (by decide +kernel)
  have apart401 : cls m345.term ≠ cls m325.term :=
    distinctMessages m345.term m325.term (by decide +kernel)
  have apart402 : cls m345.term ≠ cls m326.term :=
    distinctMessages m345.term m326.term (by decide +kernel)
  have apart403 : cls m345.term ≠ cls m322.term :=
    distinctMessages m345.term m322.term (by decide +kernel)
  have apart404 : cls m345.term ≠ cls m323.term :=
    distinctMessages m345.term m323.term (by decide +kernel)
  have apart405 : cls m345.term ≠ cls m312.term :=
    distinctMessages m345.term m312.term (by decide +kernel)
  have apart406 : cls m345.term ≠ cls m339.term :=
    distinctMessages m345.term m339.term (by decide +kernel)
  have apart407 : cls m345.term ≠ cls m347.term :=
    distinctMessages m345.term m347.term (by decide +kernel)
  have apart408 : cls m345.term ≠ cls m316.term :=
    distinctMessages m345.term m316.term (by decide +kernel)
  have apart409 : cls m345.term ≠ cls m313.term :=
    distinctMessages m345.term m313.term (by decide +kernel)
  have apart410 : cls m341.term ≠ cls m348.term :=
    distinctMessages m341.term m348.term (by decide +kernel)
  have apart411 : cls m341.term ≠ cls m325.term :=
    distinctMessages m341.term m325.term (by decide +kernel)
  have apart412 : cls m341.term ≠ cls m326.term :=
    distinctMessages m341.term m326.term (by decide +kernel)
  have apart413 : cls m341.term ≠ cls m322.term :=
    distinctMessages m341.term m322.term (by decide +kernel)
  have apart414 : cls m341.term ≠ cls m323.term :=
    distinctMessages m341.term m323.term (by decide +kernel)
  have apart415 : cls m341.term ≠ cls m312.term :=
    distinctMessages m341.term m312.term (by decide +kernel)
  have apart416 : cls m341.term ≠ cls m339.term :=
    distinctMessages m341.term m339.term (by decide +kernel)
  have apart417 : cls m341.term ≠ cls m347.term :=
    distinctMessages m341.term m347.term (by decide +kernel)
  have apart418 : cls m341.term ≠ cls m316.term :=
    distinctMessages m341.term m316.term (by decide +kernel)
  have apart419 : cls m341.term ≠ cls m313.term :=
    distinctMessages m341.term m313.term (by decide +kernel)
  have apart420 : cls m348.term ≠ cls m325.term :=
    distinctMessages m348.term m325.term (by decide +kernel)
  have apart421 : cls m348.term ≠ cls m326.term :=
    distinctMessages m348.term m326.term (by decide +kernel)
  have apart422 : cls m348.term ≠ cls m322.term :=
    distinctMessages m348.term m322.term (by decide +kernel)
  have apart423 : cls m348.term ≠ cls m323.term :=
    distinctMessages m348.term m323.term (by decide +kernel)
  have apart424 : cls m348.term ≠ cls m312.term :=
    distinctMessages m348.term m312.term (by decide +kernel)
  have apart425 : cls m348.term ≠ cls m339.term :=
    distinctMessages m348.term m339.term (by decide +kernel)
  have apart426 : cls m348.term ≠ cls m347.term :=
    distinctMessages m348.term m347.term (by decide +kernel)
  have apart427 : cls m348.term ≠ cls m316.term :=
    distinctMessages m348.term m316.term (by decide +kernel)
  have apart428 : cls m348.term ≠ cls m313.term :=
    distinctMessages m348.term m313.term (by decide +kernel)
  have apart429 : cls m325.term ≠ cls m326.term :=
    distinctMessages m325.term m326.term (by decide +kernel)
  have apart430 : cls m325.term ≠ cls m322.term :=
    distinctMessages m325.term m322.term (by decide +kernel)
  have apart431 : cls m325.term ≠ cls m323.term :=
    distinctMessages m325.term m323.term (by decide +kernel)
  have apart432 : cls m325.term ≠ cls m312.term :=
    distinctMessages m325.term m312.term (by decide +kernel)
  have apart433 : cls m325.term ≠ cls m339.term :=
    distinctMessages m325.term m339.term (by decide +kernel)
  have apart434 : cls m325.term ≠ cls m347.term :=
    distinctMessages m325.term m347.term (by decide +kernel)
  have apart435 : cls m325.term ≠ cls m316.term :=
    distinctMessages m325.term m316.term (by decide +kernel)
  have apart436 : cls m325.term ≠ cls m313.term :=
    distinctMessages m325.term m313.term (by decide +kernel)
  have apart437 : cls m326.term ≠ cls m322.term :=
    distinctMessages m326.term m322.term (by decide +kernel)
  have apart438 : cls m326.term ≠ cls m323.term :=
    distinctMessages m326.term m323.term (by decide +kernel)
  have apart439 : cls m326.term ≠ cls m312.term :=
    distinctMessages m326.term m312.term (by decide +kernel)
  have apart440 : cls m326.term ≠ cls m339.term :=
    distinctMessages m326.term m339.term (by decide +kernel)
  have apart441 : cls m326.term ≠ cls m347.term :=
    distinctMessages m326.term m347.term (by decide +kernel)
  have apart442 : cls m326.term ≠ cls m316.term :=
    distinctMessages m326.term m316.term (by decide +kernel)
  have apart443 : cls m326.term ≠ cls m313.term :=
    distinctMessages m326.term m313.term (by decide +kernel)
  have apart444 : cls m322.term ≠ cls m323.term :=
    distinctMessages m322.term m323.term (by decide +kernel)
  have apart445 : cls m322.term ≠ cls m312.term :=
    distinctMessages m322.term m312.term (by decide +kernel)
  have apart446 : cls m322.term ≠ cls m339.term :=
    distinctMessages m322.term m339.term (by decide +kernel)
  have apart447 : cls m322.term ≠ cls m347.term :=
    distinctMessages m322.term m347.term (by decide +kernel)
  have apart448 : cls m322.term ≠ cls m316.term :=
    distinctMessages m322.term m316.term (by decide +kernel)
  have apart449 : cls m322.term ≠ cls m313.term :=
    distinctMessages m322.term m313.term (by decide +kernel)
  have apart450 : cls m323.term ≠ cls m312.term :=
    distinctMessages m323.term m312.term (by decide +kernel)
  have apart451 : cls m323.term ≠ cls m339.term :=
    distinctMessages m323.term m339.term (by decide +kernel)
  have apart452 : cls m323.term ≠ cls m347.term :=
    distinctMessages m323.term m347.term (by decide +kernel)
  have apart453 : cls m323.term ≠ cls m316.term :=
    distinctMessages m323.term m316.term (by decide +kernel)
  have apart454 : cls m323.term ≠ cls m313.term :=
    distinctMessages m323.term m313.term (by decide +kernel)
  have apart455 : cls m312.term ≠ cls m339.term :=
    distinctMessages m312.term m339.term (by decide +kernel)
  have apart456 : cls m312.term ≠ cls m347.term :=
    distinctMessages m312.term m347.term (by decide +kernel)
  have apart457 : cls m312.term ≠ cls m316.term :=
    distinctMessages m312.term m316.term (by decide +kernel)
  have apart458 : cls m312.term ≠ cls m313.term :=
    distinctMessages m312.term m313.term (by decide +kernel)
  have apart459 : cls m339.term ≠ cls m347.term :=
    distinctMessages m339.term m347.term (by decide +kernel)
  have apart460 : cls m339.term ≠ cls m316.term :=
    distinctMessages m339.term m316.term (by decide +kernel)
  have apart461 : cls m339.term ≠ cls m313.term :=
    distinctMessages m339.term m313.term (by decide +kernel)
  have apart462 : cls m347.term ≠ cls m316.term :=
    distinctMessages m347.term m316.term (by decide +kernel)
  have apart463 : cls m347.term ≠ cls m313.term :=
    distinctMessages m347.term m313.term (by decide +kernel)
  have apart464 : cls m316.term ≠ cls m313.term :=
    distinctMessages m316.term m313.term (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_TypesDistinct : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.TypesDistinct.deep := by
  intro θ _
  change (∀ (msg_type1 : Message), InDomain sourceTheory.sig .msg msg_type1 → (∀ (msg_type2 : Message), InDomain sourceTheory.sig .msg msg_type2 → (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "IsType" [cls msg_type1, cls msg_A] time_i) ∧ (observed "IsType" [cls msg_type2, cls msg_A] time_j)) → (EqE sourceTheory.sig.equations msg_type1 msg_type2)))))))
  intro msg_type1 _ msg_type2 _ msg_A _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_IsType h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_IsType h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m308.term ≠ cls m309.term :=
    distinctMessages m308.term m309.term (by decide +kernel)
  have apart1 : cls m308.term ≠ cls m307.term :=
    distinctMessages m308.term m307.term (by decide +kernel)
  have apart2 : cls m309.term ≠ cls m307.term :=
    distinctMessages m309.term m307.term (by decide +kernel)
  have apart3 : cls m2.term ≠ cls m9.term :=
    distinctMessages m2.term m9.term (by decide +kernel)
  have apart4 : cls m2.term ≠ cls m25.term :=
    distinctMessages m2.term m25.term (by decide +kernel)
  have apart5 : cls m2.term ≠ cls m86.term :=
    distinctMessages m2.term m86.term (by decide +kernel)
  have apart6 : cls m2.term ≠ cls m59.term :=
    distinctMessages m2.term m59.term (by decide +kernel)
  have apart7 : cls m2.term ≠ cls m30.term :=
    distinctMessages m2.term m30.term (by decide +kernel)
  have apart8 : cls m2.term ≠ cls m87.term :=
    distinctMessages m2.term m87.term (by decide +kernel)
  have apart9 : cls m2.term ≠ cls m60.term :=
    distinctMessages m2.term m60.term (by decide +kernel)
  have apart10 : cls m2.term ≠ cls m31.term :=
    distinctMessages m2.term m31.term (by decide +kernel)
  have apart11 : cls m2.term ≠ cls m88.term :=
    distinctMessages m2.term m88.term (by decide +kernel)
  have apart12 : cls m2.term ≠ cls m61.term :=
    distinctMessages m2.term m61.term (by decide +kernel)
  have apart13 : cls m2.term ≠ cls m4.term :=
    distinctMessages m2.term m4.term (by decide +kernel)
  have apart14 : cls m9.term ≠ cls m25.term :=
    distinctMessages m9.term m25.term (by decide +kernel)
  have apart15 : cls m9.term ≠ cls m86.term :=
    distinctMessages m9.term m86.term (by decide +kernel)
  have apart16 : cls m9.term ≠ cls m59.term :=
    distinctMessages m9.term m59.term (by decide +kernel)
  have apart17 : cls m9.term ≠ cls m30.term :=
    distinctMessages m9.term m30.term (by decide +kernel)
  have apart18 : cls m9.term ≠ cls m87.term :=
    distinctMessages m9.term m87.term (by decide +kernel)
  have apart19 : cls m9.term ≠ cls m60.term :=
    distinctMessages m9.term m60.term (by decide +kernel)
  have apart20 : cls m9.term ≠ cls m31.term :=
    distinctMessages m9.term m31.term (by decide +kernel)
  have apart21 : cls m9.term ≠ cls m88.term :=
    distinctMessages m9.term m88.term (by decide +kernel)
  have apart22 : cls m9.term ≠ cls m61.term :=
    distinctMessages m9.term m61.term (by decide +kernel)
  have apart23 : cls m9.term ≠ cls m4.term :=
    distinctMessages m9.term m4.term (by decide +kernel)
  have apart24 : cls m25.term ≠ cls m86.term :=
    distinctMessages m25.term m86.term (by decide +kernel)
  have apart25 : cls m25.term ≠ cls m59.term :=
    distinctMessages m25.term m59.term (by decide +kernel)
  have apart26 : cls m25.term ≠ cls m30.term :=
    distinctMessages m25.term m30.term (by decide +kernel)
  have apart27 : cls m25.term ≠ cls m87.term :=
    distinctMessages m25.term m87.term (by decide +kernel)
  have apart28 : cls m25.term ≠ cls m60.term :=
    distinctMessages m25.term m60.term (by decide +kernel)
  have apart29 : cls m25.term ≠ cls m31.term :=
    distinctMessages m25.term m31.term (by decide +kernel)
  have apart30 : cls m25.term ≠ cls m88.term :=
    distinctMessages m25.term m88.term (by decide +kernel)
  have apart31 : cls m25.term ≠ cls m61.term :=
    distinctMessages m25.term m61.term (by decide +kernel)
  have apart32 : cls m25.term ≠ cls m4.term :=
    distinctMessages m25.term m4.term (by decide +kernel)
  have apart33 : cls m86.term ≠ cls m59.term :=
    distinctMessages m86.term m59.term (by decide +kernel)
  have apart34 : cls m86.term ≠ cls m30.term :=
    distinctMessages m86.term m30.term (by decide +kernel)
  have apart35 : cls m86.term ≠ cls m87.term :=
    distinctMessages m86.term m87.term (by decide +kernel)
  have apart36 : cls m86.term ≠ cls m60.term :=
    distinctMessages m86.term m60.term (by decide +kernel)
  have apart37 : cls m86.term ≠ cls m31.term :=
    distinctMessages m86.term m31.term (by decide +kernel)
  have apart38 : cls m86.term ≠ cls m88.term :=
    distinctMessages m86.term m88.term (by decide +kernel)
  have apart39 : cls m86.term ≠ cls m61.term :=
    distinctMessages m86.term m61.term (by decide +kernel)
  have apart40 : cls m86.term ≠ cls m4.term :=
    distinctMessages m86.term m4.term (by decide +kernel)
  have apart41 : cls m59.term ≠ cls m30.term :=
    distinctMessages m59.term m30.term (by decide +kernel)
  have apart42 : cls m59.term ≠ cls m87.term :=
    distinctMessages m59.term m87.term (by decide +kernel)
  have apart43 : cls m59.term ≠ cls m60.term :=
    distinctMessages m59.term m60.term (by decide +kernel)
  have apart44 : cls m59.term ≠ cls m31.term :=
    distinctMessages m59.term m31.term (by decide +kernel)
  have apart45 : cls m59.term ≠ cls m88.term :=
    distinctMessages m59.term m88.term (by decide +kernel)
  have apart46 : cls m59.term ≠ cls m61.term :=
    distinctMessages m59.term m61.term (by decide +kernel)
  have apart47 : cls m59.term ≠ cls m4.term :=
    distinctMessages m59.term m4.term (by decide +kernel)
  have apart48 : cls m30.term ≠ cls m87.term :=
    distinctMessages m30.term m87.term (by decide +kernel)
  have apart49 : cls m30.term ≠ cls m60.term :=
    distinctMessages m30.term m60.term (by decide +kernel)
  have apart50 : cls m30.term ≠ cls m31.term :=
    distinctMessages m30.term m31.term (by decide +kernel)
  have apart51 : cls m30.term ≠ cls m88.term :=
    distinctMessages m30.term m88.term (by decide +kernel)
  have apart52 : cls m30.term ≠ cls m61.term :=
    distinctMessages m30.term m61.term (by decide +kernel)
  have apart53 : cls m30.term ≠ cls m4.term :=
    distinctMessages m30.term m4.term (by decide +kernel)
  have apart54 : cls m87.term ≠ cls m60.term :=
    distinctMessages m87.term m60.term (by decide +kernel)
  have apart55 : cls m87.term ≠ cls m31.term :=
    distinctMessages m87.term m31.term (by decide +kernel)
  have apart56 : cls m87.term ≠ cls m88.term :=
    distinctMessages m87.term m88.term (by decide +kernel)
  have apart57 : cls m87.term ≠ cls m61.term :=
    distinctMessages m87.term m61.term (by decide +kernel)
  have apart58 : cls m87.term ≠ cls m4.term :=
    distinctMessages m87.term m4.term (by decide +kernel)
  have apart59 : cls m60.term ≠ cls m31.term :=
    distinctMessages m60.term m31.term (by decide +kernel)
  have apart60 : cls m60.term ≠ cls m88.term :=
    distinctMessages m60.term m88.term (by decide +kernel)
  have apart61 : cls m60.term ≠ cls m61.term :=
    distinctMessages m60.term m61.term (by decide +kernel)
  have apart62 : cls m60.term ≠ cls m4.term :=
    distinctMessages m60.term m4.term (by decide +kernel)
  have apart63 : cls m31.term ≠ cls m88.term :=
    distinctMessages m31.term m88.term (by decide +kernel)
  have apart64 : cls m31.term ≠ cls m61.term :=
    distinctMessages m31.term m61.term (by decide +kernel)
  have apart65 : cls m31.term ≠ cls m4.term :=
    distinctMessages m31.term m4.term (by decide +kernel)
  have apart66 : cls m88.term ≠ cls m61.term :=
    distinctMessages m88.term m61.term (by decide +kernel)
  have apart67 : cls m88.term ≠ cls m4.term :=
    distinctMessages m88.term m4.term (by decide +kernel)
  have apart68 : cls m61.term ≠ cls m4.term :=
    distinctMessages m61.term m4.term (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_SingleKeyPerName : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.SingleKeyPerName.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (msg_ltk1 : Message), InDomain sourceTheory.sig .msg msg_ltk1 → (∀ (msg_ltk2 : Message), InDomain sourceTheory.sig .msg msg_ltk2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "KeyGen" [cls msg_A, cls msg_ltk1] time_i) ∧ (observed "KeyGen" [cls msg_A, cls msg_ltk2] time_j)) → (time_i = time_j)))))))
  intro msg_A _ msg_ltk1 _ msg_ltk2 _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_KeyGen h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_KeyGen h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m80.term ≠ cls m82.term :=
    distinctMessages m80.term m82.term (by decide +kernel)
  have apart1 : cls m80.term ≠ cls m84.term :=
    distinctMessages m80.term m84.term (by decide +kernel)
  have apart2 : cls m80.term ≠ cls m52.term :=
    distinctMessages m80.term m52.term (by decide +kernel)
  have apart3 : cls m80.term ≠ cls m54.term :=
    distinctMessages m80.term m54.term (by decide +kernel)
  have apart4 : cls m80.term ≠ cls m56.term :=
    distinctMessages m80.term m56.term (by decide +kernel)
  have apart5 : cls m80.term ≠ cls m13.term :=
    distinctMessages m80.term m13.term (by decide +kernel)
  have apart6 : cls m80.term ≠ cls m15.term :=
    distinctMessages m80.term m15.term (by decide +kernel)
  have apart7 : cls m80.term ≠ cls m34.term :=
    distinctMessages m80.term m34.term (by decide +kernel)
  have apart8 : cls m80.term ≠ cls m75.term :=
    distinctMessages m80.term m75.term (by decide +kernel)
  have apart9 : cls m80.term ≠ cls m40.term :=
    distinctMessages m80.term m40.term (by decide +kernel)
  have apart10 : cls m82.term ≠ cls m84.term :=
    distinctMessages m82.term m84.term (by decide +kernel)
  have apart11 : cls m82.term ≠ cls m52.term :=
    distinctMessages m82.term m52.term (by decide +kernel)
  have apart12 : cls m82.term ≠ cls m54.term :=
    distinctMessages m82.term m54.term (by decide +kernel)
  have apart13 : cls m82.term ≠ cls m56.term :=
    distinctMessages m82.term m56.term (by decide +kernel)
  have apart14 : cls m82.term ≠ cls m13.term :=
    distinctMessages m82.term m13.term (by decide +kernel)
  have apart15 : cls m82.term ≠ cls m15.term :=
    distinctMessages m82.term m15.term (by decide +kernel)
  have apart16 : cls m82.term ≠ cls m34.term :=
    distinctMessages m82.term m34.term (by decide +kernel)
  have apart17 : cls m82.term ≠ cls m75.term :=
    distinctMessages m82.term m75.term (by decide +kernel)
  have apart18 : cls m82.term ≠ cls m40.term :=
    distinctMessages m82.term m40.term (by decide +kernel)
  have apart19 : cls m84.term ≠ cls m52.term :=
    distinctMessages m84.term m52.term (by decide +kernel)
  have apart20 : cls m84.term ≠ cls m54.term :=
    distinctMessages m84.term m54.term (by decide +kernel)
  have apart21 : cls m84.term ≠ cls m56.term :=
    distinctMessages m84.term m56.term (by decide +kernel)
  have apart22 : cls m84.term ≠ cls m13.term :=
    distinctMessages m84.term m13.term (by decide +kernel)
  have apart23 : cls m84.term ≠ cls m15.term :=
    distinctMessages m84.term m15.term (by decide +kernel)
  have apart24 : cls m84.term ≠ cls m34.term :=
    distinctMessages m84.term m34.term (by decide +kernel)
  have apart25 : cls m84.term ≠ cls m75.term :=
    distinctMessages m84.term m75.term (by decide +kernel)
  have apart26 : cls m84.term ≠ cls m40.term :=
    distinctMessages m84.term m40.term (by decide +kernel)
  have apart27 : cls m52.term ≠ cls m54.term :=
    distinctMessages m52.term m54.term (by decide +kernel)
  have apart28 : cls m52.term ≠ cls m56.term :=
    distinctMessages m52.term m56.term (by decide +kernel)
  have apart29 : cls m52.term ≠ cls m13.term :=
    distinctMessages m52.term m13.term (by decide +kernel)
  have apart30 : cls m52.term ≠ cls m15.term :=
    distinctMessages m52.term m15.term (by decide +kernel)
  have apart31 : cls m52.term ≠ cls m34.term :=
    distinctMessages m52.term m34.term (by decide +kernel)
  have apart32 : cls m52.term ≠ cls m75.term :=
    distinctMessages m52.term m75.term (by decide +kernel)
  have apart33 : cls m52.term ≠ cls m40.term :=
    distinctMessages m52.term m40.term (by decide +kernel)
  have apart34 : cls m54.term ≠ cls m56.term :=
    distinctMessages m54.term m56.term (by decide +kernel)
  have apart35 : cls m54.term ≠ cls m13.term :=
    distinctMessages m54.term m13.term (by decide +kernel)
  have apart36 : cls m54.term ≠ cls m15.term :=
    distinctMessages m54.term m15.term (by decide +kernel)
  have apart37 : cls m54.term ≠ cls m34.term :=
    distinctMessages m54.term m34.term (by decide +kernel)
  have apart38 : cls m54.term ≠ cls m75.term :=
    distinctMessages m54.term m75.term (by decide +kernel)
  have apart39 : cls m54.term ≠ cls m40.term :=
    distinctMessages m54.term m40.term (by decide +kernel)
  have apart40 : cls m56.term ≠ cls m13.term :=
    distinctMessages m56.term m13.term (by decide +kernel)
  have apart41 : cls m56.term ≠ cls m15.term :=
    distinctMessages m56.term m15.term (by decide +kernel)
  have apart42 : cls m56.term ≠ cls m34.term :=
    distinctMessages m56.term m34.term (by decide +kernel)
  have apart43 : cls m56.term ≠ cls m75.term :=
    distinctMessages m56.term m75.term (by decide +kernel)
  have apart44 : cls m56.term ≠ cls m40.term :=
    distinctMessages m56.term m40.term (by decide +kernel)
  have apart45 : cls m13.term ≠ cls m15.term :=
    distinctMessages m13.term m15.term (by decide +kernel)
  have apart46 : cls m13.term ≠ cls m34.term :=
    distinctMessages m13.term m34.term (by decide +kernel)
  have apart47 : cls m13.term ≠ cls m75.term :=
    distinctMessages m13.term m75.term (by decide +kernel)
  have apart48 : cls m13.term ≠ cls m40.term :=
    distinctMessages m13.term m40.term (by decide +kernel)
  have apart49 : cls m15.term ≠ cls m34.term :=
    distinctMessages m15.term m34.term (by decide +kernel)
  have apart50 : cls m15.term ≠ cls m75.term :=
    distinctMessages m15.term m75.term (by decide +kernel)
  have apart51 : cls m15.term ≠ cls m40.term :=
    distinctMessages m15.term m40.term (by decide +kernel)
  have apart52 : cls m34.term ≠ cls m75.term :=
    distinctMessages m34.term m75.term (by decide +kernel)
  have apart53 : cls m34.term ≠ cls m40.term :=
    distinctMessages m34.term m40.term (by decide +kernel)
  have apart54 : cls m75.term ≠ cls m40.term :=
    distinctMessages m75.term m40.term (by decide +kernel)
  have apart55 : cls m2.term ≠ cls m9.term :=
    distinctMessages m2.term m9.term (by decide +kernel)
  have apart56 : cls m2.term ≠ cls m25.term :=
    distinctMessages m2.term m25.term (by decide +kernel)
  have apart57 : cls m2.term ≠ cls m86.term :=
    distinctMessages m2.term m86.term (by decide +kernel)
  have apart58 : cls m2.term ≠ cls m59.term :=
    distinctMessages m2.term m59.term (by decide +kernel)
  have apart59 : cls m2.term ≠ cls m30.term :=
    distinctMessages m2.term m30.term (by decide +kernel)
  have apart60 : cls m2.term ≠ cls m87.term :=
    distinctMessages m2.term m87.term (by decide +kernel)
  have apart61 : cls m2.term ≠ cls m60.term :=
    distinctMessages m2.term m60.term (by decide +kernel)
  have apart62 : cls m2.term ≠ cls m31.term :=
    distinctMessages m2.term m31.term (by decide +kernel)
  have apart63 : cls m2.term ≠ cls m88.term :=
    distinctMessages m2.term m88.term (by decide +kernel)
  have apart64 : cls m2.term ≠ cls m61.term :=
    distinctMessages m2.term m61.term (by decide +kernel)
  have apart65 : cls m9.term ≠ cls m25.term :=
    distinctMessages m9.term m25.term (by decide +kernel)
  have apart66 : cls m9.term ≠ cls m86.term :=
    distinctMessages m9.term m86.term (by decide +kernel)
  have apart67 : cls m9.term ≠ cls m59.term :=
    distinctMessages m9.term m59.term (by decide +kernel)
  have apart68 : cls m9.term ≠ cls m30.term :=
    distinctMessages m9.term m30.term (by decide +kernel)
  have apart69 : cls m9.term ≠ cls m87.term :=
    distinctMessages m9.term m87.term (by decide +kernel)
  have apart70 : cls m9.term ≠ cls m60.term :=
    distinctMessages m9.term m60.term (by decide +kernel)
  have apart71 : cls m9.term ≠ cls m31.term :=
    distinctMessages m9.term m31.term (by decide +kernel)
  have apart72 : cls m9.term ≠ cls m88.term :=
    distinctMessages m9.term m88.term (by decide +kernel)
  have apart73 : cls m9.term ≠ cls m61.term :=
    distinctMessages m9.term m61.term (by decide +kernel)
  have apart74 : cls m25.term ≠ cls m86.term :=
    distinctMessages m25.term m86.term (by decide +kernel)
  have apart75 : cls m25.term ≠ cls m59.term :=
    distinctMessages m25.term m59.term (by decide +kernel)
  have apart76 : cls m25.term ≠ cls m30.term :=
    distinctMessages m25.term m30.term (by decide +kernel)
  have apart77 : cls m25.term ≠ cls m87.term :=
    distinctMessages m25.term m87.term (by decide +kernel)
  have apart78 : cls m25.term ≠ cls m60.term :=
    distinctMessages m25.term m60.term (by decide +kernel)
  have apart79 : cls m25.term ≠ cls m31.term :=
    distinctMessages m25.term m31.term (by decide +kernel)
  have apart80 : cls m25.term ≠ cls m88.term :=
    distinctMessages m25.term m88.term (by decide +kernel)
  have apart81 : cls m25.term ≠ cls m61.term :=
    distinctMessages m25.term m61.term (by decide +kernel)
  have apart82 : cls m86.term ≠ cls m59.term :=
    distinctMessages m86.term m59.term (by decide +kernel)
  have apart83 : cls m86.term ≠ cls m30.term :=
    distinctMessages m86.term m30.term (by decide +kernel)
  have apart84 : cls m86.term ≠ cls m87.term :=
    distinctMessages m86.term m87.term (by decide +kernel)
  have apart85 : cls m86.term ≠ cls m60.term :=
    distinctMessages m86.term m60.term (by decide +kernel)
  have apart86 : cls m86.term ≠ cls m31.term :=
    distinctMessages m86.term m31.term (by decide +kernel)
  have apart87 : cls m86.term ≠ cls m88.term :=
    distinctMessages m86.term m88.term (by decide +kernel)
  have apart88 : cls m86.term ≠ cls m61.term :=
    distinctMessages m86.term m61.term (by decide +kernel)
  have apart89 : cls m59.term ≠ cls m30.term :=
    distinctMessages m59.term m30.term (by decide +kernel)
  have apart90 : cls m59.term ≠ cls m87.term :=
    distinctMessages m59.term m87.term (by decide +kernel)
  have apart91 : cls m59.term ≠ cls m60.term :=
    distinctMessages m59.term m60.term (by decide +kernel)
  have apart92 : cls m59.term ≠ cls m31.term :=
    distinctMessages m59.term m31.term (by decide +kernel)
  have apart93 : cls m59.term ≠ cls m88.term :=
    distinctMessages m59.term m88.term (by decide +kernel)
  have apart94 : cls m59.term ≠ cls m61.term :=
    distinctMessages m59.term m61.term (by decide +kernel)
  have apart95 : cls m30.term ≠ cls m87.term :=
    distinctMessages m30.term m87.term (by decide +kernel)
  have apart96 : cls m30.term ≠ cls m60.term :=
    distinctMessages m30.term m60.term (by decide +kernel)
  have apart97 : cls m30.term ≠ cls m31.term :=
    distinctMessages m30.term m31.term (by decide +kernel)
  have apart98 : cls m30.term ≠ cls m88.term :=
    distinctMessages m30.term m88.term (by decide +kernel)
  have apart99 : cls m30.term ≠ cls m61.term :=
    distinctMessages m30.term m61.term (by decide +kernel)
  have apart100 : cls m87.term ≠ cls m60.term :=
    distinctMessages m87.term m60.term (by decide +kernel)
  have apart101 : cls m87.term ≠ cls m31.term :=
    distinctMessages m87.term m31.term (by decide +kernel)
  have apart102 : cls m87.term ≠ cls m88.term :=
    distinctMessages m87.term m88.term (by decide +kernel)
  have apart103 : cls m87.term ≠ cls m61.term :=
    distinctMessages m87.term m61.term (by decide +kernel)
  have apart104 : cls m60.term ≠ cls m31.term :=
    distinctMessages m60.term m31.term (by decide +kernel)
  have apart105 : cls m60.term ≠ cls m88.term :=
    distinctMessages m60.term m88.term (by decide +kernel)
  have apart106 : cls m60.term ≠ cls m61.term :=
    distinctMessages m60.term m61.term (by decide +kernel)
  have apart107 : cls m31.term ≠ cls m88.term :=
    distinctMessages m31.term m88.term (by decide +kernel)
  have apart108 : cls m31.term ≠ cls m61.term :=
    distinctMessages m31.term m61.term (by decide +kernel)
  have apart109 : cls m88.term ≠ cls m61.term :=
    distinctMessages m88.term m61.term (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_Naming_Structure : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.Naming_Structure.deep := by
  intro θ _
  change (∀ (msg_zone : Message), InDomain sourceTheory.sig .msg msg_zone → (∀ (msg_name : Message), InDomain sourceTheory.sig .msg msg_name → (∀ (time_i : Rat), ((observed "NameInZone" [cls msg_zone, cls msg_name] time_i) → (((EqE sourceTheory.sig.equations msg_zone (.app "zone" [(.pub "Parent".toUTF8)])) ∧ (EqE sourceTheory.sig.equations msg_name (.app "name" [(.pub "NameX".toUTF8)]))) ∨ ((EqE sourceTheory.sig.equations msg_zone (.app "zone" [(.pub "ChildX".toUTF8)])) ∧ (EqE sourceTheory.sig.equations msg_name (.app "name" [(.pub "NameX".toUTF8)]))))))))
  intro msg_zone _ msg_name _ time_i
  rintro h0
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [RHINE_Protocol_NSDI23_Revision.Equality.deep, RHINE_Protocol_NSDI23_Revision.Inequality.deep, RHINE_Protocol_NSDI23_Revision.OnlyOnce.deep, RHINE_Protocol_NSDI23_Revision.TypesDistinct.deep, RHINE_Protocol_NSDI23_Revision.SingleKeyPerName.deep, RHINE_Protocol_NSDI23_Revision.Naming_Structure.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact law_Equality
  · exact law_Inequality
  · exact law_OnlyOnce
  · exact law_TypesDistinct
  · exact law_SingleKeyPerName
  · exact law_Naming_Structure

theorem proof : RHINE_Protocol_NSDI23_Revision.Delegation_Setup_Both := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m4.term, m4.built, m2.term, m2.built, m75.term, m75.built, m86.term, m86.built, m87.term, m87.built, m88.term, m88.built, m9.term, m9.built, m40.term, m40.built, m59.term, m59.built, m60.term, m60.built, m61.term, m61.built, 41, 57, 187, 33, 36, 207,
    ⟨⟨41, rfl, ⟨by decide, by decide⟩, (.tail _ (.head _))⟩, ⟨⟨57, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨187, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))⟩, ⟨⟨33, rfl, ⟨by decide, by decide⟩, (.tail _ (.head _))⟩, ⟨⟨36, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨207, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))⟩, (by rintro ⟨_, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred)⟩⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end RHINE_Protocol_NSDI23_Revision.Delegation_Setup_Both
