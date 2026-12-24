import External.rhine.rhine_model.Trace
import TamarinDyLean.ProtocolProofs.GroundAC

namespace RHINE_Protocol_NSDI23_Revision.Delegation_Setup_T1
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
private def m7 : Value sourceTheory.sig := .fresh 22
private def m8 : Value sourceTheory.sig := .app "pk" [m7] (by decide)
private def m9 : Value sourceTheory.sig := .fresh 27
private def m10 : Value sourceTheory.sig := .app "pk" [m9] (by decide)
private def m11 : Value sourceTheory.sig := .pub "DSum"
private def m12 : Value sourceTheory.sig := .pub "Parent"
private def m13 : Value sourceTheory.sig := .app "zone" [m12] (by decide)
private def m14 : Value sourceTheory.sig := .pub "TBSCert"
private def m15 : Value sourceTheory.sig := .fresh 32
private def m16 : Value sourceTheory.sig := .app "pk" [m15] (by decide)
private def m17 : Value sourceTheory.sig := .pub "$CA"
private def m18 : Value sourceTheory.sig := .app "pair" [m16, m17] (by decide)
private def m19 : Value sourceTheory.sig := .app "pair" [m4, m18] (by decide)
private def m20 : Value sourceTheory.sig := .app "pair" [m13, m19] (by decide)
private def m21 : Value sourceTheory.sig := .app "pair" [m14, m20] (by decide)
private def m22 : Value sourceTheory.sig := .app "h" [m21] (by decide)
private def m23 : Value sourceTheory.sig := .pub "Delegations"
private def m24 : Value sourceTheory.sig := .pub "nil"
private def m25 : Value sourceTheory.sig := .app "zone" [m24] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m25, m25] (by decide)
private def m27 : Value sourceTheory.sig := .app "pair" [m23, m26] (by decide)
private def m28 : Value sourceTheory.sig := .app "pair" [m22, m27] (by decide)
private def m29 : Value sourceTheory.sig := .app "pair" [m13, m28] (by decide)
private def m30 : Value sourceTheory.sig := .app "pair" [m11, m29] (by decide)
private def m31 : Value sourceTheory.sig := .pub "T1"
private def m32 : Value sourceTheory.sig := .app "epoch" [m31] (by decide)
private def m33 : Value sourceTheory.sig := .pub "RCert"
private def m34 : Value sourceTheory.sig := .pub "$L1"
private def m35 : Value sourceTheory.sig := .pub "$L2"
private def m36 : Value sourceTheory.sig := .app "pair" [m34, m35] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m21, m36] (by decide)
private def m38 : Value sourceTheory.sig := .fresh 2
private def m39 : Value sourceTheory.sig := .app "sign" [m37, m38] (by decide)
private def m40 : Value sourceTheory.sig := .app "pair" [m37, m39] (by decide)
private def m41 : Value sourceTheory.sig := .app "pair" [m33, m40] (by decide)
private def m42 : Value sourceTheory.sig := .pub "ChildY"
private def m43 : Value sourceTheory.sig := .app "zone" [m42] (by decide)
private def m44 : Value sourceTheory.sig := .fresh 48
private def m45 : Value sourceTheory.sig := .app "pk" [m44] (by decide)
private def m46 : Value sourceTheory.sig := .pub "T0"
private def m47 : Value sourceTheory.sig := .app "epoch" [m46] (by decide)
private def m48 : Value sourceTheory.sig := .pub "ChildX"
private def m49 : Value sourceTheory.sig := .app "zone" [m48] (by decide)
private def m50 : Value sourceTheory.sig := .fresh 59
private def m51 : Value sourceTheory.sig := .app "pk" [m50] (by decide)
private def m52 : Value sourceTheory.sig := .fresh 7
private def m53 : Value sourceTheory.sig := .app "pk" [m52] (by decide)
private def m54 : Value sourceTheory.sig := .fresh 12
private def m55 : Value sourceTheory.sig := .app "pk" [m54] (by decide)
private def m56 : Value sourceTheory.sig := .fresh 17
private def m57 : Value sourceTheory.sig := .app "pk" [m56] (by decide)
private def m58 : Value sourceTheory.sig := .pub "$C.1"
private def m59 : Value sourceTheory.sig := .pub "SDReq"
private def m60 : Value sourceTheory.sig := .pub "$CA.2"
private def m61 : Value sourceTheory.sig := .pub "$L1.2"
private def m62 : Value sourceTheory.sig := .pub "$L2.2"
private def m63 : Value sourceTheory.sig := .app "pair" [m61, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "pair" [m60, m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "pair" [m4, m64] (by decide)
private def m66 : Value sourceTheory.sig := .app "pair" [m51, m65] (by decide)
private def m67 : Value sourceTheory.sig := .app "pair" [m58, m66] (by decide)
private def m68 : Value sourceTheory.sig := .app "pair" [m49, m67] (by decide)
private def m69 : Value sourceTheory.sig := .app "pair" [m47, m68] (by decide)
private def m70 : Value sourceTheory.sig := .app "pair" [m59, m69] (by decide)
private def m71 : Value sourceTheory.sig := .app "sign" [m70, m50] (by decide)
private def m72 : Value sourceTheory.sig := .app "pair" [m70, m71] (by decide)
private def m73 : Value sourceTheory.sig := .app "pair" [m4, m72] (by decide)
private def m74 : Value sourceTheory.sig := .app "pair" [m58, m73] (by decide)
private def m75 : Value sourceTheory.sig := .pub "SDApproval"
private def m76 : Value sourceTheory.sig := .app "h" [m72] (by decide)
private def m77 : Value sourceTheory.sig := .app "pair" [m75, m76] (by decide)
private def m78 : Value sourceTheory.sig := .app "sign" [m77, m15] (by decide)
private def m79 : Value sourceTheory.sig := .app "pair" [m78, m41] (by decide)
private def m80 : Value sourceTheory.sig := .app "pair" [m58, m79] (by decide)
private def m81 : Value sourceTheory.sig := .app "pair" [m4, m80] (by decide)
private def m82 : Value sourceTheory.sig := .pub "$L1_P.3"
private def m83 : Value sourceTheory.sig := .pub "$L2_P.3"
private def m84 : Value sourceTheory.sig := .app "pair" [m82, m83] (by decide)
private def m85 : Value sourceTheory.sig := .app "pair" [m21, m84] (by decide)
private def m86 : Value sourceTheory.sig := .pub "?rcP_sig.3"
private def m87 : Value sourceTheory.sig := .app "pair" [m85, m86] (by decide)
private def m88 : Value sourceTheory.sig := .app "pair" [m33, m87] (by decide)
private def m89 : Value sourceTheory.sig := .app "pair" [m78, m88] (by decide)
private def m90 : Value sourceTheory.sig := .app "pair" [m72, m89] (by decide)
private def m91 : Value sourceTheory.sig := .app "pair" [m60, m90] (by decide)
private def m92 : Value sourceTheory.sig := .app "pair" [m58, m91] (by decide)
private def m93 : Value sourceTheory.sig := .app "pair" [m30, m47] (by decide)
private def m94 : Value sourceTheory.sig := .app "sign" [m93, m54] (by decide)
private def m95 : Value sourceTheory.sig := .app "sign" [m93, m56] (by decide)
private def m96 : Value sourceTheory.sig := .pub "PreLog"
private def m97 : Value sourceTheory.sig := .app "pair" [m51, m60] (by decide)
private def m98 : Value sourceTheory.sig := .app "pair" [m58, m97] (by decide)
private def m99 : Value sourceTheory.sig := .app "pair" [m49, m98] (by decide)
private def m100 : Value sourceTheory.sig := .app "pair" [m14, m99] (by decide)
private def m101 : Value sourceTheory.sig := .app "pair" [m78, m100] (by decide)
private def m102 : Value sourceTheory.sig := .app "pair" [m72, m101] (by decide)
private def m103 : Value sourceTheory.sig := .app "pair" [m96, m102] (by decide)
private def m104 : Value sourceTheory.sig := .app "sign" [m103, m52] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m103, m104] (by decide)
private def m106 : Value sourceTheory.sig := .app "pair" [m62, m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "pair" [m61, m106] (by decide)
private def m108 : Value sourceTheory.sig := .app "pair" [m60, m107] (by decide)
private def m109 : Value sourceTheory.sig := .pub "$L1_P.2"
private def m110 : Value sourceTheory.sig := .pub "$L2_P.2"
private def m111 : Value sourceTheory.sig := .app "pair" [m109, m110] (by decide)
private def m112 : Value sourceTheory.sig := .app "pair" [m21, m111] (by decide)
private def m113 : Value sourceTheory.sig := .pub "?rcP_sig.2"
private def m114 : Value sourceTheory.sig := .app "pair" [m112, m113] (by decide)
private def m115 : Value sourceTheory.sig := .app "pair" [m33, m114] (by decide)
private def m116 : Value sourceTheory.sig := .app "pair" [m105, m115] (by decide)
private def m117 : Value sourceTheory.sig := .app "pair" [m62, m116] (by decide)
private def m118 : Value sourceTheory.sig := .app "pair" [m61, m117] (by decide)
private def m119 : Value sourceTheory.sig := .app "pair" [m60, m118] (by decide)
private def m120 : Value sourceTheory.sig := .pub "LogAttest"
private def m121 : Value sourceTheory.sig := .app "h" [m100] (by decide)
private def m122 : Value sourceTheory.sig := .app "pair" [m49, m121] (by decide)
private def m123 : Value sourceTheory.sig := .app "pair" [m62, m122] (by decide)
private def m124 : Value sourceTheory.sig := .app "pair" [m61, m123] (by decide)
private def m125 : Value sourceTheory.sig := .app "pair" [m60, m124] (by decide)
private def m126 : Value sourceTheory.sig := .app "pair" [m47, m125] (by decide)
private def m127 : Value sourceTheory.sig := .app "pair" [m61, m126] (by decide)
private def m128 : Value sourceTheory.sig := .app "h" [m127] (by decide)
private def m129 : Value sourceTheory.sig := .app "pair" [m120, m128] (by decide)
private def m130 : Value sourceTheory.sig := .app "sign" [m129, m54] (by decide)
private def m131 : Value sourceTheory.sig := .app "pair" [m62, m126] (by decide)
private def m132 : Value sourceTheory.sig := .app "h" [m131] (by decide)
private def m133 : Value sourceTheory.sig := .app "pair" [m120, m132] (by decide)
private def m134 : Value sourceTheory.sig := .app "sign" [m133, m56] (by decide)
private def m135 : Value sourceTheory.sig := .app "pair" [m130, m134] (by decide)
private def m136 : Value sourceTheory.sig := .app "pair" [m60, m135] (by decide)
private def m137 : Value sourceTheory.sig := .app "pair" [m62, m136] (by decide)
private def m138 : Value sourceTheory.sig := .app "pair" [m61, m137] (by decide)
private def m139 : Value sourceTheory.sig := .pub "DTAdd"
private def m140 : Value sourceTheory.sig := .app "pair" [m126, m135] (by decide)
private def m141 : Value sourceTheory.sig := .app "pair" [m61, m140] (by decide)
private def m142 : Value sourceTheory.sig := .app "pair" [m139, m141] (by decide)
private def m143 : Value sourceTheory.sig := .app "sign" [m142, m52] (by decide)
private def m144 : Value sourceTheory.sig := .app "pair" [m142, m143] (by decide)
private def m145 : Value sourceTheory.sig := .app "pair" [m61, m144] (by decide)
private def m146 : Value sourceTheory.sig := .app "pair" [m60, m145] (by decide)
private def m147 : Value sourceTheory.sig := .fresh 87
private def m148 : Value sourceTheory.sig := .app "pk" [m147] (by decide)
private def m149 : Value sourceTheory.sig := .fresh 94
private def m150 : Value sourceTheory.sig := .app "pk" [m149] (by decide)
private def m151 : Value sourceTheory.sig := .fresh 118
private def m152 : Value sourceTheory.sig := .app "pk" [m151] (by decide)
private def m153 : Value sourceTheory.sig := .pub "$CA.1"
private def m154 : Value sourceTheory.sig := .pub "$L1.1"
private def m155 : Value sourceTheory.sig := .pub "$L2.1"
private def m156 : Value sourceTheory.sig := .app "pair" [m154, m155] (by decide)
private def m157 : Value sourceTheory.sig := .app "pair" [m153, m156] (by decide)
private def m158 : Value sourceTheory.sig := .app "pair" [m4, m157] (by decide)
private def m159 : Value sourceTheory.sig := .app "pair" [m45, m158] (by decide)
private def m160 : Value sourceTheory.sig := .app "pair" [m2, m159] (by decide)
private def m161 : Value sourceTheory.sig := .app "pair" [m43, m160] (by decide)
private def m162 : Value sourceTheory.sig := .app "pair" [m32, m161] (by decide)
private def m163 : Value sourceTheory.sig := .app "pair" [m59, m162] (by decide)
private def m164 : Value sourceTheory.sig := .app "sign" [m163, m44] (by decide)
private def m165 : Value sourceTheory.sig := .app "pair" [m163, m164] (by decide)
private def m166 : Value sourceTheory.sig := .app "pair" [m4, m165] (by decide)
private def m167 : Value sourceTheory.sig := .app "pair" [m2, m166] (by decide)
private def m168 : Value sourceTheory.sig := .app "h" [m165] (by decide)
private def m169 : Value sourceTheory.sig := .app "pair" [m75, m168] (by decide)
private def m170 : Value sourceTheory.sig := .app "sign" [m169, m15] (by decide)
private def m171 : Value sourceTheory.sig := .app "pair" [m170, m41] (by decide)
private def m172 : Value sourceTheory.sig := .app "pair" [m2, m171] (by decide)
private def m173 : Value sourceTheory.sig := .app "pair" [m4, m172] (by decide)
private def m174 : Value sourceTheory.sig := .pub "$L1_P"
private def m175 : Value sourceTheory.sig := .pub "$L2_P"
private def m176 : Value sourceTheory.sig := .app "pair" [m174, m175] (by decide)
private def m177 : Value sourceTheory.sig := .app "pair" [m21, m176] (by decide)
private def m178 : Value sourceTheory.sig := .pub "?rcP_sig"
private def m179 : Value sourceTheory.sig := .app "pair" [m177, m178] (by decide)
private def m180 : Value sourceTheory.sig := .app "pair" [m33, m179] (by decide)
private def m181 : Value sourceTheory.sig := .app "pair" [m170, m180] (by decide)
private def m182 : Value sourceTheory.sig := .app "pair" [m165, m181] (by decide)
private def m183 : Value sourceTheory.sig := .app "pair" [m153, m182] (by decide)
private def m184 : Value sourceTheory.sig := .app "pair" [m2, m183] (by decide)
private def m185 : Value sourceTheory.sig := .app "pair" [m49, m25] (by decide)
private def m186 : Value sourceTheory.sig := .app "pair" [m23, m185] (by decide)
private def m187 : Value sourceTheory.sig := .app "pair" [m121, m27] (by decide)
private def m188 : Value sourceTheory.sig := .app "pair" [m49, m187] (by decide)
private def m189 : Value sourceTheory.sig := .app "pair" [m11, m188] (by decide)
private def m190 : Value sourceTheory.sig := .app "pair" [m22, m186] (by decide)
private def m191 : Value sourceTheory.sig := .app "pair" [m13, m190] (by decide)
private def m192 : Value sourceTheory.sig := .app "pair" [m11, m191] (by decide)
private def m193 : Value sourceTheory.sig := .app "pair" [m192, m32] (by decide)
private def m194 : Value sourceTheory.sig := .app "sign" [m193, m149] (by decide)
private def m195 : Value sourceTheory.sig := .app "sign" [m193, m151] (by decide)
private def m196 : Value sourceTheory.sig := .app "pair" [m45, m153] (by decide)
private def m197 : Value sourceTheory.sig := .app "pair" [m2, m196] (by decide)
private def m198 : Value sourceTheory.sig := .app "pair" [m43, m197] (by decide)
private def m199 : Value sourceTheory.sig := .app "pair" [m14, m198] (by decide)
private def m200 : Value sourceTheory.sig := .app "pair" [m170, m199] (by decide)
private def m201 : Value sourceTheory.sig := .app "pair" [m165, m200] (by decide)
private def m202 : Value sourceTheory.sig := .app "pair" [m96, m201] (by decide)
private def m203 : Value sourceTheory.sig := .app "sign" [m202, m147] (by decide)
private def m204 : Value sourceTheory.sig := .app "pair" [m202, m203] (by decide)
private def m205 : Value sourceTheory.sig := .app "pair" [m155, m204] (by decide)
private def m206 : Value sourceTheory.sig := .app "pair" [m154, m205] (by decide)
private def m207 : Value sourceTheory.sig := .app "pair" [m153, m206] (by decide)
private def m208 : Value sourceTheory.sig := .pub "$L1_P.1"
private def m209 : Value sourceTheory.sig := .pub "$L2_P.1"
private def m210 : Value sourceTheory.sig := .app "pair" [m208, m209] (by decide)
private def m211 : Value sourceTheory.sig := .app "pair" [m21, m210] (by decide)
private def m212 : Value sourceTheory.sig := .pub "?rcP_sig.1"
private def m213 : Value sourceTheory.sig := .app "pair" [m211, m212] (by decide)
private def m214 : Value sourceTheory.sig := .app "pair" [m33, m213] (by decide)
private def m215 : Value sourceTheory.sig := .app "pair" [m204, m214] (by decide)
private def m216 : Value sourceTheory.sig := .app "pair" [m155, m215] (by decide)
private def m217 : Value sourceTheory.sig := .app "pair" [m154, m216] (by decide)
private def m218 : Value sourceTheory.sig := .app "pair" [m153, m217] (by decide)
private def m219 : Value sourceTheory.sig := .app "h" [m199] (by decide)
private def m220 : Value sourceTheory.sig := .app "pair" [m43, m219] (by decide)
private def m221 : Value sourceTheory.sig := .app "pair" [m155, m220] (by decide)
private def m222 : Value sourceTheory.sig := .app "pair" [m154, m221] (by decide)
private def m223 : Value sourceTheory.sig := .app "pair" [m153, m222] (by decide)
private def m224 : Value sourceTheory.sig := .app "pair" [m32, m223] (by decide)
private def m225 : Value sourceTheory.sig := .app "pair" [m154, m224] (by decide)
private def m226 : Value sourceTheory.sig := .app "h" [m225] (by decide)
private def m227 : Value sourceTheory.sig := .app "pair" [m120, m226] (by decide)
private def m228 : Value sourceTheory.sig := .app "sign" [m227, m149] (by decide)
private def m229 : Value sourceTheory.sig := .app "pair" [m155, m224] (by decide)
private def m230 : Value sourceTheory.sig := .app "h" [m229] (by decide)
private def m231 : Value sourceTheory.sig := .app "pair" [m120, m230] (by decide)
private def m232 : Value sourceTheory.sig := .app "sign" [m231, m151] (by decide)
private def m233 : Value sourceTheory.sig := .app "pair" [m228, m232] (by decide)
private def m234 : Value sourceTheory.sig := .app "pair" [m153, m233] (by decide)
private def m235 : Value sourceTheory.sig := .app "pair" [m155, m234] (by decide)
private def m236 : Value sourceTheory.sig := .app "pair" [m154, m235] (by decide)
private def m237 : Value sourceTheory.sig := .app "pair" [m224, m233] (by decide)
private def m238 : Value sourceTheory.sig := .app "pair" [m154, m237] (by decide)
private def m239 : Value sourceTheory.sig := .app "pair" [m139, m238] (by decide)
private def m240 : Value sourceTheory.sig := .app "sign" [m239, m147] (by decide)
private def m241 : Value sourceTheory.sig := .app "pair" [m239, m240] (by decide)
private def m242 : Value sourceTheory.sig := .app "pair" [m154, m241] (by decide)
private def m243 : Value sourceTheory.sig := .app "pair" [m153, m242] (by decide)
private def m244 : Value sourceTheory.sig := .pub "LogCfm"
private def m245 : Value sourceTheory.sig := .app "h" [m224] (by decide)
private def m246 : Value sourceTheory.sig := .app "pair" [m154, m245] (by decide)
private def m247 : Value sourceTheory.sig := .app "pair" [m244, m246] (by decide)
private def m248 : Value sourceTheory.sig := .app "sign" [m247, m149] (by decide)
private def m249 : Value sourceTheory.sig := .app "pair" [m247, m248] (by decide)
private def m250 : Value sourceTheory.sig := .app "pair" [m153, m249] (by decide)
private def m251 : Value sourceTheory.sig := .app "pair" [m154, m250] (by decide)
private def m252 : Value sourceTheory.sig := .app "pair" [m199, m156] (by decide)
private def m253 : Value sourceTheory.sig := .app "sign" [m252, m147] (by decide)
private def m254 : Value sourceTheory.sig := .app "pair" [m252, m253] (by decide)
private def m255 : Value sourceTheory.sig := .app "pair" [m33, m254] (by decide)
private def m256 : Value sourceTheory.sig := .app "pair" [m2, m255] (by decide)
private def m257 : Value sourceTheory.sig := .app "pair" [m153, m256] (by decide)
private def m258 : Value sourceTheory.sig := .app "pair" [m232, m249] (by decide)
private def m259 : Value sourceTheory.sig := .app "pair" [m228, m258] (by decide)
private def m260 : Value sourceTheory.sig := .app "pair" [m255, m259] (by decide)
private def m261 : Value sourceTheory.sig := .app "pair" [m2, m260] (by decide)
private def m262 : Value sourceTheory.sig := .app "pair" [m153, m261] (by decide)
private def m263 : Value sourceTheory.sig := .app "verify" [m71, m70, m51] (by decide)
private def m264 : Value sourceTheory.sig := .app "true" [] (by decide)
private def m265 : Value sourceTheory.sig := .app "verify" [m78, m77, m16] (by decide)
private def m266 : Value sourceTheory.sig := .app "verify" [m94, m93, m55] (by decide)
private def m267 : Value sourceTheory.sig := .app "verify" [m95, m93, m57] (by decide)
private def m268 : Value sourceTheory.sig := .app "verify" [m104, m103, m53] (by decide)
private def m269 : Value sourceTheory.sig := .app "verify" [m130, m129, m55] (by decide)
private def m270 : Value sourceTheory.sig := .app "verify" [m134, m133, m57] (by decide)
private def m271 : Value sourceTheory.sig := .app "verify" [m143, m142, m53] (by decide)
private def m272 : Value sourceTheory.sig := .app "verify" [m164, m163, m45] (by decide)
private def m273 : Value sourceTheory.sig := .app "verify" [m170, m169, m16] (by decide)
private def m274 : Value sourceTheory.sig := .app "verify" [m194, m193, m150] (by decide)
private def m275 : Value sourceTheory.sig := .app "verify" [m195, m193, m152] (by decide)
private def m276 : Value sourceTheory.sig := .app "verify" [m203, m202, m148] (by decide)
private def m277 : Value sourceTheory.sig := .app "verify" [m228, m227, m150] (by decide)
private def m278 : Value sourceTheory.sig := .app "verify" [m232, m231, m152] (by decide)
private def m279 : Value sourceTheory.sig := .app "verify" [m240, m239, m148] (by decide)
private def m280 : Value sourceTheory.sig := .app "verify" [m248, m247, m150] (by decide)
private def m281 : Value sourceTheory.sig := .app "verify" [m253, m252, m148] (by decide)
private def m282 : Value sourceTheory.sig := .pub "Role_Zone"
private def m283 : Value sourceTheory.sig := .pub "Role_CA"
private def m284 : Value sourceTheory.sig := .pub "Role_Logger"
private def m285 : Value sourceTheory.sig := .pub "Parent_Init"
private def m286 : Value sourceTheory.sig := .pub "DT_Global_Init_Log"
private def m287 : Value sourceTheory.sig := .pub "Logger_Init"
private def m288 : Value sourceTheory.sig := .app "pair" [m287, m54] (by decide)
private def m289 : Value sourceTheory.sig := .app "pair" [m287, m56] (by decide)
private def m290 : Value sourceTheory.sig := .pub "Child_Init"
private def m291 : Value sourceTheory.sig := .app "pair" [m290, m44] (by decide)
private def m292 : Value sourceTheory.sig := .pub "Child_Init_Select_T1_Y"
private def m293 : Value sourceTheory.sig := .pub "Child_Key_Registered"
private def m294 : Value sourceTheory.sig := .app "pair" [m293, m43] (by decide)
private def m295 : Value sourceTheory.sig := .pub "CA_Init"
private def m296 : Value sourceTheory.sig := .app "pair" [m295, m52] (by decide)
private def m297 : Value sourceTheory.sig := .app "pair" [m290, m50] (by decide)
private def m298 : Value sourceTheory.sig := .app "pair" [m293, m49] (by decide)
private def m299 : Value sourceTheory.sig := .pub "CA_Preissuance_1"
private def m300 : Value sourceTheory.sig := .app "pair" [m299, m47] (by decide)
private def m301 : Value sourceTheory.sig := .pub "DSP_Retrieval"
private def m302 : Value sourceTheory.sig := .fresh 78
private def m303 : Value sourceTheory.sig := .app "pair" [m301, m302] (by decide)
private def m304 : Value sourceTheory.sig := .pub "CA_Preissuance_2"
private def m305 : Value sourceTheory.sig := .app "pair" [m304, m47] (by decide)
private def m306 : Value sourceTheory.sig := .app "pair" [m295, m147] (by decide)
private def m307 : Value sourceTheory.sig := .app "pair" [m287, m149] (by decide)
private def m308 : Value sourceTheory.sig := .pub "Logger_Attest"
private def m309 : Value sourceTheory.sig := .app "pair" [m308, m47] (by decide)
private def m310 : Value sourceTheory.sig := .pub "CA_Request_Logging"
private def m311 : Value sourceTheory.sig := .app "pair" [m310, m47] (by decide)
private def m312 : Value sourceTheory.sig := .pub "DT_Aggregate_T0"
private def m313 : Value sourceTheory.sig := .app "pair" [m287, m151] (by decide)
private def m314 : Value sourceTheory.sig := .app "pair" [m299, m32] (by decide)
private def m315 : Value sourceTheory.sig := .fresh 137
private def m316 : Value sourceTheory.sig := .app "pair" [m301, m315] (by decide)
private def m317 : Value sourceTheory.sig := .app "pair" [m304, m32] (by decide)
private def m318 : Value sourceTheory.sig := .app "pair" [m308, m32] (by decide)
private def m319 : Value sourceTheory.sig := .app "pair" [m310, m32] (by decide)
private def m320 : Value sourceTheory.sig := .pub "DT_Aggregate_T1"
private def m321 : Value sourceTheory.sig := .pub "Logger_Confirm"
private def m322 : Value sourceTheory.sig := .app "pair" [m321, m32] (by decide)
private def m323 : Value sourceTheory.sig := .pub "CA_Issuance"
private def m324 : Value sourceTheory.sig := .app "pair" [m323, m32] (by decide)
private def m325 : Value sourceTheory.sig := .pub "Child_Accept"
private def m326 : Value sourceTheory.sig := .app "pair" [m325, m32] (by decide)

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
    fresh sourceTheory 2,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 2)],
        publicNames := [("A", "$CA")] },
    fresh sourceTheory 7,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 7)],
        publicNames := [("A", "$CA.2")] },
    fresh sourceTheory 12,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 12)],
        publicNames := [("A", "$L1.2")] },
    fresh sourceTheory 17,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 17)],
        publicNames := [("A", "$L2.2")] },
    fresh sourceTheory 22,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 22)],
        publicNames := [("A", "$L1")] },
    fresh sourceTheory 27,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 27)],
        publicNames := [("A", "$L2")] },
    fresh sourceTheory 32,
    -- Parent_Init
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("skCA", 2), ("zskP", 32)],
        messages := [("pkL1", m8), ("pkL2", m10)],
        publicNames := [("CA", "$CA"), ("L1", "$L1"), ("L2", "$L2"), ("P", "$P")] },
    -- DT_Global_Init_Log
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
        messages := [("dsum_P", m30)] },
    -- Logger_Init
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("skL", 12)],
        publicNames := [("L", "$L1.2")] },
    -- Logger_Init
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("skL", 17)],
        publicNames := [("L", "$L2.2")] },
    fresh sourceTheory 48,
    -- Child_Init
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("zskC", 48)],
        publicNames := [("C", "$C")] },
    -- Child_Init_Select_T1_Y
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("zskC", 48)],
        publicNames := [("C", "$C")] },
    -- Parent_ChildRegister
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("zskP", 32)],
        messages := [("epoch", m32), ("rcP", m41), ("zone", m43), ("zpkC", m45)],
        publicNames := [("C", "$C"), ("P", "$P")] },
    -- CA_Init
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("skCA", 7)],
        publicNames := [("CA", "$CA.2")] },
    fresh sourceTheory 59,
    -- Child_Init
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("zskC", 59)],
        publicNames := [("C", "$C.1")] },
    -- Child_Init_Select_T0_X
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("zskC", 59)],
        publicNames := [("C", "$C.1")] },
    -- Parent_ChildRegister
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("zskP", 32)],
        messages := [("epoch", m47), ("rcP", m41), ("zone", m49), ("zpkC", m51)],
        publicNames := [("C", "$C.1"), ("P", "$P")] },
    -- Child_Submit_SDR
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("zskC", 59)],
        messages := [("epoch", m47), ("pkCA", m53), ("pkL1", m55), ("pkL2", m57), ("zone", m49), ("zpkP", m16)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.2"), ("L1", "$L1.2"), ("L2", "$L2.2"), ("P", "$P")] },
    observe sourceTheory m74,
    send sourceTheory m74,
    -- Parent_Approve_SDR
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("zskP", 32)],
        messages := [("epoch", m47), ("rcP", m41), ("sdr_sig", m71), ("zone", m49), ("zpkC", m51)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.2"), ("L1", "$L1.2"), ("L2", "$L2.2"), ("P", "$P")] },
    publicName sourceTheory "$C.1",
    publicName sourceTheory "$CA.2",
    construct sourceTheory "snd" [m74] (by decide +kernel),
    construct sourceTheory "snd" [m73] (by decide +kernel),
    observe sourceTheory m81,
    construct sourceTheory "snd" [m81] (by decide +kernel),
    construct sourceTheory "snd" [m80] (by decide +kernel),
    construct sourceTheory "fst" [m79] (by decide +kernel),
    publicName sourceTheory "RCert",
    construct sourceTheory "snd" [m79] (by decide +kernel),
    construct sourceTheory "snd" [m41] (by decide +kernel),
    construct sourceTheory "fst" [m40] (by decide +kernel),
    construct sourceTheory "fst" [m37] (by decide +kernel),
    publicName sourceTheory "$L1_P.3",
    publicName sourceTheory "$L2_P.3",
    construct sourceTheory "pair" [m82, m83] (by decide +kernel),
    construct sourceTheory "pair" [m21, m84] (by decide +kernel),
    publicName sourceTheory "?rcP_sig.3",
    construct sourceTheory "pair" [m85, m86] (by decide +kernel),
    construct sourceTheory "pair" [m33, m87] (by decide +kernel),
    construct sourceTheory "pair" [m78, m88] (by decide +kernel),
    construct sourceTheory "pair" [m72, m89] (by decide +kernel),
    construct sourceTheory "pair" [m60, m90] (by decide +kernel),
    construct sourceTheory "pair" [m58, m91] (by decide +kernel),
    send sourceTheory m92,
    fresh sourceTheory 78,
    -- CA_Preissuance_1
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("dsrid", 78), ("skCA", 7)],
        messages := [("apv", m78), ("epoch", m47), ("rcP", m88), ("sdr_sig", m71), ("zone", m49), ("zpkC", m51), ("zpkP", m16)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.2"), ("L1", "$L1.2"), ("L2", "$L2.2"), ("P", "$P")] },
    -- DSP_Retrieval
    GroundBindings.protocolStep sourceTheory 33 (by decide) {
        fresh := [("dsrid", 78), ("skL1", 12), ("skL2", 17)],
        messages := [("dlgts", m27), ("epoch", m47), ("htbs", m22), ("rest", m24), ("zone", m13)],
        publicNames := [("Client", "$CA.2"), ("L1", "$L1.2"), ("L2", "$L2.2")] },
    -- CA_Preissuance_2
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
        fresh := [("dsrid", 78), ("skCA", 7)],
        messages := [("apv", m78), ("dlgt1", m25), ("dlgt2", m25), ("dsp_sig1", m94), ("dsp_sig2", m95), ("epoch", m47), ("htbsP", m22), ("pkL1", m55), ("pkL2", m57), ("rcP_sig", m86), ("sdr_sig", m71), ("tbsP", m21), ("zone", m49), ("zpkC", m51)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.2"), ("L1", "$L1.2"), ("L1_P", "$L1_P.3"), ("L2", "$L2.2"), ("L2_P", "$L2_P.3"), ("P", "$P")] },
    fresh sourceTheory 87,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 87)],
        publicNames := [("A", "$CA.1")] },
    -- CA_Init
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("skCA", 87)],
        publicNames := [("CA", "$CA.1")] },
    fresh sourceTheory 94,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 94)],
        publicNames := [("A", "$L1.1")] },
    -- Logger_Init
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("skL", 94)],
        publicNames := [("L", "$L1.1")] },
    publicName sourceTheory "$L1.2",
    publicName sourceTheory "$L2.2",
    observe sourceTheory m108,
    construct sourceTheory "snd" [m108] (by decide +kernel),
    construct sourceTheory "snd" [m107] (by decide +kernel),
    construct sourceTheory "snd" [m106] (by decide +kernel),
    publicName sourceTheory "$L1_P.2",
    publicName sourceTheory "$L2_P.2",
    construct sourceTheory "pair" [m109, m110] (by decide +kernel),
    construct sourceTheory "pair" [m21, m111] (by decide +kernel),
    publicName sourceTheory "?rcP_sig.2",
    construct sourceTheory "pair" [m112, m113] (by decide +kernel),
    construct sourceTheory "pair" [m33, m114] (by decide +kernel),
    construct sourceTheory "pair" [m105, m115] (by decide +kernel),
    construct sourceTheory "pair" [m62, m116] (by decide +kernel),
    construct sourceTheory "pair" [m61, m117] (by decide +kernel),
    construct sourceTheory "pair" [m60, m118] (by decide +kernel),
    send sourceTheory m119,
    -- Logger_Attest
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("skL1", 12), ("skL2", 17)],
        messages := [("apv", m78), ("dlgt1", m25), ("dlgt2", m25), ("epoch", m47), ("hrcp", m22), ("pkCA", m53), ("prl_sig", m104), ("rcP_sig", m113), ("rest", m24), ("sdr_sig", m71), ("tbsP", m21), ("zone", m49), ("zpkC", m51), ("zpkP", m16)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.2"), ("L1", "$L1.2"), ("L1_P", "$L1_P.2"), ("L2", "$L2.2"), ("L2_P", "$L2_P.2"), ("P", "$P")] },
    observe sourceTheory m138,
    send sourceTheory m138,
    -- CA_Request_Logging
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("skCA", 7)],
        messages := [("att1", m130), ("att2", m134), ("epoch", m47), ("pkL1", m55), ("pkL2", m57), ("sdr_sig", m71), ("tbsrc", m100), ("zone", m49), ("zpkC", m51)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.2"), ("L1", "$L1.2"), ("L2", "$L2.2"), ("P", "$P")] },
    observe sourceTheory m146,
    construct sourceTheory "snd" [m146] (by decide +kernel),
    send sourceTheory m145,
    -- DT_Aggregate_T0_New
    GroundBindings.protocolStep sourceTheory 34 (by decide) {
        messages := [("att1", m130), ("att2", m134), ("htbs", m121), ("htbsP", m22), ("lreq_sig", m143), ("pkCA", m53), ("pkL1", m55), ("pkL2", m57), ("zone", m49)],
        publicNames := [("CA", "$CA.2"), ("L1", "$L1.2"), ("L2", "$L2.2")] },
    fresh sourceTheory 118,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 118)],
        publicNames := [("A", "$L2.1")] },
    -- Logger_Init
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("skL", 118)],
        publicNames := [("L", "$L2.1")] },
    -- Child_Submit_SDR
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("zskC", 48)],
        messages := [("epoch", m32), ("pkCA", m148), ("pkL1", m150), ("pkL2", m152), ("zone", m43), ("zpkP", m16)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    -- Child_Send_Approved_SDR
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("zskC", 48)],
        messages := [("apv", m0), ("epoch", m32), ("rcP", m1), ("sdr_sig", m164), ("zone", m43), ("zpkC", m45), ("zpkP", m16)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    observe sourceTheory m167,
    send sourceTheory m167,
    -- Parent_Approve_SDR
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("zskP", 32)],
        messages := [("epoch", m32), ("rcP", m41), ("sdr_sig", m164), ("zone", m43), ("zpkC", m45)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    publicName sourceTheory "$CA.1",
    construct sourceTheory "snd" [m167] (by decide +kernel),
    construct sourceTheory "snd" [m166] (by decide +kernel),
    observe sourceTheory m173,
    construct sourceTheory "snd" [m173] (by decide +kernel),
    construct sourceTheory "snd" [m172] (by decide +kernel),
    construct sourceTheory "fst" [m171] (by decide +kernel),
    publicName sourceTheory "$L1_P",
    publicName sourceTheory "$L2_P",
    construct sourceTheory "pair" [m174, m175] (by decide +kernel),
    construct sourceTheory "pair" [m21, m176] (by decide +kernel),
    publicName sourceTheory "?rcP_sig",
    construct sourceTheory "pair" [m177, m178] (by decide +kernel),
    construct sourceTheory "pair" [m33, m179] (by decide +kernel),
    construct sourceTheory "pair" [m170, m180] (by decide +kernel),
    construct sourceTheory "pair" [m165, m181] (by decide +kernel),
    construct sourceTheory "pair" [m153, m182] (by decide +kernel),
    construct sourceTheory "pair" [m2, m183] (by decide +kernel),
    send sourceTheory m184,
    fresh sourceTheory 137,
    -- CA_Preissuance_1
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("dsrid", 137), ("skCA", 87)],
        messages := [("apv", m170), ("epoch", m32), ("rcP", m180), ("sdr_sig", m164), ("zone", m43), ("zpkC", m45), ("zpkP", m16)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    -- DSP_Retrieval
    GroundBindings.protocolStep sourceTheory 33 (by decide) {
        fresh := [("dsrid", 137), ("skL1", 94), ("skL2", 118)],
        messages := [("dlgts", m186), ("epoch", m32), ("htbs", m22), ("rest", m189), ("zone", m13)],
        publicNames := [("Client", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1")] },
    -- CA_Preissuance_2
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
        fresh := [("dsrid", 137), ("skCA", 87)],
        messages := [("apv", m170), ("dlgt1", m49), ("dlgt2", m25), ("dsp_sig1", m194), ("dsp_sig2", m195), ("epoch", m32), ("htbsP", m22), ("pkL1", m150), ("pkL2", m152), ("rcP_sig", m178), ("sdr_sig", m164), ("tbsP", m21), ("zone", m43), ("zpkC", m45)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L1_P", "$L1_P"), ("L2", "$L2.1"), ("L2_P", "$L2_P"), ("P", "$P")] },
    publicName sourceTheory "$L1.1",
    publicName sourceTheory "$L2.1",
    observe sourceTheory m207,
    construct sourceTheory "snd" [m207] (by decide +kernel),
    construct sourceTheory "snd" [m206] (by decide +kernel),
    construct sourceTheory "snd" [m205] (by decide +kernel),
    publicName sourceTheory "$L1_P.1",
    publicName sourceTheory "$L2_P.1",
    construct sourceTheory "pair" [m208, m209] (by decide +kernel),
    construct sourceTheory "pair" [m21, m210] (by decide +kernel),
    publicName sourceTheory "?rcP_sig.1",
    construct sourceTheory "pair" [m211, m212] (by decide +kernel),
    construct sourceTheory "pair" [m33, m213] (by decide +kernel),
    construct sourceTheory "pair" [m204, m214] (by decide +kernel),
    construct sourceTheory "pair" [m155, m215] (by decide +kernel),
    construct sourceTheory "pair" [m154, m216] (by decide +kernel),
    construct sourceTheory "pair" [m153, m217] (by decide +kernel),
    send sourceTheory m218,
    -- Logger_Attest
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("skL1", 94), ("skL2", 118)],
        messages := [("apv", m170), ("dlgt1", m49), ("dlgt2", m25), ("epoch", m32), ("hrcp", m22), ("pkCA", m148), ("prl_sig", m203), ("rcP_sig", m212), ("rest", m189), ("sdr_sig", m164), ("tbsP", m21), ("zone", m43), ("zpkC", m45), ("zpkP", m16)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L1_P", "$L1_P.1"), ("L2", "$L2.1"), ("L2_P", "$L2_P.1"), ("P", "$P")] },
    observe sourceTheory m236,
    send sourceTheory m236,
    -- CA_Request_Logging
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("skCA", 87)],
        messages := [("att1", m228), ("att2", m232), ("epoch", m32), ("pkL1", m150), ("pkL2", m152), ("sdr_sig", m164), ("tbsrc", m199), ("zone", m43), ("zpkC", m45)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    observe sourceTheory m243,
    construct sourceTheory "snd" [m243] (by decide +kernel),
    send sourceTheory m242,
    send sourceTheory m243,
    -- DT_Aggregate_T1_New
    GroundBindings.protocolStep sourceTheory 35 (by decide) {
        messages := [("att1", m228), ("att2", m232), ("existing_dlgt", m49), ("htbs", m219), ("htbsC", m121), ("htbsP", m22), ("lreq_sig", m240), ("pkCA", m148), ("pkL1", m150), ("pkL2", m152), ("zone", m43)],
        publicNames := [("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1")] },
    -- Logger_Confirm
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
        fresh := [("skL1", 94)],
        messages := [("att1", m228), ("att2", m232), ("epoch", m32), ("htbs", m219), ("lreq_sig", m240), ("pkCA", m148), ("pkL1", m150), ("pkL2", m152), ("zone", m43)],
        publicNames := [("C", "$C.2"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P.2")] },
    observe sourceTheory m251,
    send sourceTheory m251,
    -- CA_Issuance
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
        fresh := [("skCA", 87)],
        messages := [("att1", m228), ("att2", m232), ("epoch", m32), ("hnds", m245), ("htbs", m219), ("lcfm_sig", m248), ("lreq", m241), ("pkL1", m150), ("zone", m43), ("zpkC", m45)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P.1")] },
    observe sourceTheory m257,
    construct sourceTheory "snd" [m257] (by decide +kernel),
    construct sourceTheory "snd" [m256] (by decide +kernel),
    construct sourceTheory "snd" [m236] (by decide +kernel),
    construct sourceTheory "snd" [m235] (by decide +kernel),
    construct sourceTheory "snd" [m234] (by decide +kernel),
    construct sourceTheory "fst" [m233] (by decide +kernel),
    construct sourceTheory "snd" [m233] (by decide +kernel),
    construct sourceTheory "snd" [m251] (by decide +kernel),
    construct sourceTheory "snd" [m250] (by decide +kernel),
    construct sourceTheory "pair" [m232, m249] (by decide +kernel),
    construct sourceTheory "pair" [m228, m258] (by decide +kernel),
    construct sourceTheory "pair" [m255, m259] (by decide +kernel),
    construct sourceTheory "pair" [m2, m260] (by decide +kernel),
    construct sourceTheory "pair" [m153, m261] (by decide +kernel),
    send sourceTheory m262,
    -- Child_Accept
    GroundBindings.protocolStep sourceTheory 21 (by decide) {
        fresh := [("zskC", 48)],
        messages := [("att1", m228), ("att2", m232), ("epoch", m32), ("hnds", m245), ("lcfm_sig", m248), ("logged_htbs", m219), ("pkCA", m148), ("pkL1", m150), ("pkL2", m152), ("rcert_sig", m253), ("sdr_sig", m164), ("zone", m43), ("zpkC", m45)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_ChildKeyRegistered {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ChildKeyRegistered" xs q) :
    (q = 29 ∧ xs = [cls m32.term, cls m43.term, cls m4.term, cls m2.term, cls m45.term]) ∨
    (q = 34 ∧ xs = [cls m47.term, cls m49.term, cls m4.term, cls m58.term, cls m51.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(29, [m32.term, m43.term, m4.term, m2.term, m45.term]), (34, [m47.term, m49.term, m4.term, m58.term, m51.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_ChildRCertRequested {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ChildRCertRequested" xs q) :
    (q = 104 ∧ xs = [cls m32.term, cls m43.term, cls m4.term, cls m2.term, cls m44.term, cls m153.term, cls m154.term, cls m155.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(104, [m32.term, m43.term, m4.term, m2.term, m44.term, m153.term, m154.term, m155.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ChildZoneDelegated {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ChildZoneDelegated" xs q) :
    (q = 178 ∧ xs = [cls m32.term, cls m43.term, cls m4.term, cls m2.term, cls m44.term, cls m153.term, cls m154.term, cls m155.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(178, [m32.term, m43.term, m4.term, m2.term, m44.term, m153.term, m154.term, m155.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Eq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Eq" xs q) :
    (q = 38 ∧ xs = [cls m263.term, cls m264.term]) ∨
    (q = 65 ∧ xs = [cls m265.term, cls m264.term]) ∨
    (q = 65 ∧ xs = [cls m263.term, cls m264.term]) ∨
    (q = 67 ∧ xs = [cls m266.term, cls m264.term]) ∨
    (q = 67 ∧ xs = [cls m267.term, cls m264.term]) ∨
    (q = 67 ∧ xs = [cls m22.term, cls m22.term]) ∨
    (q = 92 ∧ xs = [cls m268.term, cls m264.term]) ∨
    (q = 92 ∧ xs = [cls m265.term, cls m264.term]) ∨
    (q = 92 ∧ xs = [cls m263.term, cls m264.term]) ∨
    (q = 92 ∧ xs = [cls m22.term, cls m22.term]) ∨
    (q = 95 ∧ xs = [cls m269.term, cls m264.term]) ∨
    (q = 95 ∧ xs = [cls m270.term, cls m264.term]) ∨
    (q = 99 ∧ xs = [cls m271.term, cls m264.term]) ∨
    (q = 99 ∧ xs = [cls m269.term, cls m264.term]) ∨
    (q = 99 ∧ xs = [cls m270.term, cls m264.term]) ∨
    (q = 107 ∧ xs = [cls m272.term, cls m264.term]) ∨
    (q = 128 ∧ xs = [cls m273.term, cls m264.term]) ∨
    (q = 128 ∧ xs = [cls m272.term, cls m264.term]) ∨
    (q = 130 ∧ xs = [cls m274.term, cls m264.term]) ∨
    (q = 130 ∧ xs = [cls m275.term, cls m264.term]) ∨
    (q = 130 ∧ xs = [cls m22.term, cls m22.term]) ∨
    (q = 149 ∧ xs = [cls m276.term, cls m264.term]) ∨
    (q = 149 ∧ xs = [cls m273.term, cls m264.term]) ∨
    (q = 149 ∧ xs = [cls m272.term, cls m264.term]) ∨
    (q = 149 ∧ xs = [cls m22.term, cls m22.term]) ∨
    (q = 152 ∧ xs = [cls m277.term, cls m264.term]) ∨
    (q = 152 ∧ xs = [cls m278.term, cls m264.term]) ∨
    (q = 157 ∧ xs = [cls m279.term, cls m264.term]) ∨
    (q = 157 ∧ xs = [cls m277.term, cls m264.term]) ∨
    (q = 157 ∧ xs = [cls m278.term, cls m264.term]) ∨
    (q = 158 ∧ xs = [cls m279.term, cls m264.term]) ∨
    (q = 158 ∧ xs = [cls m277.term, cls m264.term]) ∨
    (q = 158 ∧ xs = [cls m278.term, cls m264.term]) ∨
    (q = 161 ∧ xs = [cls m280.term, cls m264.term]) ∨
    (q = 161 ∧ xs = [cls m245.term, cls m245.term]) ∨
    (q = 178 ∧ xs = [cls m281.term, cls m264.term]) ∨
    (q = 178 ∧ xs = [cls m277.term, cls m264.term]) ∨
    (q = 178 ∧ xs = [cls m278.term, cls m264.term]) ∨
    (q = 178 ∧ xs = [cls m280.term, cls m264.term]) ∨
    (q = 178 ∧ xs = [cls m245.term, cls m245.term]) ∨
    (q = 178 ∧ xs = [cls m219.term, cls m219.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(38, [m263.term, m264.term]), (65, [m265.term, m264.term]), (65, [m263.term, m264.term]), (67, [m266.term, m264.term]), (67, [m267.term, m264.term]), (67, [m22.term, m22.term]), (92, [m268.term, m264.term]), (92, [m265.term, m264.term]), (92, [m263.term, m264.term]), (92, [m22.term, m22.term]), (95, [m269.term, m264.term]), (95, [m270.term, m264.term]), (99, [m271.term, m264.term]), (99, [m269.term, m264.term]), (99, [m270.term, m264.term]), (107, [m272.term, m264.term]), (128, [m273.term, m264.term]), (128, [m272.term, m264.term]), (130, [m274.term, m264.term]), (130, [m275.term, m264.term]), (130, [m22.term, m22.term]), (149, [m276.term, m264.term]), (149, [m273.term, m264.term]), (149, [m272.term, m264.term]), (149, [m22.term, m22.term]), (152, [m277.term, m264.term]), (152, [m278.term, m264.term]), (157, [m279.term, m264.term]), (157, [m277.term, m264.term]), (157, [m278.term, m264.term]), (158, [m279.term, m264.term]), (158, [m277.term, m264.term]), (158, [m278.term, m264.term]), (161, [m280.term, m264.term]), (161, [m245.term, m245.term]), (178, [m281.term, m264.term]), (178, [m277.term, m264.term]), (178, [m278.term, m264.term]), (178, [m280.term, m264.term]), (178, [m245.term, m245.term]), (178, [m219.term, m219.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))))))))

private theorem possibilities_IsType {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "IsType" xs q) :
    (q = 22 ∧ xs = [cls m282.term, cls m4.term]) ∨
    (q = 22 ∧ xs = [cls m283.term, cls m17.term]) ∨
    (q = 22 ∧ xs = [cls m284.term, cls m34.term]) ∨
    (q = 22 ∧ xs = [cls m284.term, cls m35.term]) ∨
    (q = 24 ∧ xs = [cls m284.term, cls m61.term]) ∨
    (q = 25 ∧ xs = [cls m284.term, cls m62.term]) ∨
    (q = 27 ∧ xs = [cls m282.term, cls m2.term]) ∨
    (q = 30 ∧ xs = [cls m283.term, cls m60.term]) ∨
    (q = 32 ∧ xs = [cls m282.term, cls m58.term]) ∨
    (q = 35 ∧ xs = [cls m283.term, cls m60.term]) ∨
    (q = 35 ∧ xs = [cls m284.term, cls m61.term]) ∨
    (q = 35 ∧ xs = [cls m284.term, cls m62.term]) ∨
    (q = 38 ∧ xs = [cls m283.term, cls m60.term]) ∨
    (q = 38 ∧ xs = [cls m284.term, cls m61.term]) ∨
    (q = 38 ∧ xs = [cls m284.term, cls m62.term]) ∨
    (q = 65 ∧ xs = [cls m282.term, cls m58.term]) ∨
    (q = 65 ∧ xs = [cls m282.term, cls m4.term]) ∨
    (q = 65 ∧ xs = [cls m283.term, cls m60.term]) ∨
    (q = 65 ∧ xs = [cls m284.term, cls m61.term]) ∨
    (q = 65 ∧ xs = [cls m284.term, cls m62.term]) ∨
    (q = 66 ∧ xs = [cls m284.term, cls m61.term]) ∨
    (q = 66 ∧ xs = [cls m284.term, cls m62.term]) ∨
    (q = 70 ∧ xs = [cls m283.term, cls m153.term]) ∨
    (q = 73 ∧ xs = [cls m284.term, cls m154.term]) ∨
    (q = 92 ∧ xs = [cls m282.term, cls m58.term]) ∨
    (q = 92 ∧ xs = [cls m282.term, cls m4.term]) ∨
    (q = 92 ∧ xs = [cls m283.term, cls m60.term]) ∨
    (q = 92 ∧ xs = [cls m284.term, cls m61.term]) ∨
    (q = 92 ∧ xs = [cls m284.term, cls m62.term]) ∨
    (q = 99 ∧ xs = [cls m283.term, cls m60.term]) ∨
    (q = 99 ∧ xs = [cls m284.term, cls m61.term]) ∨
    (q = 99 ∧ xs = [cls m284.term, cls m62.term]) ∨
    (q = 102 ∧ xs = [cls m284.term, cls m155.term]) ∨
    (q = 103 ∧ xs = [cls m283.term, cls m153.term]) ∨
    (q = 103 ∧ xs = [cls m284.term, cls m154.term]) ∨
    (q = 103 ∧ xs = [cls m284.term, cls m155.term]) ∨
    (q = 107 ∧ xs = [cls m283.term, cls m153.term]) ∨
    (q = 107 ∧ xs = [cls m284.term, cls m154.term]) ∨
    (q = 107 ∧ xs = [cls m284.term, cls m155.term]) ∨
    (q = 128 ∧ xs = [cls m282.term, cls m2.term]) ∨
    (q = 128 ∧ xs = [cls m282.term, cls m4.term]) ∨
    (q = 128 ∧ xs = [cls m283.term, cls m153.term]) ∨
    (q = 128 ∧ xs = [cls m284.term, cls m154.term]) ∨
    (q = 128 ∧ xs = [cls m284.term, cls m155.term]) ∨
    (q = 129 ∧ xs = [cls m284.term, cls m154.term]) ∨
    (q = 129 ∧ xs = [cls m284.term, cls m155.term]) ∨
    (q = 149 ∧ xs = [cls m282.term, cls m2.term]) ∨
    (q = 149 ∧ xs = [cls m282.term, cls m4.term]) ∨
    (q = 149 ∧ xs = [cls m283.term, cls m153.term]) ∨
    (q = 149 ∧ xs = [cls m284.term, cls m154.term]) ∨
    (q = 149 ∧ xs = [cls m284.term, cls m155.term]) ∨
    (q = 157 ∧ xs = [cls m283.term, cls m153.term]) ∨
    (q = 157 ∧ xs = [cls m284.term, cls m154.term]) ∨
    (q = 157 ∧ xs = [cls m284.term, cls m155.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(22, [m282.term, m4.term]), (22, [m283.term, m17.term]), (22, [m284.term, m34.term]), (22, [m284.term, m35.term]), (24, [m284.term, m61.term]), (25, [m284.term, m62.term]), (27, [m282.term, m2.term]), (30, [m283.term, m60.term]), (32, [m282.term, m58.term]), (35, [m283.term, m60.term]), (35, [m284.term, m61.term]), (35, [m284.term, m62.term]), (38, [m283.term, m60.term]), (38, [m284.term, m61.term]), (38, [m284.term, m62.term]), (65, [m282.term, m58.term]), (65, [m282.term, m4.term]), (65, [m283.term, m60.term]), (65, [m284.term, m61.term]), (65, [m284.term, m62.term]), (66, [m284.term, m61.term]), (66, [m284.term, m62.term]), (70, [m283.term, m153.term]), (73, [m284.term, m154.term]), (92, [m282.term, m58.term]), (92, [m282.term, m4.term]), (92, [m283.term, m60.term]), (92, [m284.term, m61.term]), (92, [m284.term, m62.term]), (99, [m283.term, m60.term]), (99, [m284.term, m61.term]), (99, [m284.term, m62.term]), (102, [m284.term, m155.term]), (103, [m283.term, m153.term]), (103, [m284.term, m154.term]), (103, [m284.term, m155.term]), (107, [m283.term, m153.term]), (107, [m284.term, m154.term]), (107, [m284.term, m155.term]), (128, [m282.term, m2.term]), (128, [m282.term, m4.term]), (128, [m283.term, m153.term]), (128, [m284.term, m154.term]), (128, [m284.term, m155.term]), (129, [m284.term, m154.term]), (129, [m284.term, m155.term]), (149, [m282.term, m2.term]), (149, [m282.term, m4.term]), (149, [m283.term, m153.term]), (149, [m284.term, m154.term]), (149, [m284.term, m155.term]), (157, [m283.term, m153.term]), (157, [m284.term, m154.term]), (157, [m284.term, m155.term])] at hr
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
    (q = 10 ∧ xs = [cls m17.term, cls m38.term]) ∨
    (q = 12 ∧ xs = [cls m60.term, cls m52.term]) ∨
    (q = 14 ∧ xs = [cls m61.term, cls m54.term]) ∨
    (q = 16 ∧ xs = [cls m62.term, cls m56.term]) ∨
    (q = 18 ∧ xs = [cls m34.term, cls m7.term]) ∨
    (q = 20 ∧ xs = [cls m35.term, cls m9.term]) ∨
    (q = 27 ∧ xs = [cls m2.term, cls m44.term]) ∨
    (q = 32 ∧ xs = [cls m58.term, cls m50.term]) ∨
    (q = 69 ∧ xs = [cls m153.term, cls m147.term]) ∨
    (q = 72 ∧ xs = [cls m154.term, cls m149.term]) ∨
    (q = 101 ∧ xs = [cls m155.term, cls m151.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(10, [m17.term, m38.term]), (12, [m60.term, m52.term]), (14, [m61.term, m54.term]), (16, [m62.term, m56.term]), (18, [m34.term, m7.term]), (20, [m35.term, m9.term]), (27, [m2.term, m44.term]), (32, [m58.term, m50.term]), (69, [m153.term, m147.term]), (72, [m154.term, m149.term]), (101, [m155.term, m151.term])] at hr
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
    (q = 22 ∧ xs = [cls m17.term, cls m34.term]) ∨
    (q = 22 ∧ xs = [cls m17.term, cls m35.term]) ∨
    (q = 22 ∧ xs = [cls m34.term, cls m35.term]) ∨
    (q = 35 ∧ xs = [cls m60.term, cls m61.term]) ∨
    (q = 35 ∧ xs = [cls m60.term, cls m62.term]) ∨
    (q = 35 ∧ xs = [cls m61.term, cls m62.term]) ∨
    (q = 38 ∧ xs = [cls m60.term, cls m61.term]) ∨
    (q = 38 ∧ xs = [cls m60.term, cls m62.term]) ∨
    (q = 38 ∧ xs = [cls m61.term, cls m62.term]) ∨
    (q = 65 ∧ xs = [cls m60.term, cls m61.term]) ∨
    (q = 65 ∧ xs = [cls m60.term, cls m62.term]) ∨
    (q = 65 ∧ xs = [cls m61.term, cls m62.term]) ∨
    (q = 66 ∧ xs = [cls m61.term, cls m62.term]) ∨
    (q = 67 ∧ xs = [cls m25.term, cls m49.term]) ∨
    (q = 67 ∧ xs = [cls m25.term, cls m49.term]) ∨
    (q = 92 ∧ xs = [cls m60.term, cls m61.term]) ∨
    (q = 92 ∧ xs = [cls m60.term, cls m62.term]) ∨
    (q = 92 ∧ xs = [cls m61.term, cls m62.term]) ∨
    (q = 92 ∧ xs = [cls m25.term, cls m49.term]) ∨
    (q = 92 ∧ xs = [cls m25.term, cls m49.term]) ∨
    (q = 99 ∧ xs = [cls m60.term, cls m61.term]) ∨
    (q = 99 ∧ xs = [cls m60.term, cls m62.term]) ∨
    (q = 99 ∧ xs = [cls m61.term, cls m62.term]) ∨
    (q = 103 ∧ xs = [cls m153.term, cls m154.term]) ∨
    (q = 103 ∧ xs = [cls m153.term, cls m155.term]) ∨
    (q = 103 ∧ xs = [cls m154.term, cls m155.term]) ∨
    (q = 107 ∧ xs = [cls m153.term, cls m154.term]) ∨
    (q = 107 ∧ xs = [cls m153.term, cls m155.term]) ∨
    (q = 107 ∧ xs = [cls m154.term, cls m155.term]) ∨
    (q = 128 ∧ xs = [cls m153.term, cls m154.term]) ∨
    (q = 128 ∧ xs = [cls m153.term, cls m155.term]) ∨
    (q = 128 ∧ xs = [cls m154.term, cls m155.term]) ∨
    (q = 129 ∧ xs = [cls m154.term, cls m155.term]) ∨
    (q = 130 ∧ xs = [cls m49.term, cls m43.term]) ∨
    (q = 130 ∧ xs = [cls m25.term, cls m43.term]) ∨
    (q = 149 ∧ xs = [cls m153.term, cls m154.term]) ∨
    (q = 149 ∧ xs = [cls m153.term, cls m155.term]) ∨
    (q = 149 ∧ xs = [cls m154.term, cls m155.term]) ∨
    (q = 149 ∧ xs = [cls m49.term, cls m43.term]) ∨
    (q = 149 ∧ xs = [cls m25.term, cls m43.term]) ∨
    (q = 157 ∧ xs = [cls m153.term, cls m154.term]) ∨
    (q = 157 ∧ xs = [cls m153.term, cls m155.term]) ∨
    (q = 157 ∧ xs = [cls m154.term, cls m155.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(22, [m17.term, m34.term]), (22, [m17.term, m35.term]), (22, [m34.term, m35.term]), (35, [m60.term, m61.term]), (35, [m60.term, m62.term]), (35, [m61.term, m62.term]), (38, [m60.term, m61.term]), (38, [m60.term, m62.term]), (38, [m61.term, m62.term]), (65, [m60.term, m61.term]), (65, [m60.term, m62.term]), (65, [m61.term, m62.term]), (66, [m61.term, m62.term]), (67, [m25.term, m49.term]), (67, [m25.term, m49.term]), (92, [m60.term, m61.term]), (92, [m60.term, m62.term]), (92, [m61.term, m62.term]), (92, [m25.term, m49.term]), (92, [m25.term, m49.term]), (99, [m60.term, m61.term]), (99, [m60.term, m62.term]), (99, [m61.term, m62.term]), (103, [m153.term, m154.term]), (103, [m153.term, m155.term]), (103, [m154.term, m155.term]), (107, [m153.term, m154.term]), (107, [m153.term, m155.term]), (107, [m154.term, m155.term]), (128, [m153.term, m154.term]), (128, [m153.term, m155.term]), (128, [m154.term, m155.term]), (129, [m154.term, m155.term]), (130, [m49.term, m43.term]), (130, [m25.term, m43.term]), (149, [m153.term, m154.term]), (149, [m153.term, m155.term]), (149, [m154.term, m155.term]), (149, [m49.term, m43.term]), (149, [m25.term, m43.term]), (157, [m153.term, m154.term]), (157, [m153.term, m155.term]), (157, [m154.term, m155.term])] at hr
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
    (q = 22 ∧ xs = [cls m285.term]) ∨
    (q = 23 ∧ xs = [cls m286.term]) ∨
    (q = 24 ∧ xs = [cls m288.term]) ∨
    (q = 25 ∧ xs = [cls m289.term]) ∨
    (q = 27 ∧ xs = [cls m291.term]) ∨
    (q = 28 ∧ xs = [cls m292.term]) ∨
    (q = 29 ∧ xs = [cls m294.term]) ∨
    (q = 30 ∧ xs = [cls m296.term]) ∨
    (q = 32 ∧ xs = [cls m297.term]) ∨
    (q = 34 ∧ xs = [cls m298.term]) ∨
    (q = 65 ∧ xs = [cls m300.term]) ∨
    (q = 66 ∧ xs = [cls m303.term]) ∨
    (q = 67 ∧ xs = [cls m305.term]) ∨
    (q = 70 ∧ xs = [cls m306.term]) ∨
    (q = 73 ∧ xs = [cls m307.term]) ∨
    (q = 92 ∧ xs = [cls m309.term]) ∨
    (q = 95 ∧ xs = [cls m311.term]) ∨
    (q = 99 ∧ xs = [cls m312.term]) ∨
    (q = 102 ∧ xs = [cls m313.term]) ∨
    (q = 128 ∧ xs = [cls m314.term]) ∨
    (q = 129 ∧ xs = [cls m316.term]) ∨
    (q = 130 ∧ xs = [cls m317.term]) ∨
    (q = 149 ∧ xs = [cls m318.term]) ∨
    (q = 152 ∧ xs = [cls m319.term]) ∨
    (q = 157 ∧ xs = [cls m320.term]) ∨
    (q = 158 ∧ xs = [cls m322.term]) ∨
    (q = 161 ∧ xs = [cls m324.term]) ∨
    (q = 178 ∧ xs = [cls m326.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(22, [m285.term]), (23, [m286.term]), (24, [m288.term]), (25, [m289.term]), (27, [m291.term]), (28, [m292.term]), (29, [m294.term]), (30, [m296.term]), (32, [m297.term]), (34, [m298.term]), (65, [m300.term]), (66, [m303.term]), (67, [m305.term]), (70, [m306.term]), (73, [m307.term]), (92, [m309.term]), (95, [m311.term]), (99, [m312.term]), (102, [m313.term]), (128, [m314.term]), (129, [m316.term]), (130, [m317.term]), (149, [m318.term]), (152, [m319.term]), (157, [m320.term]), (158, [m322.term]), (161, [m324.term]), (178, [m326.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))))))))))))))))))))))))

private theorem law_Equality : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.Equality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Eq" [cls msg_x, cls msg_y] time_i) → (EqE sourceTheory.sig.equations msg_x msg_y)))))
  intro msg_x _ msg_y _ time_i
  rintro h0
  have rows_h0 := possibilities_Eq h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have verified4 : cls m274.term = cls m264.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m193.term else m149.term))
  have verified5 : cls m275.term = cls m264.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m193.term else m151.term))
  have verified6 : cls m266.term = cls m264.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m93.term else m54.term))
  have verified7 : cls m267.term = cls m264.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m93.term else m56.term))
  have verified8 : cls m281.term = cls m264.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m252.term else m147.term))
  have verified9 : cls m279.term = cls m264.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m239.term else m147.term))
  have verified10 : cls m271.term = cls m264.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m142.term else m52.term))
  have verified11 : cls m277.term = cls m264.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m227.term else m149.term))
  have verified12 : cls m269.term = cls m264.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m129.term else m54.term))
  have verified13 : cls m278.term = cls m264.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m231.term else m151.term))
  have verified14 : cls m270.term = cls m264.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m133.term else m56.term))
  have verified15 : cls m280.term = cls m264.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m247.term else m149.term))
  have verified16 : cls m268.term = cls m264.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m103.term else m52.term))
  have verified17 : cls m276.term = cls m264.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m202.term else m147.term))
  have verified18 : cls m265.term = cls m264.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m77.term else m15.term))
  have verified19 : cls m273.term = cls m264.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m169.term else m15.term))
  have verified20 : cls m263.term = cls m264.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m70.term else m50.term))
  have verified21 : cls m272.term = cls m264.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m163.term else m44.term))
  have apart0 : cls m245.term ≠ cls m219.term :=
    distinctMessages m245.term m219.term (by decide +kernel)
  have apart1 : cls m245.term ≠ cls m22.term :=
    distinctMessages m245.term m22.term (by decide +kernel)
  have apart2 : cls m245.term ≠ cls m264.term :=
    distinctMessages m245.term m264.term (by decide +kernel)
  have apart3 : cls m245.term ≠ cls m274.term :=
    distinctMessages m245.term m274.term (by decide +kernel)
  have apart4 : cls m245.term ≠ cls m275.term :=
    distinctMessages m245.term m275.term (by decide +kernel)
  have apart5 : cls m245.term ≠ cls m266.term :=
    distinctMessages m245.term m266.term (by decide +kernel)
  have apart6 : cls m245.term ≠ cls m267.term :=
    distinctMessages m245.term m267.term (by decide +kernel)
  have apart7 : cls m245.term ≠ cls m281.term :=
    distinctMessages m245.term m281.term (by decide +kernel)
  have apart8 : cls m245.term ≠ cls m279.term :=
    distinctMessages m245.term m279.term (by decide +kernel)
  have apart9 : cls m245.term ≠ cls m271.term :=
    distinctMessages m245.term m271.term (by decide +kernel)
  have apart10 : cls m245.term ≠ cls m277.term :=
    distinctMessages m245.term m277.term (by decide +kernel)
  have apart11 : cls m245.term ≠ cls m269.term :=
    distinctMessages m245.term m269.term (by decide +kernel)
  have apart12 : cls m245.term ≠ cls m278.term :=
    distinctMessages m245.term m278.term (by decide +kernel)
  have apart13 : cls m245.term ≠ cls m270.term :=
    distinctMessages m245.term m270.term (by decide +kernel)
  have apart14 : cls m245.term ≠ cls m280.term :=
    distinctMessages m245.term m280.term (by decide +kernel)
  have apart15 : cls m245.term ≠ cls m268.term :=
    distinctMessages m245.term m268.term (by decide +kernel)
  have apart16 : cls m245.term ≠ cls m276.term :=
    distinctMessages m245.term m276.term (by decide +kernel)
  have apart17 : cls m245.term ≠ cls m265.term :=
    distinctMessages m245.term m265.term (by decide +kernel)
  have apart18 : cls m245.term ≠ cls m273.term :=
    distinctMessages m245.term m273.term (by decide +kernel)
  have apart19 : cls m245.term ≠ cls m263.term :=
    distinctMessages m245.term m263.term (by decide +kernel)
  have apart20 : cls m245.term ≠ cls m272.term :=
    distinctMessages m245.term m272.term (by decide +kernel)
  have apart21 : cls m219.term ≠ cls m22.term :=
    distinctMessages m219.term m22.term (by decide +kernel)
  have apart22 : cls m219.term ≠ cls m264.term :=
    distinctMessages m219.term m264.term (by decide +kernel)
  have apart23 : cls m219.term ≠ cls m274.term :=
    distinctMessages m219.term m274.term (by decide +kernel)
  have apart24 : cls m219.term ≠ cls m275.term :=
    distinctMessages m219.term m275.term (by decide +kernel)
  have apart25 : cls m219.term ≠ cls m266.term :=
    distinctMessages m219.term m266.term (by decide +kernel)
  have apart26 : cls m219.term ≠ cls m267.term :=
    distinctMessages m219.term m267.term (by decide +kernel)
  have apart27 : cls m219.term ≠ cls m281.term :=
    distinctMessages m219.term m281.term (by decide +kernel)
  have apart28 : cls m219.term ≠ cls m279.term :=
    distinctMessages m219.term m279.term (by decide +kernel)
  have apart29 : cls m219.term ≠ cls m271.term :=
    distinctMessages m219.term m271.term (by decide +kernel)
  have apart30 : cls m219.term ≠ cls m277.term :=
    distinctMessages m219.term m277.term (by decide +kernel)
  have apart31 : cls m219.term ≠ cls m269.term :=
    distinctMessages m219.term m269.term (by decide +kernel)
  have apart32 : cls m219.term ≠ cls m278.term :=
    distinctMessages m219.term m278.term (by decide +kernel)
  have apart33 : cls m219.term ≠ cls m270.term :=
    distinctMessages m219.term m270.term (by decide +kernel)
  have apart34 : cls m219.term ≠ cls m280.term :=
    distinctMessages m219.term m280.term (by decide +kernel)
  have apart35 : cls m219.term ≠ cls m268.term :=
    distinctMessages m219.term m268.term (by decide +kernel)
  have apart36 : cls m219.term ≠ cls m276.term :=
    distinctMessages m219.term m276.term (by decide +kernel)
  have apart37 : cls m219.term ≠ cls m265.term :=
    distinctMessages m219.term m265.term (by decide +kernel)
  have apart38 : cls m219.term ≠ cls m273.term :=
    distinctMessages m219.term m273.term (by decide +kernel)
  have apart39 : cls m219.term ≠ cls m263.term :=
    distinctMessages m219.term m263.term (by decide +kernel)
  have apart40 : cls m219.term ≠ cls m272.term :=
    distinctMessages m219.term m272.term (by decide +kernel)
  have apart41 : cls m22.term ≠ cls m264.term :=
    distinctMessages m22.term m264.term (by decide +kernel)
  have apart42 : cls m22.term ≠ cls m274.term :=
    distinctMessages m22.term m274.term (by decide +kernel)
  have apart43 : cls m22.term ≠ cls m275.term :=
    distinctMessages m22.term m275.term (by decide +kernel)
  have apart44 : cls m22.term ≠ cls m266.term :=
    distinctMessages m22.term m266.term (by decide +kernel)
  have apart45 : cls m22.term ≠ cls m267.term :=
    distinctMessages m22.term m267.term (by decide +kernel)
  have apart46 : cls m22.term ≠ cls m281.term :=
    distinctMessages m22.term m281.term (by decide +kernel)
  have apart47 : cls m22.term ≠ cls m279.term :=
    distinctMessages m22.term m279.term (by decide +kernel)
  have apart48 : cls m22.term ≠ cls m271.term :=
    distinctMessages m22.term m271.term (by decide +kernel)
  have apart49 : cls m22.term ≠ cls m277.term :=
    distinctMessages m22.term m277.term (by decide +kernel)
  have apart50 : cls m22.term ≠ cls m269.term :=
    distinctMessages m22.term m269.term (by decide +kernel)
  have apart51 : cls m22.term ≠ cls m278.term :=
    distinctMessages m22.term m278.term (by decide +kernel)
  have apart52 : cls m22.term ≠ cls m270.term :=
    distinctMessages m22.term m270.term (by decide +kernel)
  have apart53 : cls m22.term ≠ cls m280.term :=
    distinctMessages m22.term m280.term (by decide +kernel)
  have apart54 : cls m22.term ≠ cls m268.term :=
    distinctMessages m22.term m268.term (by decide +kernel)
  have apart55 : cls m22.term ≠ cls m276.term :=
    distinctMessages m22.term m276.term (by decide +kernel)
  have apart56 : cls m22.term ≠ cls m265.term :=
    distinctMessages m22.term m265.term (by decide +kernel)
  have apart57 : cls m22.term ≠ cls m273.term :=
    distinctMessages m22.term m273.term (by decide +kernel)
  have apart58 : cls m22.term ≠ cls m263.term :=
    distinctMessages m22.term m263.term (by decide +kernel)
  have apart59 : cls m22.term ≠ cls m272.term :=
    distinctMessages m22.term m272.term (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_Inequality : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.Inequality.deep := by
  intro θ _
  change (¬ (∃ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x ∧ (∃ (time_i : Rat), (observed "NotEq" [cls msg_x, cls msg_x] time_i))))
  rintro ⟨msg_x, _, time_i, h0⟩
  have rows_h0 := possibilities_NotEq h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have apart0 : cls m49.term ≠ cls m43.term :=
    distinctMessages m49.term m43.term (by decide +kernel)
  have apart1 : cls m49.term ≠ cls m25.term :=
    distinctMessages m49.term m25.term (by decide +kernel)
  have apart2 : cls m49.term ≠ cls m17.term :=
    distinctMessages m49.term m17.term (by decide +kernel)
  have apart3 : cls m49.term ≠ cls m153.term :=
    distinctMessages m49.term m153.term (by decide +kernel)
  have apart4 : cls m49.term ≠ cls m60.term :=
    distinctMessages m49.term m60.term (by decide +kernel)
  have apart5 : cls m49.term ≠ cls m34.term :=
    distinctMessages m49.term m34.term (by decide +kernel)
  have apart6 : cls m49.term ≠ cls m154.term :=
    distinctMessages m49.term m154.term (by decide +kernel)
  have apart7 : cls m49.term ≠ cls m61.term :=
    distinctMessages m49.term m61.term (by decide +kernel)
  have apart8 : cls m49.term ≠ cls m35.term :=
    distinctMessages m49.term m35.term (by decide +kernel)
  have apart9 : cls m49.term ≠ cls m155.term :=
    distinctMessages m49.term m155.term (by decide +kernel)
  have apart10 : cls m49.term ≠ cls m62.term :=
    distinctMessages m49.term m62.term (by decide +kernel)
  have apart11 : cls m43.term ≠ cls m25.term :=
    distinctMessages m43.term m25.term (by decide +kernel)
  have apart12 : cls m43.term ≠ cls m17.term :=
    distinctMessages m43.term m17.term (by decide +kernel)
  have apart13 : cls m43.term ≠ cls m153.term :=
    distinctMessages m43.term m153.term (by decide +kernel)
  have apart14 : cls m43.term ≠ cls m60.term :=
    distinctMessages m43.term m60.term (by decide +kernel)
  have apart15 : cls m43.term ≠ cls m34.term :=
    distinctMessages m43.term m34.term (by decide +kernel)
  have apart16 : cls m43.term ≠ cls m154.term :=
    distinctMessages m43.term m154.term (by decide +kernel)
  have apart17 : cls m43.term ≠ cls m61.term :=
    distinctMessages m43.term m61.term (by decide +kernel)
  have apart18 : cls m43.term ≠ cls m35.term :=
    distinctMessages m43.term m35.term (by decide +kernel)
  have apart19 : cls m43.term ≠ cls m155.term :=
    distinctMessages m43.term m155.term (by decide +kernel)
  have apart20 : cls m43.term ≠ cls m62.term :=
    distinctMessages m43.term m62.term (by decide +kernel)
  have apart21 : cls m25.term ≠ cls m17.term :=
    distinctMessages m25.term m17.term (by decide +kernel)
  have apart22 : cls m25.term ≠ cls m153.term :=
    distinctMessages m25.term m153.term (by decide +kernel)
  have apart23 : cls m25.term ≠ cls m60.term :=
    distinctMessages m25.term m60.term (by decide +kernel)
  have apart24 : cls m25.term ≠ cls m34.term :=
    distinctMessages m25.term m34.term (by decide +kernel)
  have apart25 : cls m25.term ≠ cls m154.term :=
    distinctMessages m25.term m154.term (by decide +kernel)
  have apart26 : cls m25.term ≠ cls m61.term :=
    distinctMessages m25.term m61.term (by decide +kernel)
  have apart27 : cls m25.term ≠ cls m35.term :=
    distinctMessages m25.term m35.term (by decide +kernel)
  have apart28 : cls m25.term ≠ cls m155.term :=
    distinctMessages m25.term m155.term (by decide +kernel)
  have apart29 : cls m25.term ≠ cls m62.term :=
    distinctMessages m25.term m62.term (by decide +kernel)
  have apart30 : cls m17.term ≠ cls m153.term :=
    distinctMessages m17.term m153.term (by decide +kernel)
  have apart31 : cls m17.term ≠ cls m60.term :=
    distinctMessages m17.term m60.term (by decide +kernel)
  have apart32 : cls m17.term ≠ cls m34.term :=
    distinctMessages m17.term m34.term (by decide +kernel)
  have apart33 : cls m17.term ≠ cls m154.term :=
    distinctMessages m17.term m154.term (by decide +kernel)
  have apart34 : cls m17.term ≠ cls m61.term :=
    distinctMessages m17.term m61.term (by decide +kernel)
  have apart35 : cls m17.term ≠ cls m35.term :=
    distinctMessages m17.term m35.term (by decide +kernel)
  have apart36 : cls m17.term ≠ cls m155.term :=
    distinctMessages m17.term m155.term (by decide +kernel)
  have apart37 : cls m17.term ≠ cls m62.term :=
    distinctMessages m17.term m62.term (by decide +kernel)
  have apart38 : cls m153.term ≠ cls m60.term :=
    distinctMessages m153.term m60.term (by decide +kernel)
  have apart39 : cls m153.term ≠ cls m34.term :=
    distinctMessages m153.term m34.term (by decide +kernel)
  have apart40 : cls m153.term ≠ cls m154.term :=
    distinctMessages m153.term m154.term (by decide +kernel)
  have apart41 : cls m153.term ≠ cls m61.term :=
    distinctMessages m153.term m61.term (by decide +kernel)
  have apart42 : cls m153.term ≠ cls m35.term :=
    distinctMessages m153.term m35.term (by decide +kernel)
  have apart43 : cls m153.term ≠ cls m155.term :=
    distinctMessages m153.term m155.term (by decide +kernel)
  have apart44 : cls m153.term ≠ cls m62.term :=
    distinctMessages m153.term m62.term (by decide +kernel)
  have apart45 : cls m60.term ≠ cls m34.term :=
    distinctMessages m60.term m34.term (by decide +kernel)
  have apart46 : cls m60.term ≠ cls m154.term :=
    distinctMessages m60.term m154.term (by decide +kernel)
  have apart47 : cls m60.term ≠ cls m61.term :=
    distinctMessages m60.term m61.term (by decide +kernel)
  have apart48 : cls m60.term ≠ cls m35.term :=
    distinctMessages m60.term m35.term (by decide +kernel)
  have apart49 : cls m60.term ≠ cls m155.term :=
    distinctMessages m60.term m155.term (by decide +kernel)
  have apart50 : cls m60.term ≠ cls m62.term :=
    distinctMessages m60.term m62.term (by decide +kernel)
  have apart51 : cls m34.term ≠ cls m154.term :=
    distinctMessages m34.term m154.term (by decide +kernel)
  have apart52 : cls m34.term ≠ cls m61.term :=
    distinctMessages m34.term m61.term (by decide +kernel)
  have apart53 : cls m34.term ≠ cls m35.term :=
    distinctMessages m34.term m35.term (by decide +kernel)
  have apart54 : cls m34.term ≠ cls m155.term :=
    distinctMessages m34.term m155.term (by decide +kernel)
  have apart55 : cls m34.term ≠ cls m62.term :=
    distinctMessages m34.term m62.term (by decide +kernel)
  have apart56 : cls m154.term ≠ cls m61.term :=
    distinctMessages m154.term m61.term (by decide +kernel)
  have apart57 : cls m154.term ≠ cls m35.term :=
    distinctMessages m154.term m35.term (by decide +kernel)
  have apart58 : cls m154.term ≠ cls m155.term :=
    distinctMessages m154.term m155.term (by decide +kernel)
  have apart59 : cls m154.term ≠ cls m62.term :=
    distinctMessages m154.term m62.term (by decide +kernel)
  have apart60 : cls m61.term ≠ cls m35.term :=
    distinctMessages m61.term m35.term (by decide +kernel)
  have apart61 : cls m61.term ≠ cls m155.term :=
    distinctMessages m61.term m155.term (by decide +kernel)
  have apart62 : cls m61.term ≠ cls m62.term :=
    distinctMessages m61.term m62.term (by decide +kernel)
  have apart63 : cls m35.term ≠ cls m155.term :=
    distinctMessages m35.term m155.term (by decide +kernel)
  have apart64 : cls m35.term ≠ cls m62.term :=
    distinctMessages m35.term m62.term (by decide +kernel)
  have apart65 : cls m155.term ≠ cls m62.term :=
    distinctMessages m155.term m62.term (by decide +kernel)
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
  have apart0 : cls m306.term ≠ cls m296.term :=
    distinctMessages m306.term m296.term (by decide +kernel)
  have apart1 : cls m306.term ≠ cls m324.term :=
    distinctMessages m306.term m324.term (by decide +kernel)
  have apart2 : cls m306.term ≠ cls m300.term :=
    distinctMessages m306.term m300.term (by decide +kernel)
  have apart3 : cls m306.term ≠ cls m314.term :=
    distinctMessages m306.term m314.term (by decide +kernel)
  have apart4 : cls m306.term ≠ cls m305.term :=
    distinctMessages m306.term m305.term (by decide +kernel)
  have apart5 : cls m306.term ≠ cls m317.term :=
    distinctMessages m306.term m317.term (by decide +kernel)
  have apart6 : cls m306.term ≠ cls m311.term :=
    distinctMessages m306.term m311.term (by decide +kernel)
  have apart7 : cls m306.term ≠ cls m319.term :=
    distinctMessages m306.term m319.term (by decide +kernel)
  have apart8 : cls m306.term ≠ cls m326.term :=
    distinctMessages m306.term m326.term (by decide +kernel)
  have apart9 : cls m306.term ≠ cls m291.term :=
    distinctMessages m306.term m291.term (by decide +kernel)
  have apart10 : cls m306.term ≠ cls m297.term :=
    distinctMessages m306.term m297.term (by decide +kernel)
  have apart11 : cls m306.term ≠ cls m298.term :=
    distinctMessages m306.term m298.term (by decide +kernel)
  have apart12 : cls m306.term ≠ cls m294.term :=
    distinctMessages m306.term m294.term (by decide +kernel)
  have apart13 : cls m306.term ≠ cls m316.term :=
    distinctMessages m306.term m316.term (by decide +kernel)
  have apart14 : cls m306.term ≠ cls m303.term :=
    distinctMessages m306.term m303.term (by decide +kernel)
  have apart15 : cls m306.term ≠ cls m309.term :=
    distinctMessages m306.term m309.term (by decide +kernel)
  have apart16 : cls m306.term ≠ cls m318.term :=
    distinctMessages m306.term m318.term (by decide +kernel)
  have apart17 : cls m306.term ≠ cls m322.term :=
    distinctMessages m306.term m322.term (by decide +kernel)
  have apart18 : cls m306.term ≠ cls m307.term :=
    distinctMessages m306.term m307.term (by decide +kernel)
  have apart19 : cls m306.term ≠ cls m313.term :=
    distinctMessages m306.term m313.term (by decide +kernel)
  have apart20 : cls m306.term ≠ cls m288.term :=
    distinctMessages m306.term m288.term (by decide +kernel)
  have apart21 : cls m306.term ≠ cls m289.term :=
    distinctMessages m306.term m289.term (by decide +kernel)
  have apart22 : cls m306.term ≠ cls m292.term :=
    distinctMessages m306.term m292.term (by decide +kernel)
  have apart23 : cls m306.term ≠ cls m312.term :=
    distinctMessages m306.term m312.term (by decide +kernel)
  have apart24 : cls m306.term ≠ cls m320.term :=
    distinctMessages m306.term m320.term (by decide +kernel)
  have apart25 : cls m306.term ≠ cls m286.term :=
    distinctMessages m306.term m286.term (by decide +kernel)
  have apart26 : cls m306.term ≠ cls m285.term :=
    distinctMessages m306.term m285.term (by decide +kernel)
  have apart27 : cls m296.term ≠ cls m324.term :=
    distinctMessages m296.term m324.term (by decide +kernel)
  have apart28 : cls m296.term ≠ cls m300.term :=
    distinctMessages m296.term m300.term (by decide +kernel)
  have apart29 : cls m296.term ≠ cls m314.term :=
    distinctMessages m296.term m314.term (by decide +kernel)
  have apart30 : cls m296.term ≠ cls m305.term :=
    distinctMessages m296.term m305.term (by decide +kernel)
  have apart31 : cls m296.term ≠ cls m317.term :=
    distinctMessages m296.term m317.term (by decide +kernel)
  have apart32 : cls m296.term ≠ cls m311.term :=
    distinctMessages m296.term m311.term (by decide +kernel)
  have apart33 : cls m296.term ≠ cls m319.term :=
    distinctMessages m296.term m319.term (by decide +kernel)
  have apart34 : cls m296.term ≠ cls m326.term :=
    distinctMessages m296.term m326.term (by decide +kernel)
  have apart35 : cls m296.term ≠ cls m291.term :=
    distinctMessages m296.term m291.term (by decide +kernel)
  have apart36 : cls m296.term ≠ cls m297.term :=
    distinctMessages m296.term m297.term (by decide +kernel)
  have apart37 : cls m296.term ≠ cls m298.term :=
    distinctMessages m296.term m298.term (by decide +kernel)
  have apart38 : cls m296.term ≠ cls m294.term :=
    distinctMessages m296.term m294.term (by decide +kernel)
  have apart39 : cls m296.term ≠ cls m316.term :=
    distinctMessages m296.term m316.term (by decide +kernel)
  have apart40 : cls m296.term ≠ cls m303.term :=
    distinctMessages m296.term m303.term (by decide +kernel)
  have apart41 : cls m296.term ≠ cls m309.term :=
    distinctMessages m296.term m309.term (by decide +kernel)
  have apart42 : cls m296.term ≠ cls m318.term :=
    distinctMessages m296.term m318.term (by decide +kernel)
  have apart43 : cls m296.term ≠ cls m322.term :=
    distinctMessages m296.term m322.term (by decide +kernel)
  have apart44 : cls m296.term ≠ cls m307.term :=
    distinctMessages m296.term m307.term (by decide +kernel)
  have apart45 : cls m296.term ≠ cls m313.term :=
    distinctMessages m296.term m313.term (by decide +kernel)
  have apart46 : cls m296.term ≠ cls m288.term :=
    distinctMessages m296.term m288.term (by decide +kernel)
  have apart47 : cls m296.term ≠ cls m289.term :=
    distinctMessages m296.term m289.term (by decide +kernel)
  have apart48 : cls m296.term ≠ cls m292.term :=
    distinctMessages m296.term m292.term (by decide +kernel)
  have apart49 : cls m296.term ≠ cls m312.term :=
    distinctMessages m296.term m312.term (by decide +kernel)
  have apart50 : cls m296.term ≠ cls m320.term :=
    distinctMessages m296.term m320.term (by decide +kernel)
  have apart51 : cls m296.term ≠ cls m286.term :=
    distinctMessages m296.term m286.term (by decide +kernel)
  have apart52 : cls m296.term ≠ cls m285.term :=
    distinctMessages m296.term m285.term (by decide +kernel)
  have apart53 : cls m324.term ≠ cls m300.term :=
    distinctMessages m324.term m300.term (by decide +kernel)
  have apart54 : cls m324.term ≠ cls m314.term :=
    distinctMessages m324.term m314.term (by decide +kernel)
  have apart55 : cls m324.term ≠ cls m305.term :=
    distinctMessages m324.term m305.term (by decide +kernel)
  have apart56 : cls m324.term ≠ cls m317.term :=
    distinctMessages m324.term m317.term (by decide +kernel)
  have apart57 : cls m324.term ≠ cls m311.term :=
    distinctMessages m324.term m311.term (by decide +kernel)
  have apart58 : cls m324.term ≠ cls m319.term :=
    distinctMessages m324.term m319.term (by decide +kernel)
  have apart59 : cls m324.term ≠ cls m326.term :=
    distinctMessages m324.term m326.term (by decide +kernel)
  have apart60 : cls m324.term ≠ cls m291.term :=
    distinctMessages m324.term m291.term (by decide +kernel)
  have apart61 : cls m324.term ≠ cls m297.term :=
    distinctMessages m324.term m297.term (by decide +kernel)
  have apart62 : cls m324.term ≠ cls m298.term :=
    distinctMessages m324.term m298.term (by decide +kernel)
  have apart63 : cls m324.term ≠ cls m294.term :=
    distinctMessages m324.term m294.term (by decide +kernel)
  have apart64 : cls m324.term ≠ cls m316.term :=
    distinctMessages m324.term m316.term (by decide +kernel)
  have apart65 : cls m324.term ≠ cls m303.term :=
    distinctMessages m324.term m303.term (by decide +kernel)
  have apart66 : cls m324.term ≠ cls m309.term :=
    distinctMessages m324.term m309.term (by decide +kernel)
  have apart67 : cls m324.term ≠ cls m318.term :=
    distinctMessages m324.term m318.term (by decide +kernel)
  have apart68 : cls m324.term ≠ cls m322.term :=
    distinctMessages m324.term m322.term (by decide +kernel)
  have apart69 : cls m324.term ≠ cls m307.term :=
    distinctMessages m324.term m307.term (by decide +kernel)
  have apart70 : cls m324.term ≠ cls m313.term :=
    distinctMessages m324.term m313.term (by decide +kernel)
  have apart71 : cls m324.term ≠ cls m288.term :=
    distinctMessages m324.term m288.term (by decide +kernel)
  have apart72 : cls m324.term ≠ cls m289.term :=
    distinctMessages m324.term m289.term (by decide +kernel)
  have apart73 : cls m324.term ≠ cls m292.term :=
    distinctMessages m324.term m292.term (by decide +kernel)
  have apart74 : cls m324.term ≠ cls m312.term :=
    distinctMessages m324.term m312.term (by decide +kernel)
  have apart75 : cls m324.term ≠ cls m320.term :=
    distinctMessages m324.term m320.term (by decide +kernel)
  have apart76 : cls m324.term ≠ cls m286.term :=
    distinctMessages m324.term m286.term (by decide +kernel)
  have apart77 : cls m324.term ≠ cls m285.term :=
    distinctMessages m324.term m285.term (by decide +kernel)
  have apart78 : cls m300.term ≠ cls m314.term :=
    distinctMessages m300.term m314.term (by decide +kernel)
  have apart79 : cls m300.term ≠ cls m305.term :=
    distinctMessages m300.term m305.term (by decide +kernel)
  have apart80 : cls m300.term ≠ cls m317.term :=
    distinctMessages m300.term m317.term (by decide +kernel)
  have apart81 : cls m300.term ≠ cls m311.term :=
    distinctMessages m300.term m311.term (by decide +kernel)
  have apart82 : cls m300.term ≠ cls m319.term :=
    distinctMessages m300.term m319.term (by decide +kernel)
  have apart83 : cls m300.term ≠ cls m326.term :=
    distinctMessages m300.term m326.term (by decide +kernel)
  have apart84 : cls m300.term ≠ cls m291.term :=
    distinctMessages m300.term m291.term (by decide +kernel)
  have apart85 : cls m300.term ≠ cls m297.term :=
    distinctMessages m300.term m297.term (by decide +kernel)
  have apart86 : cls m300.term ≠ cls m298.term :=
    distinctMessages m300.term m298.term (by decide +kernel)
  have apart87 : cls m300.term ≠ cls m294.term :=
    distinctMessages m300.term m294.term (by decide +kernel)
  have apart88 : cls m300.term ≠ cls m316.term :=
    distinctMessages m300.term m316.term (by decide +kernel)
  have apart89 : cls m300.term ≠ cls m303.term :=
    distinctMessages m300.term m303.term (by decide +kernel)
  have apart90 : cls m300.term ≠ cls m309.term :=
    distinctMessages m300.term m309.term (by decide +kernel)
  have apart91 : cls m300.term ≠ cls m318.term :=
    distinctMessages m300.term m318.term (by decide +kernel)
  have apart92 : cls m300.term ≠ cls m322.term :=
    distinctMessages m300.term m322.term (by decide +kernel)
  have apart93 : cls m300.term ≠ cls m307.term :=
    distinctMessages m300.term m307.term (by decide +kernel)
  have apart94 : cls m300.term ≠ cls m313.term :=
    distinctMessages m300.term m313.term (by decide +kernel)
  have apart95 : cls m300.term ≠ cls m288.term :=
    distinctMessages m300.term m288.term (by decide +kernel)
  have apart96 : cls m300.term ≠ cls m289.term :=
    distinctMessages m300.term m289.term (by decide +kernel)
  have apart97 : cls m300.term ≠ cls m292.term :=
    distinctMessages m300.term m292.term (by decide +kernel)
  have apart98 : cls m300.term ≠ cls m312.term :=
    distinctMessages m300.term m312.term (by decide +kernel)
  have apart99 : cls m300.term ≠ cls m320.term :=
    distinctMessages m300.term m320.term (by decide +kernel)
  have apart100 : cls m300.term ≠ cls m286.term :=
    distinctMessages m300.term m286.term (by decide +kernel)
  have apart101 : cls m300.term ≠ cls m285.term :=
    distinctMessages m300.term m285.term (by decide +kernel)
  have apart102 : cls m314.term ≠ cls m305.term :=
    distinctMessages m314.term m305.term (by decide +kernel)
  have apart103 : cls m314.term ≠ cls m317.term :=
    distinctMessages m314.term m317.term (by decide +kernel)
  have apart104 : cls m314.term ≠ cls m311.term :=
    distinctMessages m314.term m311.term (by decide +kernel)
  have apart105 : cls m314.term ≠ cls m319.term :=
    distinctMessages m314.term m319.term (by decide +kernel)
  have apart106 : cls m314.term ≠ cls m326.term :=
    distinctMessages m314.term m326.term (by decide +kernel)
  have apart107 : cls m314.term ≠ cls m291.term :=
    distinctMessages m314.term m291.term (by decide +kernel)
  have apart108 : cls m314.term ≠ cls m297.term :=
    distinctMessages m314.term m297.term (by decide +kernel)
  have apart109 : cls m314.term ≠ cls m298.term :=
    distinctMessages m314.term m298.term (by decide +kernel)
  have apart110 : cls m314.term ≠ cls m294.term :=
    distinctMessages m314.term m294.term (by decide +kernel)
  have apart111 : cls m314.term ≠ cls m316.term :=
    distinctMessages m314.term m316.term (by decide +kernel)
  have apart112 : cls m314.term ≠ cls m303.term :=
    distinctMessages m314.term m303.term (by decide +kernel)
  have apart113 : cls m314.term ≠ cls m309.term :=
    distinctMessages m314.term m309.term (by decide +kernel)
  have apart114 : cls m314.term ≠ cls m318.term :=
    distinctMessages m314.term m318.term (by decide +kernel)
  have apart115 : cls m314.term ≠ cls m322.term :=
    distinctMessages m314.term m322.term (by decide +kernel)
  have apart116 : cls m314.term ≠ cls m307.term :=
    distinctMessages m314.term m307.term (by decide +kernel)
  have apart117 : cls m314.term ≠ cls m313.term :=
    distinctMessages m314.term m313.term (by decide +kernel)
  have apart118 : cls m314.term ≠ cls m288.term :=
    distinctMessages m314.term m288.term (by decide +kernel)
  have apart119 : cls m314.term ≠ cls m289.term :=
    distinctMessages m314.term m289.term (by decide +kernel)
  have apart120 : cls m314.term ≠ cls m292.term :=
    distinctMessages m314.term m292.term (by decide +kernel)
  have apart121 : cls m314.term ≠ cls m312.term :=
    distinctMessages m314.term m312.term (by decide +kernel)
  have apart122 : cls m314.term ≠ cls m320.term :=
    distinctMessages m314.term m320.term (by decide +kernel)
  have apart123 : cls m314.term ≠ cls m286.term :=
    distinctMessages m314.term m286.term (by decide +kernel)
  have apart124 : cls m314.term ≠ cls m285.term :=
    distinctMessages m314.term m285.term (by decide +kernel)
  have apart125 : cls m305.term ≠ cls m317.term :=
    distinctMessages m305.term m317.term (by decide +kernel)
  have apart126 : cls m305.term ≠ cls m311.term :=
    distinctMessages m305.term m311.term (by decide +kernel)
  have apart127 : cls m305.term ≠ cls m319.term :=
    distinctMessages m305.term m319.term (by decide +kernel)
  have apart128 : cls m305.term ≠ cls m326.term :=
    distinctMessages m305.term m326.term (by decide +kernel)
  have apart129 : cls m305.term ≠ cls m291.term :=
    distinctMessages m305.term m291.term (by decide +kernel)
  have apart130 : cls m305.term ≠ cls m297.term :=
    distinctMessages m305.term m297.term (by decide +kernel)
  have apart131 : cls m305.term ≠ cls m298.term :=
    distinctMessages m305.term m298.term (by decide +kernel)
  have apart132 : cls m305.term ≠ cls m294.term :=
    distinctMessages m305.term m294.term (by decide +kernel)
  have apart133 : cls m305.term ≠ cls m316.term :=
    distinctMessages m305.term m316.term (by decide +kernel)
  have apart134 : cls m305.term ≠ cls m303.term :=
    distinctMessages m305.term m303.term (by decide +kernel)
  have apart135 : cls m305.term ≠ cls m309.term :=
    distinctMessages m305.term m309.term (by decide +kernel)
  have apart136 : cls m305.term ≠ cls m318.term :=
    distinctMessages m305.term m318.term (by decide +kernel)
  have apart137 : cls m305.term ≠ cls m322.term :=
    distinctMessages m305.term m322.term (by decide +kernel)
  have apart138 : cls m305.term ≠ cls m307.term :=
    distinctMessages m305.term m307.term (by decide +kernel)
  have apart139 : cls m305.term ≠ cls m313.term :=
    distinctMessages m305.term m313.term (by decide +kernel)
  have apart140 : cls m305.term ≠ cls m288.term :=
    distinctMessages m305.term m288.term (by decide +kernel)
  have apart141 : cls m305.term ≠ cls m289.term :=
    distinctMessages m305.term m289.term (by decide +kernel)
  have apart142 : cls m305.term ≠ cls m292.term :=
    distinctMessages m305.term m292.term (by decide +kernel)
  have apart143 : cls m305.term ≠ cls m312.term :=
    distinctMessages m305.term m312.term (by decide +kernel)
  have apart144 : cls m305.term ≠ cls m320.term :=
    distinctMessages m305.term m320.term (by decide +kernel)
  have apart145 : cls m305.term ≠ cls m286.term :=
    distinctMessages m305.term m286.term (by decide +kernel)
  have apart146 : cls m305.term ≠ cls m285.term :=
    distinctMessages m305.term m285.term (by decide +kernel)
  have apart147 : cls m317.term ≠ cls m311.term :=
    distinctMessages m317.term m311.term (by decide +kernel)
  have apart148 : cls m317.term ≠ cls m319.term :=
    distinctMessages m317.term m319.term (by decide +kernel)
  have apart149 : cls m317.term ≠ cls m326.term :=
    distinctMessages m317.term m326.term (by decide +kernel)
  have apart150 : cls m317.term ≠ cls m291.term :=
    distinctMessages m317.term m291.term (by decide +kernel)
  have apart151 : cls m317.term ≠ cls m297.term :=
    distinctMessages m317.term m297.term (by decide +kernel)
  have apart152 : cls m317.term ≠ cls m298.term :=
    distinctMessages m317.term m298.term (by decide +kernel)
  have apart153 : cls m317.term ≠ cls m294.term :=
    distinctMessages m317.term m294.term (by decide +kernel)
  have apart154 : cls m317.term ≠ cls m316.term :=
    distinctMessages m317.term m316.term (by decide +kernel)
  have apart155 : cls m317.term ≠ cls m303.term :=
    distinctMessages m317.term m303.term (by decide +kernel)
  have apart156 : cls m317.term ≠ cls m309.term :=
    distinctMessages m317.term m309.term (by decide +kernel)
  have apart157 : cls m317.term ≠ cls m318.term :=
    distinctMessages m317.term m318.term (by decide +kernel)
  have apart158 : cls m317.term ≠ cls m322.term :=
    distinctMessages m317.term m322.term (by decide +kernel)
  have apart159 : cls m317.term ≠ cls m307.term :=
    distinctMessages m317.term m307.term (by decide +kernel)
  have apart160 : cls m317.term ≠ cls m313.term :=
    distinctMessages m317.term m313.term (by decide +kernel)
  have apart161 : cls m317.term ≠ cls m288.term :=
    distinctMessages m317.term m288.term (by decide +kernel)
  have apart162 : cls m317.term ≠ cls m289.term :=
    distinctMessages m317.term m289.term (by decide +kernel)
  have apart163 : cls m317.term ≠ cls m292.term :=
    distinctMessages m317.term m292.term (by decide +kernel)
  have apart164 : cls m317.term ≠ cls m312.term :=
    distinctMessages m317.term m312.term (by decide +kernel)
  have apart165 : cls m317.term ≠ cls m320.term :=
    distinctMessages m317.term m320.term (by decide +kernel)
  have apart166 : cls m317.term ≠ cls m286.term :=
    distinctMessages m317.term m286.term (by decide +kernel)
  have apart167 : cls m317.term ≠ cls m285.term :=
    distinctMessages m317.term m285.term (by decide +kernel)
  have apart168 : cls m311.term ≠ cls m319.term :=
    distinctMessages m311.term m319.term (by decide +kernel)
  have apart169 : cls m311.term ≠ cls m326.term :=
    distinctMessages m311.term m326.term (by decide +kernel)
  have apart170 : cls m311.term ≠ cls m291.term :=
    distinctMessages m311.term m291.term (by decide +kernel)
  have apart171 : cls m311.term ≠ cls m297.term :=
    distinctMessages m311.term m297.term (by decide +kernel)
  have apart172 : cls m311.term ≠ cls m298.term :=
    distinctMessages m311.term m298.term (by decide +kernel)
  have apart173 : cls m311.term ≠ cls m294.term :=
    distinctMessages m311.term m294.term (by decide +kernel)
  have apart174 : cls m311.term ≠ cls m316.term :=
    distinctMessages m311.term m316.term (by decide +kernel)
  have apart175 : cls m311.term ≠ cls m303.term :=
    distinctMessages m311.term m303.term (by decide +kernel)
  have apart176 : cls m311.term ≠ cls m309.term :=
    distinctMessages m311.term m309.term (by decide +kernel)
  have apart177 : cls m311.term ≠ cls m318.term :=
    distinctMessages m311.term m318.term (by decide +kernel)
  have apart178 : cls m311.term ≠ cls m322.term :=
    distinctMessages m311.term m322.term (by decide +kernel)
  have apart179 : cls m311.term ≠ cls m307.term :=
    distinctMessages m311.term m307.term (by decide +kernel)
  have apart180 : cls m311.term ≠ cls m313.term :=
    distinctMessages m311.term m313.term (by decide +kernel)
  have apart181 : cls m311.term ≠ cls m288.term :=
    distinctMessages m311.term m288.term (by decide +kernel)
  have apart182 : cls m311.term ≠ cls m289.term :=
    distinctMessages m311.term m289.term (by decide +kernel)
  have apart183 : cls m311.term ≠ cls m292.term :=
    distinctMessages m311.term m292.term (by decide +kernel)
  have apart184 : cls m311.term ≠ cls m312.term :=
    distinctMessages m311.term m312.term (by decide +kernel)
  have apart185 : cls m311.term ≠ cls m320.term :=
    distinctMessages m311.term m320.term (by decide +kernel)
  have apart186 : cls m311.term ≠ cls m286.term :=
    distinctMessages m311.term m286.term (by decide +kernel)
  have apart187 : cls m311.term ≠ cls m285.term :=
    distinctMessages m311.term m285.term (by decide +kernel)
  have apart188 : cls m319.term ≠ cls m326.term :=
    distinctMessages m319.term m326.term (by decide +kernel)
  have apart189 : cls m319.term ≠ cls m291.term :=
    distinctMessages m319.term m291.term (by decide +kernel)
  have apart190 : cls m319.term ≠ cls m297.term :=
    distinctMessages m319.term m297.term (by decide +kernel)
  have apart191 : cls m319.term ≠ cls m298.term :=
    distinctMessages m319.term m298.term (by decide +kernel)
  have apart192 : cls m319.term ≠ cls m294.term :=
    distinctMessages m319.term m294.term (by decide +kernel)
  have apart193 : cls m319.term ≠ cls m316.term :=
    distinctMessages m319.term m316.term (by decide +kernel)
  have apart194 : cls m319.term ≠ cls m303.term :=
    distinctMessages m319.term m303.term (by decide +kernel)
  have apart195 : cls m319.term ≠ cls m309.term :=
    distinctMessages m319.term m309.term (by decide +kernel)
  have apart196 : cls m319.term ≠ cls m318.term :=
    distinctMessages m319.term m318.term (by decide +kernel)
  have apart197 : cls m319.term ≠ cls m322.term :=
    distinctMessages m319.term m322.term (by decide +kernel)
  have apart198 : cls m319.term ≠ cls m307.term :=
    distinctMessages m319.term m307.term (by decide +kernel)
  have apart199 : cls m319.term ≠ cls m313.term :=
    distinctMessages m319.term m313.term (by decide +kernel)
  have apart200 : cls m319.term ≠ cls m288.term :=
    distinctMessages m319.term m288.term (by decide +kernel)
  have apart201 : cls m319.term ≠ cls m289.term :=
    distinctMessages m319.term m289.term (by decide +kernel)
  have apart202 : cls m319.term ≠ cls m292.term :=
    distinctMessages m319.term m292.term (by decide +kernel)
  have apart203 : cls m319.term ≠ cls m312.term :=
    distinctMessages m319.term m312.term (by decide +kernel)
  have apart204 : cls m319.term ≠ cls m320.term :=
    distinctMessages m319.term m320.term (by decide +kernel)
  have apart205 : cls m319.term ≠ cls m286.term :=
    distinctMessages m319.term m286.term (by decide +kernel)
  have apart206 : cls m319.term ≠ cls m285.term :=
    distinctMessages m319.term m285.term (by decide +kernel)
  have apart207 : cls m326.term ≠ cls m291.term :=
    distinctMessages m326.term m291.term (by decide +kernel)
  have apart208 : cls m326.term ≠ cls m297.term :=
    distinctMessages m326.term m297.term (by decide +kernel)
  have apart209 : cls m326.term ≠ cls m298.term :=
    distinctMessages m326.term m298.term (by decide +kernel)
  have apart210 : cls m326.term ≠ cls m294.term :=
    distinctMessages m326.term m294.term (by decide +kernel)
  have apart211 : cls m326.term ≠ cls m316.term :=
    distinctMessages m326.term m316.term (by decide +kernel)
  have apart212 : cls m326.term ≠ cls m303.term :=
    distinctMessages m326.term m303.term (by decide +kernel)
  have apart213 : cls m326.term ≠ cls m309.term :=
    distinctMessages m326.term m309.term (by decide +kernel)
  have apart214 : cls m326.term ≠ cls m318.term :=
    distinctMessages m326.term m318.term (by decide +kernel)
  have apart215 : cls m326.term ≠ cls m322.term :=
    distinctMessages m326.term m322.term (by decide +kernel)
  have apart216 : cls m326.term ≠ cls m307.term :=
    distinctMessages m326.term m307.term (by decide +kernel)
  have apart217 : cls m326.term ≠ cls m313.term :=
    distinctMessages m326.term m313.term (by decide +kernel)
  have apart218 : cls m326.term ≠ cls m288.term :=
    distinctMessages m326.term m288.term (by decide +kernel)
  have apart219 : cls m326.term ≠ cls m289.term :=
    distinctMessages m326.term m289.term (by decide +kernel)
  have apart220 : cls m326.term ≠ cls m292.term :=
    distinctMessages m326.term m292.term (by decide +kernel)
  have apart221 : cls m326.term ≠ cls m312.term :=
    distinctMessages m326.term m312.term (by decide +kernel)
  have apart222 : cls m326.term ≠ cls m320.term :=
    distinctMessages m326.term m320.term (by decide +kernel)
  have apart223 : cls m326.term ≠ cls m286.term :=
    distinctMessages m326.term m286.term (by decide +kernel)
  have apart224 : cls m326.term ≠ cls m285.term :=
    distinctMessages m326.term m285.term (by decide +kernel)
  have apart225 : cls m291.term ≠ cls m297.term :=
    distinctMessages m291.term m297.term (by decide +kernel)
  have apart226 : cls m291.term ≠ cls m298.term :=
    distinctMessages m291.term m298.term (by decide +kernel)
  have apart227 : cls m291.term ≠ cls m294.term :=
    distinctMessages m291.term m294.term (by decide +kernel)
  have apart228 : cls m291.term ≠ cls m316.term :=
    distinctMessages m291.term m316.term (by decide +kernel)
  have apart229 : cls m291.term ≠ cls m303.term :=
    distinctMessages m291.term m303.term (by decide +kernel)
  have apart230 : cls m291.term ≠ cls m309.term :=
    distinctMessages m291.term m309.term (by decide +kernel)
  have apart231 : cls m291.term ≠ cls m318.term :=
    distinctMessages m291.term m318.term (by decide +kernel)
  have apart232 : cls m291.term ≠ cls m322.term :=
    distinctMessages m291.term m322.term (by decide +kernel)
  have apart233 : cls m291.term ≠ cls m307.term :=
    distinctMessages m291.term m307.term (by decide +kernel)
  have apart234 : cls m291.term ≠ cls m313.term :=
    distinctMessages m291.term m313.term (by decide +kernel)
  have apart235 : cls m291.term ≠ cls m288.term :=
    distinctMessages m291.term m288.term (by decide +kernel)
  have apart236 : cls m291.term ≠ cls m289.term :=
    distinctMessages m291.term m289.term (by decide +kernel)
  have apart237 : cls m291.term ≠ cls m292.term :=
    distinctMessages m291.term m292.term (by decide +kernel)
  have apart238 : cls m291.term ≠ cls m312.term :=
    distinctMessages m291.term m312.term (by decide +kernel)
  have apart239 : cls m291.term ≠ cls m320.term :=
    distinctMessages m291.term m320.term (by decide +kernel)
  have apart240 : cls m291.term ≠ cls m286.term :=
    distinctMessages m291.term m286.term (by decide +kernel)
  have apart241 : cls m291.term ≠ cls m285.term :=
    distinctMessages m291.term m285.term (by decide +kernel)
  have apart242 : cls m297.term ≠ cls m298.term :=
    distinctMessages m297.term m298.term (by decide +kernel)
  have apart243 : cls m297.term ≠ cls m294.term :=
    distinctMessages m297.term m294.term (by decide +kernel)
  have apart244 : cls m297.term ≠ cls m316.term :=
    distinctMessages m297.term m316.term (by decide +kernel)
  have apart245 : cls m297.term ≠ cls m303.term :=
    distinctMessages m297.term m303.term (by decide +kernel)
  have apart246 : cls m297.term ≠ cls m309.term :=
    distinctMessages m297.term m309.term (by decide +kernel)
  have apart247 : cls m297.term ≠ cls m318.term :=
    distinctMessages m297.term m318.term (by decide +kernel)
  have apart248 : cls m297.term ≠ cls m322.term :=
    distinctMessages m297.term m322.term (by decide +kernel)
  have apart249 : cls m297.term ≠ cls m307.term :=
    distinctMessages m297.term m307.term (by decide +kernel)
  have apart250 : cls m297.term ≠ cls m313.term :=
    distinctMessages m297.term m313.term (by decide +kernel)
  have apart251 : cls m297.term ≠ cls m288.term :=
    distinctMessages m297.term m288.term (by decide +kernel)
  have apart252 : cls m297.term ≠ cls m289.term :=
    distinctMessages m297.term m289.term (by decide +kernel)
  have apart253 : cls m297.term ≠ cls m292.term :=
    distinctMessages m297.term m292.term (by decide +kernel)
  have apart254 : cls m297.term ≠ cls m312.term :=
    distinctMessages m297.term m312.term (by decide +kernel)
  have apart255 : cls m297.term ≠ cls m320.term :=
    distinctMessages m297.term m320.term (by decide +kernel)
  have apart256 : cls m297.term ≠ cls m286.term :=
    distinctMessages m297.term m286.term (by decide +kernel)
  have apart257 : cls m297.term ≠ cls m285.term :=
    distinctMessages m297.term m285.term (by decide +kernel)
  have apart258 : cls m298.term ≠ cls m294.term :=
    distinctMessages m298.term m294.term (by decide +kernel)
  have apart259 : cls m298.term ≠ cls m316.term :=
    distinctMessages m298.term m316.term (by decide +kernel)
  have apart260 : cls m298.term ≠ cls m303.term :=
    distinctMessages m298.term m303.term (by decide +kernel)
  have apart261 : cls m298.term ≠ cls m309.term :=
    distinctMessages m298.term m309.term (by decide +kernel)
  have apart262 : cls m298.term ≠ cls m318.term :=
    distinctMessages m298.term m318.term (by decide +kernel)
  have apart263 : cls m298.term ≠ cls m322.term :=
    distinctMessages m298.term m322.term (by decide +kernel)
  have apart264 : cls m298.term ≠ cls m307.term :=
    distinctMessages m298.term m307.term (by decide +kernel)
  have apart265 : cls m298.term ≠ cls m313.term :=
    distinctMessages m298.term m313.term (by decide +kernel)
  have apart266 : cls m298.term ≠ cls m288.term :=
    distinctMessages m298.term m288.term (by decide +kernel)
  have apart267 : cls m298.term ≠ cls m289.term :=
    distinctMessages m298.term m289.term (by decide +kernel)
  have apart268 : cls m298.term ≠ cls m292.term :=
    distinctMessages m298.term m292.term (by decide +kernel)
  have apart269 : cls m298.term ≠ cls m312.term :=
    distinctMessages m298.term m312.term (by decide +kernel)
  have apart270 : cls m298.term ≠ cls m320.term :=
    distinctMessages m298.term m320.term (by decide +kernel)
  have apart271 : cls m298.term ≠ cls m286.term :=
    distinctMessages m298.term m286.term (by decide +kernel)
  have apart272 : cls m298.term ≠ cls m285.term :=
    distinctMessages m298.term m285.term (by decide +kernel)
  have apart273 : cls m294.term ≠ cls m316.term :=
    distinctMessages m294.term m316.term (by decide +kernel)
  have apart274 : cls m294.term ≠ cls m303.term :=
    distinctMessages m294.term m303.term (by decide +kernel)
  have apart275 : cls m294.term ≠ cls m309.term :=
    distinctMessages m294.term m309.term (by decide +kernel)
  have apart276 : cls m294.term ≠ cls m318.term :=
    distinctMessages m294.term m318.term (by decide +kernel)
  have apart277 : cls m294.term ≠ cls m322.term :=
    distinctMessages m294.term m322.term (by decide +kernel)
  have apart278 : cls m294.term ≠ cls m307.term :=
    distinctMessages m294.term m307.term (by decide +kernel)
  have apart279 : cls m294.term ≠ cls m313.term :=
    distinctMessages m294.term m313.term (by decide +kernel)
  have apart280 : cls m294.term ≠ cls m288.term :=
    distinctMessages m294.term m288.term (by decide +kernel)
  have apart281 : cls m294.term ≠ cls m289.term :=
    distinctMessages m294.term m289.term (by decide +kernel)
  have apart282 : cls m294.term ≠ cls m292.term :=
    distinctMessages m294.term m292.term (by decide +kernel)
  have apart283 : cls m294.term ≠ cls m312.term :=
    distinctMessages m294.term m312.term (by decide +kernel)
  have apart284 : cls m294.term ≠ cls m320.term :=
    distinctMessages m294.term m320.term (by decide +kernel)
  have apart285 : cls m294.term ≠ cls m286.term :=
    distinctMessages m294.term m286.term (by decide +kernel)
  have apart286 : cls m294.term ≠ cls m285.term :=
    distinctMessages m294.term m285.term (by decide +kernel)
  have apart287 : cls m316.term ≠ cls m303.term :=
    distinctMessages m316.term m303.term (by decide +kernel)
  have apart288 : cls m316.term ≠ cls m309.term :=
    distinctMessages m316.term m309.term (by decide +kernel)
  have apart289 : cls m316.term ≠ cls m318.term :=
    distinctMessages m316.term m318.term (by decide +kernel)
  have apart290 : cls m316.term ≠ cls m322.term :=
    distinctMessages m316.term m322.term (by decide +kernel)
  have apart291 : cls m316.term ≠ cls m307.term :=
    distinctMessages m316.term m307.term (by decide +kernel)
  have apart292 : cls m316.term ≠ cls m313.term :=
    distinctMessages m316.term m313.term (by decide +kernel)
  have apart293 : cls m316.term ≠ cls m288.term :=
    distinctMessages m316.term m288.term (by decide +kernel)
  have apart294 : cls m316.term ≠ cls m289.term :=
    distinctMessages m316.term m289.term (by decide +kernel)
  have apart295 : cls m316.term ≠ cls m292.term :=
    distinctMessages m316.term m292.term (by decide +kernel)
  have apart296 : cls m316.term ≠ cls m312.term :=
    distinctMessages m316.term m312.term (by decide +kernel)
  have apart297 : cls m316.term ≠ cls m320.term :=
    distinctMessages m316.term m320.term (by decide +kernel)
  have apart298 : cls m316.term ≠ cls m286.term :=
    distinctMessages m316.term m286.term (by decide +kernel)
  have apart299 : cls m316.term ≠ cls m285.term :=
    distinctMessages m316.term m285.term (by decide +kernel)
  have apart300 : cls m303.term ≠ cls m309.term :=
    distinctMessages m303.term m309.term (by decide +kernel)
  have apart301 : cls m303.term ≠ cls m318.term :=
    distinctMessages m303.term m318.term (by decide +kernel)
  have apart302 : cls m303.term ≠ cls m322.term :=
    distinctMessages m303.term m322.term (by decide +kernel)
  have apart303 : cls m303.term ≠ cls m307.term :=
    distinctMessages m303.term m307.term (by decide +kernel)
  have apart304 : cls m303.term ≠ cls m313.term :=
    distinctMessages m303.term m313.term (by decide +kernel)
  have apart305 : cls m303.term ≠ cls m288.term :=
    distinctMessages m303.term m288.term (by decide +kernel)
  have apart306 : cls m303.term ≠ cls m289.term :=
    distinctMessages m303.term m289.term (by decide +kernel)
  have apart307 : cls m303.term ≠ cls m292.term :=
    distinctMessages m303.term m292.term (by decide +kernel)
  have apart308 : cls m303.term ≠ cls m312.term :=
    distinctMessages m303.term m312.term (by decide +kernel)
  have apart309 : cls m303.term ≠ cls m320.term :=
    distinctMessages m303.term m320.term (by decide +kernel)
  have apart310 : cls m303.term ≠ cls m286.term :=
    distinctMessages m303.term m286.term (by decide +kernel)
  have apart311 : cls m303.term ≠ cls m285.term :=
    distinctMessages m303.term m285.term (by decide +kernel)
  have apart312 : cls m309.term ≠ cls m318.term :=
    distinctMessages m309.term m318.term (by decide +kernel)
  have apart313 : cls m309.term ≠ cls m322.term :=
    distinctMessages m309.term m322.term (by decide +kernel)
  have apart314 : cls m309.term ≠ cls m307.term :=
    distinctMessages m309.term m307.term (by decide +kernel)
  have apart315 : cls m309.term ≠ cls m313.term :=
    distinctMessages m309.term m313.term (by decide +kernel)
  have apart316 : cls m309.term ≠ cls m288.term :=
    distinctMessages m309.term m288.term (by decide +kernel)
  have apart317 : cls m309.term ≠ cls m289.term :=
    distinctMessages m309.term m289.term (by decide +kernel)
  have apart318 : cls m309.term ≠ cls m292.term :=
    distinctMessages m309.term m292.term (by decide +kernel)
  have apart319 : cls m309.term ≠ cls m312.term :=
    distinctMessages m309.term m312.term (by decide +kernel)
  have apart320 : cls m309.term ≠ cls m320.term :=
    distinctMessages m309.term m320.term (by decide +kernel)
  have apart321 : cls m309.term ≠ cls m286.term :=
    distinctMessages m309.term m286.term (by decide +kernel)
  have apart322 : cls m309.term ≠ cls m285.term :=
    distinctMessages m309.term m285.term (by decide +kernel)
  have apart323 : cls m318.term ≠ cls m322.term :=
    distinctMessages m318.term m322.term (by decide +kernel)
  have apart324 : cls m318.term ≠ cls m307.term :=
    distinctMessages m318.term m307.term (by decide +kernel)
  have apart325 : cls m318.term ≠ cls m313.term :=
    distinctMessages m318.term m313.term (by decide +kernel)
  have apart326 : cls m318.term ≠ cls m288.term :=
    distinctMessages m318.term m288.term (by decide +kernel)
  have apart327 : cls m318.term ≠ cls m289.term :=
    distinctMessages m318.term m289.term (by decide +kernel)
  have apart328 : cls m318.term ≠ cls m292.term :=
    distinctMessages m318.term m292.term (by decide +kernel)
  have apart329 : cls m318.term ≠ cls m312.term :=
    distinctMessages m318.term m312.term (by decide +kernel)
  have apart330 : cls m318.term ≠ cls m320.term :=
    distinctMessages m318.term m320.term (by decide +kernel)
  have apart331 : cls m318.term ≠ cls m286.term :=
    distinctMessages m318.term m286.term (by decide +kernel)
  have apart332 : cls m318.term ≠ cls m285.term :=
    distinctMessages m318.term m285.term (by decide +kernel)
  have apart333 : cls m322.term ≠ cls m307.term :=
    distinctMessages m322.term m307.term (by decide +kernel)
  have apart334 : cls m322.term ≠ cls m313.term :=
    distinctMessages m322.term m313.term (by decide +kernel)
  have apart335 : cls m322.term ≠ cls m288.term :=
    distinctMessages m322.term m288.term (by decide +kernel)
  have apart336 : cls m322.term ≠ cls m289.term :=
    distinctMessages m322.term m289.term (by decide +kernel)
  have apart337 : cls m322.term ≠ cls m292.term :=
    distinctMessages m322.term m292.term (by decide +kernel)
  have apart338 : cls m322.term ≠ cls m312.term :=
    distinctMessages m322.term m312.term (by decide +kernel)
  have apart339 : cls m322.term ≠ cls m320.term :=
    distinctMessages m322.term m320.term (by decide +kernel)
  have apart340 : cls m322.term ≠ cls m286.term :=
    distinctMessages m322.term m286.term (by decide +kernel)
  have apart341 : cls m322.term ≠ cls m285.term :=
    distinctMessages m322.term m285.term (by decide +kernel)
  have apart342 : cls m307.term ≠ cls m313.term :=
    distinctMessages m307.term m313.term (by decide +kernel)
  have apart343 : cls m307.term ≠ cls m288.term :=
    distinctMessages m307.term m288.term (by decide +kernel)
  have apart344 : cls m307.term ≠ cls m289.term :=
    distinctMessages m307.term m289.term (by decide +kernel)
  have apart345 : cls m307.term ≠ cls m292.term :=
    distinctMessages m307.term m292.term (by decide +kernel)
  have apart346 : cls m307.term ≠ cls m312.term :=
    distinctMessages m307.term m312.term (by decide +kernel)
  have apart347 : cls m307.term ≠ cls m320.term :=
    distinctMessages m307.term m320.term (by decide +kernel)
  have apart348 : cls m307.term ≠ cls m286.term :=
    distinctMessages m307.term m286.term (by decide +kernel)
  have apart349 : cls m307.term ≠ cls m285.term :=
    distinctMessages m307.term m285.term (by decide +kernel)
  have apart350 : cls m313.term ≠ cls m288.term :=
    distinctMessages m313.term m288.term (by decide +kernel)
  have apart351 : cls m313.term ≠ cls m289.term :=
    distinctMessages m313.term m289.term (by decide +kernel)
  have apart352 : cls m313.term ≠ cls m292.term :=
    distinctMessages m313.term m292.term (by decide +kernel)
  have apart353 : cls m313.term ≠ cls m312.term :=
    distinctMessages m313.term m312.term (by decide +kernel)
  have apart354 : cls m313.term ≠ cls m320.term :=
    distinctMessages m313.term m320.term (by decide +kernel)
  have apart355 : cls m313.term ≠ cls m286.term :=
    distinctMessages m313.term m286.term (by decide +kernel)
  have apart356 : cls m313.term ≠ cls m285.term :=
    distinctMessages m313.term m285.term (by decide +kernel)
  have apart357 : cls m288.term ≠ cls m289.term :=
    distinctMessages m288.term m289.term (by decide +kernel)
  have apart358 : cls m288.term ≠ cls m292.term :=
    distinctMessages m288.term m292.term (by decide +kernel)
  have apart359 : cls m288.term ≠ cls m312.term :=
    distinctMessages m288.term m312.term (by decide +kernel)
  have apart360 : cls m288.term ≠ cls m320.term :=
    distinctMessages m288.term m320.term (by decide +kernel)
  have apart361 : cls m288.term ≠ cls m286.term :=
    distinctMessages m288.term m286.term (by decide +kernel)
  have apart362 : cls m288.term ≠ cls m285.term :=
    distinctMessages m288.term m285.term (by decide +kernel)
  have apart363 : cls m289.term ≠ cls m292.term :=
    distinctMessages m289.term m292.term (by decide +kernel)
  have apart364 : cls m289.term ≠ cls m312.term :=
    distinctMessages m289.term m312.term (by decide +kernel)
  have apart365 : cls m289.term ≠ cls m320.term :=
    distinctMessages m289.term m320.term (by decide +kernel)
  have apart366 : cls m289.term ≠ cls m286.term :=
    distinctMessages m289.term m286.term (by decide +kernel)
  have apart367 : cls m289.term ≠ cls m285.term :=
    distinctMessages m289.term m285.term (by decide +kernel)
  have apart368 : cls m292.term ≠ cls m312.term :=
    distinctMessages m292.term m312.term (by decide +kernel)
  have apart369 : cls m292.term ≠ cls m320.term :=
    distinctMessages m292.term m320.term (by decide +kernel)
  have apart370 : cls m292.term ≠ cls m286.term :=
    distinctMessages m292.term m286.term (by decide +kernel)
  have apart371 : cls m292.term ≠ cls m285.term :=
    distinctMessages m292.term m285.term (by decide +kernel)
  have apart372 : cls m312.term ≠ cls m320.term :=
    distinctMessages m312.term m320.term (by decide +kernel)
  have apart373 : cls m312.term ≠ cls m286.term :=
    distinctMessages m312.term m286.term (by decide +kernel)
  have apart374 : cls m312.term ≠ cls m285.term :=
    distinctMessages m312.term m285.term (by decide +kernel)
  have apart375 : cls m320.term ≠ cls m286.term :=
    distinctMessages m320.term m286.term (by decide +kernel)
  have apart376 : cls m320.term ≠ cls m285.term :=
    distinctMessages m320.term m285.term (by decide +kernel)
  have apart377 : cls m286.term ≠ cls m285.term :=
    distinctMessages m286.term m285.term (by decide +kernel)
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
  have apart0 : cls m283.term ≠ cls m284.term :=
    distinctMessages m283.term m284.term (by decide +kernel)
  have apart1 : cls m283.term ≠ cls m282.term :=
    distinctMessages m283.term m282.term (by decide +kernel)
  have apart2 : cls m284.term ≠ cls m282.term :=
    distinctMessages m284.term m282.term (by decide +kernel)
  have apart3 : cls m2.term ≠ cls m58.term :=
    distinctMessages m2.term m58.term (by decide +kernel)
  have apart4 : cls m2.term ≠ cls m17.term :=
    distinctMessages m2.term m17.term (by decide +kernel)
  have apart5 : cls m2.term ≠ cls m153.term :=
    distinctMessages m2.term m153.term (by decide +kernel)
  have apart6 : cls m2.term ≠ cls m60.term :=
    distinctMessages m2.term m60.term (by decide +kernel)
  have apart7 : cls m2.term ≠ cls m34.term :=
    distinctMessages m2.term m34.term (by decide +kernel)
  have apart8 : cls m2.term ≠ cls m154.term :=
    distinctMessages m2.term m154.term (by decide +kernel)
  have apart9 : cls m2.term ≠ cls m61.term :=
    distinctMessages m2.term m61.term (by decide +kernel)
  have apart10 : cls m2.term ≠ cls m35.term :=
    distinctMessages m2.term m35.term (by decide +kernel)
  have apart11 : cls m2.term ≠ cls m155.term :=
    distinctMessages m2.term m155.term (by decide +kernel)
  have apart12 : cls m2.term ≠ cls m62.term :=
    distinctMessages m2.term m62.term (by decide +kernel)
  have apart13 : cls m2.term ≠ cls m4.term :=
    distinctMessages m2.term m4.term (by decide +kernel)
  have apart14 : cls m58.term ≠ cls m17.term :=
    distinctMessages m58.term m17.term (by decide +kernel)
  have apart15 : cls m58.term ≠ cls m153.term :=
    distinctMessages m58.term m153.term (by decide +kernel)
  have apart16 : cls m58.term ≠ cls m60.term :=
    distinctMessages m58.term m60.term (by decide +kernel)
  have apart17 : cls m58.term ≠ cls m34.term :=
    distinctMessages m58.term m34.term (by decide +kernel)
  have apart18 : cls m58.term ≠ cls m154.term :=
    distinctMessages m58.term m154.term (by decide +kernel)
  have apart19 : cls m58.term ≠ cls m61.term :=
    distinctMessages m58.term m61.term (by decide +kernel)
  have apart20 : cls m58.term ≠ cls m35.term :=
    distinctMessages m58.term m35.term (by decide +kernel)
  have apart21 : cls m58.term ≠ cls m155.term :=
    distinctMessages m58.term m155.term (by decide +kernel)
  have apart22 : cls m58.term ≠ cls m62.term :=
    distinctMessages m58.term m62.term (by decide +kernel)
  have apart23 : cls m58.term ≠ cls m4.term :=
    distinctMessages m58.term m4.term (by decide +kernel)
  have apart24 : cls m17.term ≠ cls m153.term :=
    distinctMessages m17.term m153.term (by decide +kernel)
  have apart25 : cls m17.term ≠ cls m60.term :=
    distinctMessages m17.term m60.term (by decide +kernel)
  have apart26 : cls m17.term ≠ cls m34.term :=
    distinctMessages m17.term m34.term (by decide +kernel)
  have apart27 : cls m17.term ≠ cls m154.term :=
    distinctMessages m17.term m154.term (by decide +kernel)
  have apart28 : cls m17.term ≠ cls m61.term :=
    distinctMessages m17.term m61.term (by decide +kernel)
  have apart29 : cls m17.term ≠ cls m35.term :=
    distinctMessages m17.term m35.term (by decide +kernel)
  have apart30 : cls m17.term ≠ cls m155.term :=
    distinctMessages m17.term m155.term (by decide +kernel)
  have apart31 : cls m17.term ≠ cls m62.term :=
    distinctMessages m17.term m62.term (by decide +kernel)
  have apart32 : cls m17.term ≠ cls m4.term :=
    distinctMessages m17.term m4.term (by decide +kernel)
  have apart33 : cls m153.term ≠ cls m60.term :=
    distinctMessages m153.term m60.term (by decide +kernel)
  have apart34 : cls m153.term ≠ cls m34.term :=
    distinctMessages m153.term m34.term (by decide +kernel)
  have apart35 : cls m153.term ≠ cls m154.term :=
    distinctMessages m153.term m154.term (by decide +kernel)
  have apart36 : cls m153.term ≠ cls m61.term :=
    distinctMessages m153.term m61.term (by decide +kernel)
  have apart37 : cls m153.term ≠ cls m35.term :=
    distinctMessages m153.term m35.term (by decide +kernel)
  have apart38 : cls m153.term ≠ cls m155.term :=
    distinctMessages m153.term m155.term (by decide +kernel)
  have apart39 : cls m153.term ≠ cls m62.term :=
    distinctMessages m153.term m62.term (by decide +kernel)
  have apart40 : cls m153.term ≠ cls m4.term :=
    distinctMessages m153.term m4.term (by decide +kernel)
  have apart41 : cls m60.term ≠ cls m34.term :=
    distinctMessages m60.term m34.term (by decide +kernel)
  have apart42 : cls m60.term ≠ cls m154.term :=
    distinctMessages m60.term m154.term (by decide +kernel)
  have apart43 : cls m60.term ≠ cls m61.term :=
    distinctMessages m60.term m61.term (by decide +kernel)
  have apart44 : cls m60.term ≠ cls m35.term :=
    distinctMessages m60.term m35.term (by decide +kernel)
  have apart45 : cls m60.term ≠ cls m155.term :=
    distinctMessages m60.term m155.term (by decide +kernel)
  have apart46 : cls m60.term ≠ cls m62.term :=
    distinctMessages m60.term m62.term (by decide +kernel)
  have apart47 : cls m60.term ≠ cls m4.term :=
    distinctMessages m60.term m4.term (by decide +kernel)
  have apart48 : cls m34.term ≠ cls m154.term :=
    distinctMessages m34.term m154.term (by decide +kernel)
  have apart49 : cls m34.term ≠ cls m61.term :=
    distinctMessages m34.term m61.term (by decide +kernel)
  have apart50 : cls m34.term ≠ cls m35.term :=
    distinctMessages m34.term m35.term (by decide +kernel)
  have apart51 : cls m34.term ≠ cls m155.term :=
    distinctMessages m34.term m155.term (by decide +kernel)
  have apart52 : cls m34.term ≠ cls m62.term :=
    distinctMessages m34.term m62.term (by decide +kernel)
  have apart53 : cls m34.term ≠ cls m4.term :=
    distinctMessages m34.term m4.term (by decide +kernel)
  have apart54 : cls m154.term ≠ cls m61.term :=
    distinctMessages m154.term m61.term (by decide +kernel)
  have apart55 : cls m154.term ≠ cls m35.term :=
    distinctMessages m154.term m35.term (by decide +kernel)
  have apart56 : cls m154.term ≠ cls m155.term :=
    distinctMessages m154.term m155.term (by decide +kernel)
  have apart57 : cls m154.term ≠ cls m62.term :=
    distinctMessages m154.term m62.term (by decide +kernel)
  have apart58 : cls m154.term ≠ cls m4.term :=
    distinctMessages m154.term m4.term (by decide +kernel)
  have apart59 : cls m61.term ≠ cls m35.term :=
    distinctMessages m61.term m35.term (by decide +kernel)
  have apart60 : cls m61.term ≠ cls m155.term :=
    distinctMessages m61.term m155.term (by decide +kernel)
  have apart61 : cls m61.term ≠ cls m62.term :=
    distinctMessages m61.term m62.term (by decide +kernel)
  have apart62 : cls m61.term ≠ cls m4.term :=
    distinctMessages m61.term m4.term (by decide +kernel)
  have apart63 : cls m35.term ≠ cls m155.term :=
    distinctMessages m35.term m155.term (by decide +kernel)
  have apart64 : cls m35.term ≠ cls m62.term :=
    distinctMessages m35.term m62.term (by decide +kernel)
  have apart65 : cls m35.term ≠ cls m4.term :=
    distinctMessages m35.term m4.term (by decide +kernel)
  have apart66 : cls m155.term ≠ cls m62.term :=
    distinctMessages m155.term m62.term (by decide +kernel)
  have apart67 : cls m155.term ≠ cls m4.term :=
    distinctMessages m155.term m4.term (by decide +kernel)
  have apart68 : cls m62.term ≠ cls m4.term :=
    distinctMessages m62.term m4.term (by decide +kernel)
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
  have apart0 : cls m147.term ≠ cls m149.term :=
    distinctMessages m147.term m149.term (by decide +kernel)
  have apart1 : cls m147.term ≠ cls m151.term :=
    distinctMessages m147.term m151.term (by decide +kernel)
  have apart2 : cls m147.term ≠ cls m7.term :=
    distinctMessages m147.term m7.term (by decide +kernel)
  have apart3 : cls m147.term ≠ cls m9.term :=
    distinctMessages m147.term m9.term (by decide +kernel)
  have apart4 : cls m147.term ≠ cls m54.term :=
    distinctMessages m147.term m54.term (by decide +kernel)
  have apart5 : cls m147.term ≠ cls m56.term :=
    distinctMessages m147.term m56.term (by decide +kernel)
  have apart6 : cls m147.term ≠ cls m52.term :=
    distinctMessages m147.term m52.term (by decide +kernel)
  have apart7 : cls m147.term ≠ cls m38.term :=
    distinctMessages m147.term m38.term (by decide +kernel)
  have apart8 : cls m147.term ≠ cls m44.term :=
    distinctMessages m147.term m44.term (by decide +kernel)
  have apart9 : cls m147.term ≠ cls m50.term :=
    distinctMessages m147.term m50.term (by decide +kernel)
  have apart10 : cls m149.term ≠ cls m151.term :=
    distinctMessages m149.term m151.term (by decide +kernel)
  have apart11 : cls m149.term ≠ cls m7.term :=
    distinctMessages m149.term m7.term (by decide +kernel)
  have apart12 : cls m149.term ≠ cls m9.term :=
    distinctMessages m149.term m9.term (by decide +kernel)
  have apart13 : cls m149.term ≠ cls m54.term :=
    distinctMessages m149.term m54.term (by decide +kernel)
  have apart14 : cls m149.term ≠ cls m56.term :=
    distinctMessages m149.term m56.term (by decide +kernel)
  have apart15 : cls m149.term ≠ cls m52.term :=
    distinctMessages m149.term m52.term (by decide +kernel)
  have apart16 : cls m149.term ≠ cls m38.term :=
    distinctMessages m149.term m38.term (by decide +kernel)
  have apart17 : cls m149.term ≠ cls m44.term :=
    distinctMessages m149.term m44.term (by decide +kernel)
  have apart18 : cls m149.term ≠ cls m50.term :=
    distinctMessages m149.term m50.term (by decide +kernel)
  have apart19 : cls m151.term ≠ cls m7.term :=
    distinctMessages m151.term m7.term (by decide +kernel)
  have apart20 : cls m151.term ≠ cls m9.term :=
    distinctMessages m151.term m9.term (by decide +kernel)
  have apart21 : cls m151.term ≠ cls m54.term :=
    distinctMessages m151.term m54.term (by decide +kernel)
  have apart22 : cls m151.term ≠ cls m56.term :=
    distinctMessages m151.term m56.term (by decide +kernel)
  have apart23 : cls m151.term ≠ cls m52.term :=
    distinctMessages m151.term m52.term (by decide +kernel)
  have apart24 : cls m151.term ≠ cls m38.term :=
    distinctMessages m151.term m38.term (by decide +kernel)
  have apart25 : cls m151.term ≠ cls m44.term :=
    distinctMessages m151.term m44.term (by decide +kernel)
  have apart26 : cls m151.term ≠ cls m50.term :=
    distinctMessages m151.term m50.term (by decide +kernel)
  have apart27 : cls m7.term ≠ cls m9.term :=
    distinctMessages m7.term m9.term (by decide +kernel)
  have apart28 : cls m7.term ≠ cls m54.term :=
    distinctMessages m7.term m54.term (by decide +kernel)
  have apart29 : cls m7.term ≠ cls m56.term :=
    distinctMessages m7.term m56.term (by decide +kernel)
  have apart30 : cls m7.term ≠ cls m52.term :=
    distinctMessages m7.term m52.term (by decide +kernel)
  have apart31 : cls m7.term ≠ cls m38.term :=
    distinctMessages m7.term m38.term (by decide +kernel)
  have apart32 : cls m7.term ≠ cls m44.term :=
    distinctMessages m7.term m44.term (by decide +kernel)
  have apart33 : cls m7.term ≠ cls m50.term :=
    distinctMessages m7.term m50.term (by decide +kernel)
  have apart34 : cls m9.term ≠ cls m54.term :=
    distinctMessages m9.term m54.term (by decide +kernel)
  have apart35 : cls m9.term ≠ cls m56.term :=
    distinctMessages m9.term m56.term (by decide +kernel)
  have apart36 : cls m9.term ≠ cls m52.term :=
    distinctMessages m9.term m52.term (by decide +kernel)
  have apart37 : cls m9.term ≠ cls m38.term :=
    distinctMessages m9.term m38.term (by decide +kernel)
  have apart38 : cls m9.term ≠ cls m44.term :=
    distinctMessages m9.term m44.term (by decide +kernel)
  have apart39 : cls m9.term ≠ cls m50.term :=
    distinctMessages m9.term m50.term (by decide +kernel)
  have apart40 : cls m54.term ≠ cls m56.term :=
    distinctMessages m54.term m56.term (by decide +kernel)
  have apart41 : cls m54.term ≠ cls m52.term :=
    distinctMessages m54.term m52.term (by decide +kernel)
  have apart42 : cls m54.term ≠ cls m38.term :=
    distinctMessages m54.term m38.term (by decide +kernel)
  have apart43 : cls m54.term ≠ cls m44.term :=
    distinctMessages m54.term m44.term (by decide +kernel)
  have apart44 : cls m54.term ≠ cls m50.term :=
    distinctMessages m54.term m50.term (by decide +kernel)
  have apart45 : cls m56.term ≠ cls m52.term :=
    distinctMessages m56.term m52.term (by decide +kernel)
  have apart46 : cls m56.term ≠ cls m38.term :=
    distinctMessages m56.term m38.term (by decide +kernel)
  have apart47 : cls m56.term ≠ cls m44.term :=
    distinctMessages m56.term m44.term (by decide +kernel)
  have apart48 : cls m56.term ≠ cls m50.term :=
    distinctMessages m56.term m50.term (by decide +kernel)
  have apart49 : cls m52.term ≠ cls m38.term :=
    distinctMessages m52.term m38.term (by decide +kernel)
  have apart50 : cls m52.term ≠ cls m44.term :=
    distinctMessages m52.term m44.term (by decide +kernel)
  have apart51 : cls m52.term ≠ cls m50.term :=
    distinctMessages m52.term m50.term (by decide +kernel)
  have apart52 : cls m38.term ≠ cls m44.term :=
    distinctMessages m38.term m44.term (by decide +kernel)
  have apart53 : cls m38.term ≠ cls m50.term :=
    distinctMessages m38.term m50.term (by decide +kernel)
  have apart54 : cls m44.term ≠ cls m50.term :=
    distinctMessages m44.term m50.term (by decide +kernel)
  have apart55 : cls m2.term ≠ cls m58.term :=
    distinctMessages m2.term m58.term (by decide +kernel)
  have apart56 : cls m2.term ≠ cls m17.term :=
    distinctMessages m2.term m17.term (by decide +kernel)
  have apart57 : cls m2.term ≠ cls m153.term :=
    distinctMessages m2.term m153.term (by decide +kernel)
  have apart58 : cls m2.term ≠ cls m60.term :=
    distinctMessages m2.term m60.term (by decide +kernel)
  have apart59 : cls m2.term ≠ cls m34.term :=
    distinctMessages m2.term m34.term (by decide +kernel)
  have apart60 : cls m2.term ≠ cls m154.term :=
    distinctMessages m2.term m154.term (by decide +kernel)
  have apart61 : cls m2.term ≠ cls m61.term :=
    distinctMessages m2.term m61.term (by decide +kernel)
  have apart62 : cls m2.term ≠ cls m35.term :=
    distinctMessages m2.term m35.term (by decide +kernel)
  have apart63 : cls m2.term ≠ cls m155.term :=
    distinctMessages m2.term m155.term (by decide +kernel)
  have apart64 : cls m2.term ≠ cls m62.term :=
    distinctMessages m2.term m62.term (by decide +kernel)
  have apart65 : cls m58.term ≠ cls m17.term :=
    distinctMessages m58.term m17.term (by decide +kernel)
  have apart66 : cls m58.term ≠ cls m153.term :=
    distinctMessages m58.term m153.term (by decide +kernel)
  have apart67 : cls m58.term ≠ cls m60.term :=
    distinctMessages m58.term m60.term (by decide +kernel)
  have apart68 : cls m58.term ≠ cls m34.term :=
    distinctMessages m58.term m34.term (by decide +kernel)
  have apart69 : cls m58.term ≠ cls m154.term :=
    distinctMessages m58.term m154.term (by decide +kernel)
  have apart70 : cls m58.term ≠ cls m61.term :=
    distinctMessages m58.term m61.term (by decide +kernel)
  have apart71 : cls m58.term ≠ cls m35.term :=
    distinctMessages m58.term m35.term (by decide +kernel)
  have apart72 : cls m58.term ≠ cls m155.term :=
    distinctMessages m58.term m155.term (by decide +kernel)
  have apart73 : cls m58.term ≠ cls m62.term :=
    distinctMessages m58.term m62.term (by decide +kernel)
  have apart74 : cls m17.term ≠ cls m153.term :=
    distinctMessages m17.term m153.term (by decide +kernel)
  have apart75 : cls m17.term ≠ cls m60.term :=
    distinctMessages m17.term m60.term (by decide +kernel)
  have apart76 : cls m17.term ≠ cls m34.term :=
    distinctMessages m17.term m34.term (by decide +kernel)
  have apart77 : cls m17.term ≠ cls m154.term :=
    distinctMessages m17.term m154.term (by decide +kernel)
  have apart78 : cls m17.term ≠ cls m61.term :=
    distinctMessages m17.term m61.term (by decide +kernel)
  have apart79 : cls m17.term ≠ cls m35.term :=
    distinctMessages m17.term m35.term (by decide +kernel)
  have apart80 : cls m17.term ≠ cls m155.term :=
    distinctMessages m17.term m155.term (by decide +kernel)
  have apart81 : cls m17.term ≠ cls m62.term :=
    distinctMessages m17.term m62.term (by decide +kernel)
  have apart82 : cls m153.term ≠ cls m60.term :=
    distinctMessages m153.term m60.term (by decide +kernel)
  have apart83 : cls m153.term ≠ cls m34.term :=
    distinctMessages m153.term m34.term (by decide +kernel)
  have apart84 : cls m153.term ≠ cls m154.term :=
    distinctMessages m153.term m154.term (by decide +kernel)
  have apart85 : cls m153.term ≠ cls m61.term :=
    distinctMessages m153.term m61.term (by decide +kernel)
  have apart86 : cls m153.term ≠ cls m35.term :=
    distinctMessages m153.term m35.term (by decide +kernel)
  have apart87 : cls m153.term ≠ cls m155.term :=
    distinctMessages m153.term m155.term (by decide +kernel)
  have apart88 : cls m153.term ≠ cls m62.term :=
    distinctMessages m153.term m62.term (by decide +kernel)
  have apart89 : cls m60.term ≠ cls m34.term :=
    distinctMessages m60.term m34.term (by decide +kernel)
  have apart90 : cls m60.term ≠ cls m154.term :=
    distinctMessages m60.term m154.term (by decide +kernel)
  have apart91 : cls m60.term ≠ cls m61.term :=
    distinctMessages m60.term m61.term (by decide +kernel)
  have apart92 : cls m60.term ≠ cls m35.term :=
    distinctMessages m60.term m35.term (by decide +kernel)
  have apart93 : cls m60.term ≠ cls m155.term :=
    distinctMessages m60.term m155.term (by decide +kernel)
  have apart94 : cls m60.term ≠ cls m62.term :=
    distinctMessages m60.term m62.term (by decide +kernel)
  have apart95 : cls m34.term ≠ cls m154.term :=
    distinctMessages m34.term m154.term (by decide +kernel)
  have apart96 : cls m34.term ≠ cls m61.term :=
    distinctMessages m34.term m61.term (by decide +kernel)
  have apart97 : cls m34.term ≠ cls m35.term :=
    distinctMessages m34.term m35.term (by decide +kernel)
  have apart98 : cls m34.term ≠ cls m155.term :=
    distinctMessages m34.term m155.term (by decide +kernel)
  have apart99 : cls m34.term ≠ cls m62.term :=
    distinctMessages m34.term m62.term (by decide +kernel)
  have apart100 : cls m154.term ≠ cls m61.term :=
    distinctMessages m154.term m61.term (by decide +kernel)
  have apart101 : cls m154.term ≠ cls m35.term :=
    distinctMessages m154.term m35.term (by decide +kernel)
  have apart102 : cls m154.term ≠ cls m155.term :=
    distinctMessages m154.term m155.term (by decide +kernel)
  have apart103 : cls m154.term ≠ cls m62.term :=
    distinctMessages m154.term m62.term (by decide +kernel)
  have apart104 : cls m61.term ≠ cls m35.term :=
    distinctMessages m61.term m35.term (by decide +kernel)
  have apart105 : cls m61.term ≠ cls m155.term :=
    distinctMessages m61.term m155.term (by decide +kernel)
  have apart106 : cls m61.term ≠ cls m62.term :=
    distinctMessages m61.term m62.term (by decide +kernel)
  have apart107 : cls m35.term ≠ cls m155.term :=
    distinctMessages m35.term m155.term (by decide +kernel)
  have apart108 : cls m35.term ≠ cls m62.term :=
    distinctMessages m35.term m62.term (by decide +kernel)
  have apart109 : cls m155.term ≠ cls m62.term :=
    distinctMessages m155.term m62.term (by decide +kernel)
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

theorem proof : RHINE_Protocol_NSDI23_Revision.Delegation_Setup_T1 := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m4.term, m4.built, m2.term, m2.built, m44.term, m44.built, m153.term, m153.built, m154.term, m154.built, m155.term, m155.built, 29, 104, 178,
    ⟨⟨29, rfl, ⟨by decide, by decide⟩, (.tail _ (.head _))⟩, ⟨⟨104, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨178, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))⟩, (by rintro ⟨_, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred)⟩⟩⟩⟩

#tamarin_check_axioms proof

end RHINE_Protocol_NSDI23_Revision.Delegation_Setup_T1
