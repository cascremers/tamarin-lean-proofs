import TamarinDyLean.ProtocolProofs.GroundSingle
import External.rhine.rhine_model.Trace
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace RHINE_Protocol_NSDI23_Revision.E2E_Authenticity_Robust_Trust_With_Update
open Tamarin.Semantics GroundExecution
open RHINE_Protocol_NSDI23_Revision

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private abbrev sourceTheory := RHINE_Protocol_NSDI23_Revision.deep

private def m0 : Value sourceTheory.sig := .pub "?apv"
private def m1 : Value sourceTheory.sig := .pub "?rcP"
private def m2 : Value sourceTheory.sig := .pub "$C.1"
private def m3 : Value sourceTheory.sig := .app "pair" [m0, m1] (by decide)
private def m4 : Value sourceTheory.sig := .pub "$P"
private def m5 : Value sourceTheory.sig := .app "pair" [m2, m3] (by decide)
private def m6 : Value sourceTheory.sig := .app "pair" [m4, m5] (by decide)
private def m7 : Value sourceTheory.sig := .fresh 40
private def m8 : Value sourceTheory.sig := .app "pk" [m7] (by decide)
private def m9 : Value sourceTheory.sig := .fresh 55
private def m10 : Value sourceTheory.sig := .app "pk" [m9] (by decide)
private def m11 : Value sourceTheory.sig := .pub "DSum"
private def m12 : Value sourceTheory.sig := .pub "Parent"
private def m13 : Value sourceTheory.sig := .app "zone" [m12] (by decide)
private def m14 : Value sourceTheory.sig := .pub "TBSCert"
private def m15 : Value sourceTheory.sig := .fresh 60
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
private def m31 : Value sourceTheory.sig := .pub "T0"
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
private def m42 : Value sourceTheory.sig := .pub "ChildX"
private def m43 : Value sourceTheory.sig := .app "zone" [m42] (by decide)
private def m44 : Value sourceTheory.sig := .fresh 72
private def m45 : Value sourceTheory.sig := .app "pk" [m44] (by decide)
private def m46 : Value sourceTheory.sig := .fresh 84
private def m47 : Value sourceTheory.sig := .app "pk" [m46] (by decide)
private def m48 : Value sourceTheory.sig := .fresh 7
private def m49 : Value sourceTheory.sig := .app "pk" [m48] (by decide)
private def m50 : Value sourceTheory.sig := .fresh 14
private def m51 : Value sourceTheory.sig := .app "pk" [m50] (by decide)
private def m52 : Value sourceTheory.sig := .pub "SDReq"
private def m53 : Value sourceTheory.sig := .fresh 21
private def m54 : Value sourceTheory.sig := .app "pk" [m53] (by decide)
private def m55 : Value sourceTheory.sig := .pub "$CA.1"
private def m56 : Value sourceTheory.sig := .pub "$L1.1"
private def m57 : Value sourceTheory.sig := .pub "$L2.1"
private def m58 : Value sourceTheory.sig := .app "pair" [m56, m57] (by decide)
private def m59 : Value sourceTheory.sig := .app "pair" [m55, m58] (by decide)
private def m60 : Value sourceTheory.sig := .app "pair" [m4, m59] (by decide)
private def m61 : Value sourceTheory.sig := .app "pair" [m54, m60] (by decide)
private def m62 : Value sourceTheory.sig := .app "pair" [m2, m61] (by decide)
private def m63 : Value sourceTheory.sig := .app "pair" [m43, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "pair" [m32, m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "pair" [m52, m64] (by decide)
private def m66 : Value sourceTheory.sig := .app "sign" [m65, m53] (by decide)
private def m67 : Value sourceTheory.sig := .app "pair" [m65, m66] (by decide)
private def m68 : Value sourceTheory.sig := .app "pair" [m4, m67] (by decide)
private def m69 : Value sourceTheory.sig := .app "pair" [m2, m68] (by decide)
private def m70 : Value sourceTheory.sig := .app "pair" [m54, m55] (by decide)
private def m71 : Value sourceTheory.sig := .app "pair" [m2, m70] (by decide)
private def m72 : Value sourceTheory.sig := .app "pair" [m43, m71] (by decide)
private def m73 : Value sourceTheory.sig := .app "pair" [m14, m72] (by decide)
private def m74 : Value sourceTheory.sig := .app "pair" [m73, m58] (by decide)
private def m75 : Value sourceTheory.sig := .app "sign" [m74, m46] (by decide)
private def m76 : Value sourceTheory.sig := .app "pair" [m74, m75] (by decide)
private def m77 : Value sourceTheory.sig := .app "pair" [m33, m76] (by decide)
private def m78 : Value sourceTheory.sig := .app "h" [m73] (by decide)
private def m79 : Value sourceTheory.sig := .app "pair" [m43, m78] (by decide)
private def m80 : Value sourceTheory.sig := .app "pair" [m57, m79] (by decide)
private def m81 : Value sourceTheory.sig := .app "pair" [m56, m80] (by decide)
private def m82 : Value sourceTheory.sig := .app "pair" [m55, m81] (by decide)
private def m83 : Value sourceTheory.sig := .app "pair" [m32, m82] (by decide)
private def m84 : Value sourceTheory.sig := .app "pair" [m56, m83] (by decide)
private def m85 : Value sourceTheory.sig := .pub "LogAttest"
private def m86 : Value sourceTheory.sig := .app "h" [m84] (by decide)
private def m87 : Value sourceTheory.sig := .app "pair" [m85, m86] (by decide)
private def m88 : Value sourceTheory.sig := .app "pair" [m57, m83] (by decide)
private def m89 : Value sourceTheory.sig := .app "h" [m88] (by decide)
private def m90 : Value sourceTheory.sig := .app "pair" [m85, m89] (by decide)
private def m91 : Value sourceTheory.sig := .app "h" [m83] (by decide)
private def m92 : Value sourceTheory.sig := .pub "LogCfm"
private def m93 : Value sourceTheory.sig := .app "pair" [m56, m91] (by decide)
private def m94 : Value sourceTheory.sig := .app "pair" [m92, m93] (by decide)
private def m95 : Value sourceTheory.sig := .app "sign" [m94, m48] (by decide)
private def m96 : Value sourceTheory.sig := .app "sign" [m90, m50] (by decide)
private def m97 : Value sourceTheory.sig := .app "pair" [m94, m95] (by decide)
private def m98 : Value sourceTheory.sig := .app "sign" [m87, m48] (by decide)
private def m99 : Value sourceTheory.sig := .app "pair" [m96, m97] (by decide)
private def m100 : Value sourceTheory.sig := .app "pair" [m98, m99] (by decide)
private def m101 : Value sourceTheory.sig := .app "pair" [m77, m100] (by decide)
private def m102 : Value sourceTheory.sig := .app "pair" [m2, m101] (by decide)
private def m103 : Value sourceTheory.sig := .app "pair" [m55, m102] (by decide)
private def m104 : Value sourceTheory.sig := .pub "$L2.2"
private def m105 : Value sourceTheory.sig := .pub "$L1.2"
private def m106 : Value sourceTheory.sig := .app "pair" [m104, m79] (by decide)
private def m107 : Value sourceTheory.sig := .pub "$CA.2"
private def m108 : Value sourceTheory.sig := .app "pair" [m105, m106] (by decide)
private def m109 : Value sourceTheory.sig := .app "pair" [m107, m108] (by decide)
private def m110 : Value sourceTheory.sig := .app "pair" [m32, m109] (by decide)
private def m111 : Value sourceTheory.sig := .app "pair" [m105, m110] (by decide)
private def m112 : Value sourceTheory.sig := .app "h" [m111] (by decide)
private def m113 : Value sourceTheory.sig := .fresh 30
private def m114 : Value sourceTheory.sig := .app "pair" [m85, m112] (by decide)
private def m115 : Value sourceTheory.sig := .app "pair" [m104, m110] (by decide)
private def m116 : Value sourceTheory.sig := .app "h" [m115] (by decide)
private def m117 : Value sourceTheory.sig := .fresh 35
private def m118 : Value sourceTheory.sig := .app "pair" [m85, m116] (by decide)
private def m119 : Value sourceTheory.sig := .app "sign" [m114, m113] (by decide)
private def m120 : Value sourceTheory.sig := .app "sign" [m118, m117] (by decide)
private def m121 : Value sourceTheory.sig := .app "pair" [m119, m120] (by decide)
private def m122 : Value sourceTheory.sig := .app "pair" [m110, m121] (by decide)
private def m123 : Value sourceTheory.sig := .pub "DTAdd"
private def m124 : Value sourceTheory.sig := .app "pair" [m105, m122] (by decide)
private def m125 : Value sourceTheory.sig := .fresh 25
private def m126 : Value sourceTheory.sig := .app "pair" [m123, m124] (by decide)
private def m127 : Value sourceTheory.sig := .app "sign" [m126, m125] (by decide)
private def m128 : Value sourceTheory.sig := .app "pair" [m126, m127] (by decide)
private def m129 : Value sourceTheory.sig := .app "pair" [m105, m128] (by decide)
private def m130 : Value sourceTheory.sig := .app "pk" [m125] (by decide)
private def m131 : Value sourceTheory.sig := .app "pk" [m113] (by decide)
private def m132 : Value sourceTheory.sig := .app "pk" [m117] (by decide)
private def m133 : Value sourceTheory.sig := .pub "SUReq"
private def m134 : Value sourceTheory.sig := .pub "T1"
private def m135 : Value sourceTheory.sig := .app "epoch" [m134] (by decide)
private def m136 : Value sourceTheory.sig := .fresh 85
private def m137 : Value sourceTheory.sig := .app "pk" [m136] (by decide)
private def m138 : Value sourceTheory.sig := .app "pair" [m137, m59] (by decide)
private def m139 : Value sourceTheory.sig := .app "pair" [m43, m138] (by decide)
private def m140 : Value sourceTheory.sig := .app "pair" [m135, m139] (by decide)
private def m141 : Value sourceTheory.sig := .app "pair" [m133, m140] (by decide)
private def m142 : Value sourceTheory.sig := .app "sign" [m141, m53] (by decide)
private def m143 : Value sourceTheory.sig := .app "pair" [m141, m142] (by decide)
private def m144 : Value sourceTheory.sig := .app "pair" [m55, m143] (by decide)
private def m145 : Value sourceTheory.sig := .app "pair" [m2, m144] (by decide)
private def m146 : Value sourceTheory.sig := .app "pair" [m137, m55] (by decide)
private def m147 : Value sourceTheory.sig := .app "pair" [m2, m146] (by decide)
private def m148 : Value sourceTheory.sig := .app "pair" [m43, m147] (by decide)
private def m149 : Value sourceTheory.sig := .app "pair" [m14, m148] (by decide)
private def m150 : Value sourceTheory.sig := .app "h" [m149] (by decide)
private def m151 : Value sourceTheory.sig := .app "pair" [m43, m150] (by decide)
private def m152 : Value sourceTheory.sig := .app "pair" [m57, m151] (by decide)
private def m153 : Value sourceTheory.sig := .app "pair" [m56, m152] (by decide)
private def m154 : Value sourceTheory.sig := .app "pair" [m55, m153] (by decide)
private def m155 : Value sourceTheory.sig := .app "pair" [m135, m154] (by decide)
private def m156 : Value sourceTheory.sig := .app "pair" [m56, m155] (by decide)
private def m157 : Value sourceTheory.sig := .pub "LogAttestUpdate"
private def m158 : Value sourceTheory.sig := .app "h" [m156] (by decide)
private def m159 : Value sourceTheory.sig := .app "pair" [m157, m158] (by decide)
private def m160 : Value sourceTheory.sig := .app "pair" [m57, m155] (by decide)
private def m161 : Value sourceTheory.sig := .app "h" [m160] (by decide)
private def m162 : Value sourceTheory.sig := .app "pair" [m157, m161] (by decide)
private def m163 : Value sourceTheory.sig := .app "sign" [m159, m48] (by decide)
private def m164 : Value sourceTheory.sig := .app "sign" [m162, m50] (by decide)
private def m165 : Value sourceTheory.sig := .app "pair" [m163, m164] (by decide)
private def m166 : Value sourceTheory.sig := .app "pair" [m155, m165] (by decide)
private def m167 : Value sourceTheory.sig := .pub "DTUpdate"
private def m168 : Value sourceTheory.sig := .app "pair" [m56, m166] (by decide)
private def m169 : Value sourceTheory.sig := .app "pair" [m167, m168] (by decide)
private def m170 : Value sourceTheory.sig := .app "sign" [m169, m46] (by decide)
private def m171 : Value sourceTheory.sig := .app "pair" [m169, m170] (by decide)
private def m172 : Value sourceTheory.sig := .app "pair" [m56, m171] (by decide)
private def m173 : Value sourceTheory.sig := .app "pair" [m149, m58] (by decide)
private def m174 : Value sourceTheory.sig := .app "sign" [m173, m46] (by decide)
private def m175 : Value sourceTheory.sig := .app "pair" [m173, m174] (by decide)
private def m176 : Value sourceTheory.sig := .app "h" [m155] (by decide)
private def m177 : Value sourceTheory.sig := .pub "LogCfmUpdate"
private def m178 : Value sourceTheory.sig := .app "pair" [m56, m176] (by decide)
private def m179 : Value sourceTheory.sig := .app "pair" [m177, m178] (by decide)
private def m180 : Value sourceTheory.sig := .app "sign" [m179, m48] (by decide)
private def m181 : Value sourceTheory.sig := .app "pair" [m179, m180] (by decide)
private def m182 : Value sourceTheory.sig := .app "pair" [m164, m181] (by decide)
private def m183 : Value sourceTheory.sig := .app "pair" [m33, m175] (by decide)
private def m184 : Value sourceTheory.sig := .app "pair" [m163, m182] (by decide)
private def m185 : Value sourceTheory.sig := .app "pair" [m183, m184] (by decide)
private def m186 : Value sourceTheory.sig := .app "pair" [m2, m185] (by decide)
private def m187 : Value sourceTheory.sig := .app "pair" [m55, m186] (by decide)
private def m188 : Value sourceTheory.sig := .pub "NameQuery"
private def m189 : Value sourceTheory.sig := .fresh 86
private def m190 : Value sourceTheory.sig := .pub "NameX"
private def m191 : Value sourceTheory.sig := .app "name" [m190] (by decide)
private def m192 : Value sourceTheory.sig := .app "pair" [m189, m191] (by decide)
private def m193 : Value sourceTheory.sig := .app "pair" [m188, m192] (by decide)
private def m194 : Value sourceTheory.sig := .pub "T2"
private def m195 : Value sourceTheory.sig := .app "epoch" [m194] (by decide)
private def m196 : Value sourceTheory.sig := .app "pair" [m43, m191] (by decide)
private def m197 : Value sourceTheory.sig := .app "pair" [m195, m196] (by decide)
private def m198 : Value sourceTheory.sig := .pub "k"
private def m199 : Value sourceTheory.sig := .app "sign" [m197, m198] (by decide)
private def m200 : Value sourceTheory.sig := .app "pair" [m195, m199] (by decide)
private def m201 : Value sourceTheory.sig := .pub "RRecord"
private def m202 : Value sourceTheory.sig := .app "pair" [m43, m200] (by decide)
private def m203 : Value sourceTheory.sig := .app "pk" [m198] (by decide)
private def m204 : Value sourceTheory.sig := .app "pair" [m203, m55] (by decide)
private def m205 : Value sourceTheory.sig := .app "pair" [m2, m204] (by decide)
private def m206 : Value sourceTheory.sig := .app "pair" [m43, m205] (by decide)
private def m207 : Value sourceTheory.sig := .app "pair" [m14, m206] (by decide)
private def m208 : Value sourceTheory.sig := .app "pair" [m207, m58] (by decide)
private def m209 : Value sourceTheory.sig := .app "sign" [m208, m46] (by decide)
private def m210 : Value sourceTheory.sig := .app "pair" [m208, m209] (by decide)
private def m211 : Value sourceTheory.sig := .app "h" [m207] (by decide)
private def m212 : Value sourceTheory.sig := .app "pair" [m211, m27] (by decide)
private def m213 : Value sourceTheory.sig := .app "pair" [m43, m212] (by decide)
private def m214 : Value sourceTheory.sig := .app "pair" [m11, m213] (by decide)
private def m215 : Value sourceTheory.sig := .app "pair" [m214, m195] (by decide)
private def m216 : Value sourceTheory.sig := .app "sign" [m215, m48] (by decide)
private def m217 : Value sourceTheory.sig := .app "sign" [m215, m50] (by decide)
private def m218 : Value sourceTheory.sig := .app "pair" [m216, m217] (by decide)
private def m219 : Value sourceTheory.sig := .app "pair" [m214, m218] (by decide)
private def m220 : Value sourceTheory.sig := .pub "DSPSet"
private def m221 : Value sourceTheory.sig := .app "pair" [m195, m219] (by decide)
private def m222 : Value sourceTheory.sig := .app "pair" [m33, m210] (by decide)
private def m223 : Value sourceTheory.sig := .app "pair" [m220, m221] (by decide)
private def m224 : Value sourceTheory.sig := .pub "RoA"
private def m225 : Value sourceTheory.sig := .app "pair" [m222, m223] (by decide)
private def m226 : Value sourceTheory.sig := .app "pair" [m201, m202] (by decide)
private def m227 : Value sourceTheory.sig := .app "pair" [m224, m225] (by decide)
private def m228 : Value sourceTheory.sig := .app "pair" [m226, m227] (by decide)
private def m229 : Value sourceTheory.sig := .pub "NameResponse"
private def m230 : Value sourceTheory.sig := .app "pair" [m189, m228] (by decide)
private def m231 : Value sourceTheory.sig := .app "pair" [m229, m230] (by decide)
private def m232 : Value sourceTheory.sig := .app "verify" [m127, m126, m130] (by decide)
private def m233 : Value sourceTheory.sig := .app "true" [] (by decide)
private def m234 : Value sourceTheory.sig := .app "verify" [m119, m114, m131] (by decide)
private def m235 : Value sourceTheory.sig := .app "verify" [m120, m118, m132] (by decide)
private def m236 : Value sourceTheory.sig := .app "verify" [m75, m74, m47] (by decide)
private def m237 : Value sourceTheory.sig := .app "verify" [m98, m87, m49] (by decide)
private def m238 : Value sourceTheory.sig := .app "verify" [m96, m90, m51] (by decide)
private def m239 : Value sourceTheory.sig := .app "verify" [m95, m94, m49] (by decide)
private def m240 : Value sourceTheory.sig := .app "verify" [m170, m169, m47] (by decide)
private def m241 : Value sourceTheory.sig := .app "verify" [m163, m159, m49] (by decide)
private def m242 : Value sourceTheory.sig := .app "verify" [m164, m162, m51] (by decide)
private def m243 : Value sourceTheory.sig := .app "verify" [m174, m173, m47] (by decide)
private def m244 : Value sourceTheory.sig := .app "verify" [m180, m179, m49] (by decide)
private def m245 : Value sourceTheory.sig := .app "verify" [m199, m197, m203] (by decide)
private def m246 : Value sourceTheory.sig := .app "verify" [m209, m208, m47] (by decide)
private def m247 : Value sourceTheory.sig := .app "verify" [m216, m215, m49] (by decide)
private def m248 : Value sourceTheory.sig := .app "verify" [m217, m215, m51] (by decide)
private def m249 : Value sourceTheory.sig := .pub "Role_Zone"
private def m250 : Value sourceTheory.sig := .pub "Role_CA"
private def m251 : Value sourceTheory.sig := .pub "Role_Logger"
private def m252 : Value sourceTheory.sig := .pub "$C"
private def m253 : Value sourceTheory.sig := .pub "Child_Init"
private def m254 : Value sourceTheory.sig := .app "pair" [m253, m53] (by decide)
private def m255 : Value sourceTheory.sig := .pub "Parent_Init"
private def m256 : Value sourceTheory.sig := .pub "DT_Global_Init_Log"
private def m257 : Value sourceTheory.sig := .app "pair" [m253, m44] (by decide)
private def m258 : Value sourceTheory.sig := .pub "Child_Key_Registered"
private def m259 : Value sourceTheory.sig := .app "pair" [m258, m43] (by decide)
private def m260 : Value sourceTheory.sig := .pub "Fake_RCert"
private def m261 : Value sourceTheory.sig := .pub "DT_Aggregate_T0"
private def m262 : Value sourceTheory.sig := .pub "Child_Accept"
private def m263 : Value sourceTheory.sig := .app "pair" [m262, m32] (by decide)
private def m264 : Value sourceTheory.sig := .pub "Child_Prep_Send_Update"
private def m265 : Value sourceTheory.sig := .pub "DT_Aggregate_T1_Update"
private def m266 : Value sourceTheory.sig := .pub "Child_Accept_Udpate"
private def m267 : Value sourceTheory.sig := .pub "User_Receive_Verify"
private def m268 : Value sourceTheory.sig := .app "pair" [m267, m195] (by decide)
private def m269 : Value sourceTheory.sig := .pub "$U"

private def rep : Representatives sourceTheory.sig.equations :=
  (GroundAC.extend (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel))
    "union" (by decide +kernel) (by decide +kernel) 32
    GroundAC.ordered).representatives

private def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "$P",
    publicName sourceTheory "$C.1",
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
        publicNames := [("A", "$L1.1")] },
    -- Compromise
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 7)],
        publicNames := [("A", "$L1.1")] },
    fresh sourceTheory 14,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 14)],
        publicNames := [("A", "$L2.1")] },
    -- Compromise
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 14)],
        publicNames := [("A", "$L2.1")] },
    fresh sourceTheory 21,
    -- Child_Init
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("zskC", 21)],
        publicNames := [("C", "$C.1")] },
    fresh sourceTheory 25,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 25)],
        publicNames := [("A", "$CA.2")] },
    fresh sourceTheory 30,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 30)],
        publicNames := [("A", "$L1.2")] },
    fresh sourceTheory 35,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 35)],
        publicNames := [("A", "$L2.2")] },
    fresh sourceTheory 40,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 40)],
        publicNames := [("A", "$L1")] },
    -- Compromise
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 30)],
        publicNames := [("A", "$L1.2")] },
    -- Compromise
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 35)],
        publicNames := [("A", "$L2.2")] },
    -- Compromise
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 25)],
        publicNames := [("A", "$CA.2")] },
    -- Compromise
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 7)],
        publicNames := [("A", "$L1.1")] },
    -- Compromise
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 14)],
        publicNames := [("A", "$L2.1")] },
    fresh sourceTheory 55,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 55)],
        publicNames := [("A", "$L2")] },
    fresh sourceTheory 60,
    -- Parent_Init
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("skCA", 2), ("zskP", 60)],
        messages := [("pkL1", m8), ("pkL2", m10)],
        publicNames := [("CA", "$CA"), ("L1", "$L1"), ("L2", "$L2"), ("P", "$P")] },
    -- DT_Global_Init_Log
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
        messages := [("dsum_P", m30)] },
    fresh sourceTheory 72,
    -- Child_Init
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("zskC", 72)],
        publicNames := [("C", "$C")] },
    -- Child_Init_Select_T0_X
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("zskC", 72)],
        publicNames := [("C", "$C")] },
    -- Parent_ChildRegister
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("zskP", 60)],
        messages := [("epoch", m32), ("rcP", m41), ("zone", m43), ("zpkC", m45)],
        publicNames := [("C", "$C"), ("P", "$P")] },
    -- Child_Init_Select_T0_X
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("zskC", 21)],
        publicNames := [("C", "$C.1")] },
    fresh sourceTheory 84,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 84)],
        publicNames := [("A", "$CA.1")] },
    -- Compromise
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 84)],
        publicNames := [("A", "$CA.1")] },
    -- Fake_RCert
    GroundBindings.protocolStep sourceTheory 24 (by decide) {
        fresh := [("skCA", 84), ("zskC", 21)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1")] },
    -- Child_Submit_SDR
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("zskC", 21)],
        messages := [("epoch", m32), ("pkCA", m47), ("pkL1", m49), ("pkL2", m51), ("zone", m43), ("zpkP", m16)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    publicName sourceTheory "$CA.1",
    publicName sourceTheory "RCert",
    publicName sourceTheory "TBSCert",
    publicName sourceTheory "ChildX",
    construct sourceTheory "zone" [m42] (by decide +kernel),
    observe sourceTheory m69,
    construct sourceTheory "snd" [m69] (by decide +kernel),
    construct sourceTheory "snd" [m68] (by decide +kernel),
    construct sourceTheory "fst" [m67] (by decide +kernel),
    construct sourceTheory "snd" [m65] (by decide +kernel),
    construct sourceTheory "snd" [m64] (by decide +kernel),
    construct sourceTheory "snd" [m63] (by decide +kernel),
    construct sourceTheory "snd" [m62] (by decide +kernel),
    construct sourceTheory "fst" [m61] (by decide +kernel),
    construct sourceTheory "pair" [m54, m55] (by decide +kernel),
    construct sourceTheory "pair" [m2, m70] (by decide +kernel),
    construct sourceTheory "pair" [m43, m71] (by decide +kernel),
    construct sourceTheory "pair" [m14, m72] (by decide +kernel),
    publicName sourceTheory "$L1.1",
    publicName sourceTheory "$L2.1",
    construct sourceTheory "pair" [m56, m57] (by decide +kernel),
    construct sourceTheory "pair" [m73, m58] (by decide +kernel),
    observe sourceTheory m77,
    construct sourceTheory "snd" [m77] (by decide +kernel),
    construct sourceTheory "snd" [m76] (by decide +kernel),
    publicName sourceTheory "LogAttest",
    publicName sourceTheory "T0",
    construct sourceTheory "epoch" [m31] (by decide +kernel),
    construct sourceTheory "h" [m73] (by decide +kernel),
    construct sourceTheory "pair" [m43, m78] (by decide +kernel),
    construct sourceTheory "pair" [m57, m79] (by decide +kernel),
    construct sourceTheory "pair" [m56, m80] (by decide +kernel),
    construct sourceTheory "pair" [m55, m81] (by decide +kernel),
    construct sourceTheory "pair" [m32, m82] (by decide +kernel),
    construct sourceTheory "pair" [m56, m83] (by decide +kernel),
    construct sourceTheory "h" [m84] (by decide +kernel),
    construct sourceTheory "pair" [m85, m86] (by decide +kernel),
    observe sourceTheory m48,
    construct sourceTheory "sign" [m87, m48] (by decide +kernel),
    construct sourceTheory "pair" [m57, m83] (by decide +kernel),
    construct sourceTheory "h" [m88] (by decide +kernel),
    construct sourceTheory "pair" [m85, m89] (by decide +kernel),
    observe sourceTheory m50,
    construct sourceTheory "sign" [m90, m50] (by decide +kernel),
    publicName sourceTheory "LogCfm",
    construct sourceTheory "h" [m83] (by decide +kernel),
    construct sourceTheory "pair" [m56, m91] (by decide +kernel),
    construct sourceTheory "pair" [m92, m93] (by decide +kernel),
    construct sourceTheory "sign" [m94, m48] (by decide +kernel),
    construct sourceTheory "pair" [m94, m95] (by decide +kernel),
    construct sourceTheory "pair" [m96, m97] (by decide +kernel),
    construct sourceTheory "pair" [m98, m99] (by decide +kernel),
    construct sourceTheory "pair" [m77, m100] (by decide +kernel),
    construct sourceTheory "pair" [m2, m101] (by decide +kernel),
    construct sourceTheory "pair" [m55, m102] (by decide +kernel),
    send sourceTheory m103,
    publicName sourceTheory "$L1.2",
    publicName sourceTheory "DTAdd",
    publicName sourceTheory "$CA.2",
    publicName sourceTheory "$L2.2",
    construct sourceTheory "pair" [m104, m79] (by decide +kernel),
    construct sourceTheory "pair" [m105, m106] (by decide +kernel),
    construct sourceTheory "pair" [m107, m108] (by decide +kernel),
    construct sourceTheory "pair" [m32, m109] (by decide +kernel),
    construct sourceTheory "pair" [m105, m110] (by decide +kernel),
    construct sourceTheory "h" [m111] (by decide +kernel),
    construct sourceTheory "pair" [m85, m112] (by decide +kernel),
    observe sourceTheory m113,
    construct sourceTheory "sign" [m114, m113] (by decide +kernel),
    construct sourceTheory "pair" [m104, m110] (by decide +kernel),
    construct sourceTheory "h" [m115] (by decide +kernel),
    construct sourceTheory "pair" [m85, m116] (by decide +kernel),
    observe sourceTheory m117,
    construct sourceTheory "sign" [m118, m117] (by decide +kernel),
    construct sourceTheory "pair" [m119, m120] (by decide +kernel),
    construct sourceTheory "pair" [m110, m121] (by decide +kernel),
    construct sourceTheory "pair" [m105, m122] (by decide +kernel),
    construct sourceTheory "pair" [m123, m124] (by decide +kernel),
    observe sourceTheory m125,
    construct sourceTheory "sign" [m126, m125] (by decide +kernel),
    construct sourceTheory "pair" [m126, m127] (by decide +kernel),
    construct sourceTheory "pair" [m105, m128] (by decide +kernel),
    send sourceTheory m129,
    -- DT_Aggregate_T0_New
    GroundBindings.protocolStep sourceTheory 34 (by decide) {
        messages := [("att1", m119), ("att2", m120), ("htbs", m78), ("htbsP", m22), ("lreq_sig", m127), ("pkCA", m130), ("pkL1", m131), ("pkL2", m132), ("zone", m43)],
        publicNames := [("CA", "$CA.2"), ("L1", "$L1.2"), ("L2", "$L2.2")] },
    -- Child_Send_Approved_SDR
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("zskC", 21)],
        messages := [("apv", m0), ("epoch", m32), ("rcP", m1), ("sdr_sig", m66), ("zone", m43), ("zpkC", m54), ("zpkP", m16)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    -- Child_Accept
    GroundBindings.protocolStep sourceTheory 21 (by decide) {
        fresh := [("zskC", 21)],
        messages := [("att1", m98), ("att2", m96), ("epoch", m32), ("hnds", m91), ("lcfm_sig", m95), ("logged_htbs", m78), ("pkCA", m47), ("pkL1", m49), ("pkL2", m51), ("rcert_sig", m75), ("sdr_sig", m66), ("zone", m43), ("zpkC", m54)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    observe sourceTheory m46,
    fresh sourceTheory 85,
    -- Child_Prep_Send_Update
    GroundBindings.protocolStep sourceTheory 25 (by decide) {
        fresh := [("zskC_New", 85), ("zskC_Old", 21)],
        messages := [("pkCA", m47), ("pkL1", m49), ("pkL2", m51), ("rcert_sig_Old", m75)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.1"), ("CA_Old", "$CA.1"), ("L1", "$L1.1"), ("L1_Old", "$L1.1"), ("L2", "$L2.1"), ("L2_Old", "$L2.1")] },
    observe sourceTheory m145,
    construct sourceTheory "snd" [m145] (by decide +kernel),
    construct sourceTheory "snd" [m144] (by decide +kernel),
    construct sourceTheory "fst" [m143] (by decide +kernel),
    construct sourceTheory "fst" [m141] (by decide +kernel),
    construct sourceTheory "snd" [m141] (by decide +kernel),
    construct sourceTheory "fst" [m140] (by decide +kernel),
    construct sourceTheory "snd" [m140] (by decide +kernel),
    construct sourceTheory "snd" [m139] (by decide +kernel),
    construct sourceTheory "fst" [m138] (by decide +kernel),
    construct sourceTheory "snd" [m138] (by decide +kernel),
    construct sourceTheory "snd" [m143] (by decide +kernel),
    publicName sourceTheory "DTUpdate",
    construct sourceTheory "pair" [m137, m55] (by decide +kernel),
    construct sourceTheory "pair" [m2, m146] (by decide +kernel),
    construct sourceTheory "pair" [m43, m147] (by decide +kernel),
    construct sourceTheory "pair" [m14, m148] (by decide +kernel),
    construct sourceTheory "h" [m149] (by decide +kernel),
    construct sourceTheory "pair" [m43, m150] (by decide +kernel),
    construct sourceTheory "pair" [m57, m151] (by decide +kernel),
    construct sourceTheory "pair" [m56, m152] (by decide +kernel),
    construct sourceTheory "pair" [m55, m153] (by decide +kernel),
    construct sourceTheory "pair" [m135, m154] (by decide +kernel),
    publicName sourceTheory "LogAttestUpdate",
    construct sourceTheory "pair" [m56, m155] (by decide +kernel),
    construct sourceTheory "h" [m156] (by decide +kernel),
    construct sourceTheory "pair" [m157, m158] (by decide +kernel),
    construct sourceTheory "sign" [m159, m48] (by decide +kernel),
    construct sourceTheory "pair" [m57, m155] (by decide +kernel),
    construct sourceTheory "h" [m160] (by decide +kernel),
    construct sourceTheory "pair" [m157, m161] (by decide +kernel),
    construct sourceTheory "sign" [m162, m50] (by decide +kernel),
    construct sourceTheory "pair" [m163, m164] (by decide +kernel),
    construct sourceTheory "pair" [m155, m165] (by decide +kernel),
    construct sourceTheory "pair" [m56, m166] (by decide +kernel),
    construct sourceTheory "pair" [m167, m168] (by decide +kernel),
    construct sourceTheory "sign" [m169, m46] (by decide +kernel),
    construct sourceTheory "pair" [m169, m170] (by decide +kernel),
    construct sourceTheory "pair" [m56, m171] (by decide +kernel),
    send sourceTheory m172,
    -- DT_Aggregate_T1_Update
    GroundBindings.protocolStep sourceTheory 36 (by decide) {
        messages := [("att1", m163), ("att2", m164), ("htbsC", m78), ("htbsP", m22), ("htbs_New", m150), ("lreq_sig", m170), ("pkCA", m47), ("pkL1", m49), ("pkL2", m51)],
        publicNames := [("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1")] },
    construct sourceTheory "pair" [m149, m58] (by decide +kernel),
    construct sourceTheory "sign" [m173, m46] (by decide +kernel),
    construct sourceTheory "pair" [m173, m174] (by decide +kernel),
    construct sourceTheory "pair" [m33, m175] (by decide +kernel),
    publicName sourceTheory "LogCfmUpdate",
    construct sourceTheory "h" [m155] (by decide +kernel),
    construct sourceTheory "pair" [m56, m176] (by decide +kernel),
    construct sourceTheory "pair" [m177, m178] (by decide +kernel),
    construct sourceTheory "sign" [m179, m48] (by decide +kernel),
    construct sourceTheory "pair" [m179, m180] (by decide +kernel),
    construct sourceTheory "pair" [m164, m181] (by decide +kernel),
    construct sourceTheory "pair" [m163, m182] (by decide +kernel),
    construct sourceTheory "pair" [m183, m184] (by decide +kernel),
    construct sourceTheory "pair" [m2, m185] (by decide +kernel),
    construct sourceTheory "pair" [m55, m186] (by decide +kernel),
    send sourceTheory m187,
    -- Child_Accept_Udpate
    GroundBindings.protocolStep sourceTheory 32 (by decide) {
        fresh := [("zskC", 21), ("zskC_New", 85)],
        messages := [("att1", m163), ("att2", m164), ("huds", m176), ("lcfm_sig", m180), ("logged_htbs", m150), ("pkCA", m47), ("pkL1", m49), ("pkL2", m51), ("rcert_sig", m174), ("sur_sig", m142), ("zpkC_New", m137)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1")] },
    fresh sourceTheory 86,
    -- User_Query_X
    GroundBindings.protocolStep sourceTheory 41 (by decide) {
        fresh := [("qid", 86)],
        publicNames := [("U", "$U")] },
    observe sourceTheory m193,
    construct sourceTheory "fst" [m193] (by decide +kernel),
    construct sourceTheory "snd" [m193] (by decide +kernel),
    construct sourceTheory "fst" [m192] (by decide +kernel),
    construct sourceTheory "snd" [m192] (by decide +kernel),
    publicName sourceTheory "NameResponse",
    publicName sourceTheory "RRecord",
    publicName sourceTheory "T2",
    construct sourceTheory "epoch" [m194] (by decide +kernel),
    construct sourceTheory "pair" [m43, m191] (by decide +kernel),
    construct sourceTheory "pair" [m195, m196] (by decide +kernel),
    publicName sourceTheory "k",
    construct sourceTheory "sign" [m197, m198] (by decide +kernel),
    construct sourceTheory "pair" [m195, m199] (by decide +kernel),
    construct sourceTheory "pair" [m43, m200] (by decide +kernel),
    construct sourceTheory "pair" [m201, m202] (by decide +kernel),
    publicName sourceTheory "RoA",
    construct sourceTheory "pk" [m198] (by decide +kernel),
    construct sourceTheory "pair" [m203, m55] (by decide +kernel),
    construct sourceTheory "pair" [m2, m204] (by decide +kernel),
    construct sourceTheory "pair" [m43, m205] (by decide +kernel),
    construct sourceTheory "pair" [m14, m206] (by decide +kernel),
    construct sourceTheory "pair" [m207, m58] (by decide +kernel),
    construct sourceTheory "sign" [m208, m46] (by decide +kernel),
    construct sourceTheory "pair" [m208, m209] (by decide +kernel),
    construct sourceTheory "pair" [m33, m210] (by decide +kernel),
    publicName sourceTheory "DSPSet",
    publicName sourceTheory "DSum",
    construct sourceTheory "h" [m207] (by decide +kernel),
    publicName sourceTheory "Delegations",
    publicName sourceTheory "nil",
    construct sourceTheory "zone" [m24] (by decide +kernel),
    construct sourceTheory "pair" [m25, m25] (by decide +kernel),
    construct sourceTheory "pair" [m23, m26] (by decide +kernel),
    construct sourceTheory "pair" [m211, m27] (by decide +kernel),
    construct sourceTheory "pair" [m43, m212] (by decide +kernel),
    construct sourceTheory "pair" [m11, m213] (by decide +kernel),
    construct sourceTheory "pair" [m214, m195] (by decide +kernel),
    construct sourceTheory "sign" [m215, m48] (by decide +kernel),
    construct sourceTheory "sign" [m215, m50] (by decide +kernel),
    construct sourceTheory "pair" [m216, m217] (by decide +kernel),
    construct sourceTheory "pair" [m214, m218] (by decide +kernel),
    construct sourceTheory "pair" [m195, m219] (by decide +kernel),
    construct sourceTheory "pair" [m220, m221] (by decide +kernel),
    construct sourceTheory "pair" [m222, m223] (by decide +kernel),
    construct sourceTheory "pair" [m224, m225] (by decide +kernel),
    construct sourceTheory "pair" [m226, m227] (by decide +kernel),
    construct sourceTheory "pair" [m189, m228] (by decide +kernel),
    construct sourceTheory "pair" [m229, m230] (by decide +kernel),
    send sourceTheory m231,
    -- User_Receive_Verify
    GroundBindings.protocolStep sourceTheory 42 (by decide) {
        fresh := [("qid", 86)],
        messages := [("dlgt1", m25), ("dlgt2", m25), ("dsp_sig1", m216), ("dsp_sig2", m217), ("epoch", m195), ("htbs", m211), ("pkCA", m47), ("pkL1", m49), ("pkL2", m51), ("qname", m191), ("rcert_sig", m209), ("rsig", m199), ("zone", m43), ("zpk", m203)],
        publicNames := [("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("U", "$U"), ("Z", "$C.1")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_ChildZoneDelegated {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ChildZoneDelegated" xs q) :
    (q = 132 ∧ xs = [cls m32.term, cls m43.term, cls m4.term, cls m2.term, cls m53.term, cls m55.term, cls m56.term, cls m57.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(132, [m32.term, m43.term, m4.term, m2.term, m53.term, m55.term, m56.term, m57.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ChildZoneUpdated {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ChildZoneUpdated" xs q) :
    (q = 193 ∧ xs = [cls m135.term, cls m43.term, cls m2.term, cls m53.term, cls m136.term, cls m55.term, cls m56.term, cls m57.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(193, [m135.term, m43.term, m2.term, m53.term, m136.term, m55.term, m56.term, m57.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Compromised {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Compromised" xs q) :
    (q = 13 ∧ xs = [cls m56.term]) ∨
    (q = 16 ∧ xs = [cls m57.term]) ∨
    (q = 27 ∧ xs = [cls m105.term]) ∨
    (q = 28 ∧ xs = [cls m104.term]) ∨
    (q = 29 ∧ xs = [cls m107.term]) ∨
    (q = 30 ∧ xs = [cls m56.term]) ∨
    (q = 31 ∧ xs = [cls m57.term]) ∨
    (q = 44 ∧ xs = [cls m55.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(13, [m56.term]), (16, [m57.term]), (27, [m105.term]), (28, [m104.term]), (29, [m107.term]), (30, [m56.term]), (31, [m57.term]), (44, [m55.term])] at hr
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

private theorem possibilities_Eq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Eq" xs q) :
    (q = 130 ∧ xs = [cls m232.term, cls m233.term]) ∨
    (q = 130 ∧ xs = [cls m234.term, cls m233.term]) ∨
    (q = 130 ∧ xs = [cls m235.term, cls m233.term]) ∨
    (q = 132 ∧ xs = [cls m236.term, cls m233.term]) ∨
    (q = 132 ∧ xs = [cls m237.term, cls m233.term]) ∨
    (q = 132 ∧ xs = [cls m238.term, cls m233.term]) ∨
    (q = 132 ∧ xs = [cls m239.term, cls m233.term]) ∨
    (q = 132 ∧ xs = [cls m91.term, cls m91.term]) ∨
    (q = 132 ∧ xs = [cls m78.term, cls m78.term]) ∨
    (q = 176 ∧ xs = [cls m240.term, cls m233.term]) ∨
    (q = 176 ∧ xs = [cls m241.term, cls m233.term]) ∨
    (q = 176 ∧ xs = [cls m242.term, cls m233.term]) ∨
    (q = 193 ∧ xs = [cls m243.term, cls m233.term]) ∨
    (q = 193 ∧ xs = [cls m241.term, cls m233.term]) ∨
    (q = 193 ∧ xs = [cls m242.term, cls m233.term]) ∨
    (q = 193 ∧ xs = [cls m244.term, cls m233.term]) ∨
    (q = 193 ∧ xs = [cls m176.term, cls m176.term]) ∨
    (q = 193 ∧ xs = [cls m150.term, cls m150.term]) ∨
    (q = 246 ∧ xs = [cls m245.term, cls m233.term]) ∨
    (q = 246 ∧ xs = [cls m246.term, cls m233.term]) ∨
    (q = 246 ∧ xs = [cls m247.term, cls m233.term]) ∨
    (q = 246 ∧ xs = [cls m248.term, cls m233.term]) ∨
    (q = 246 ∧ xs = [cls m211.term, cls m211.term]) ∨
    (q = 246 ∧ xs = [cls m25.term, cls m25.term]) ∨
    (q = 246 ∧ xs = [cls m25.term, cls m25.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(130, [m232.term, m233.term]), (130, [m234.term, m233.term]), (130, [m235.term, m233.term]), (132, [m236.term, m233.term]), (132, [m237.term, m233.term]), (132, [m238.term, m233.term]), (132, [m239.term, m233.term]), (132, [m91.term, m91.term]), (132, [m78.term, m78.term]), (176, [m240.term, m233.term]), (176, [m241.term, m233.term]), (176, [m242.term, m233.term]), (193, [m243.term, m233.term]), (193, [m241.term, m233.term]), (193, [m242.term, m233.term]), (193, [m244.term, m233.term]), (193, [m176.term, m176.term]), (193, [m150.term, m150.term]), (246, [m245.term, m233.term]), (246, [m246.term, m233.term]), (246, [m247.term, m233.term]), (246, [m248.term, m233.term]), (246, [m211.term, m211.term]), (246, [m25.term, m25.term]), (246, [m25.term, m25.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))))))))))))))))))))))

private theorem possibilities_IsType {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "IsType" xs q) :
    (q = 18 ∧ xs = [cls m249.term, cls m2.term]) ∨
    (q = 35 ∧ xs = [cls m249.term, cls m4.term]) ∨
    (q = 35 ∧ xs = [cls m250.term, cls m17.term]) ∨
    (q = 35 ∧ xs = [cls m251.term, cls m34.term]) ∨
    (q = 35 ∧ xs = [cls m251.term, cls m35.term]) ∨
    (q = 38 ∧ xs = [cls m249.term, cls m252.term]) ∨
    (q = 45 ∧ xs = [cls m250.term, cls m55.term]) ∨
    (q = 45 ∧ xs = [cls m251.term, cls m56.term]) ∨
    (q = 45 ∧ xs = [cls m251.term, cls m57.term]) ∨
    (q = 46 ∧ xs = [cls m250.term, cls m55.term]) ∨
    (q = 46 ∧ xs = [cls m251.term, cls m56.term]) ∨
    (q = 46 ∧ xs = [cls m251.term, cls m57.term]) ∨
    (q = 130 ∧ xs = [cls m250.term, cls m107.term]) ∨
    (q = 130 ∧ xs = [cls m251.term, cls m105.term]) ∨
    (q = 130 ∧ xs = [cls m251.term, cls m104.term]) ∨
    (q = 135 ∧ xs = [cls m250.term, cls m55.term]) ∨
    (q = 135 ∧ xs = [cls m251.term, cls m56.term]) ∨
    (q = 135 ∧ xs = [cls m251.term, cls m57.term]) ∨
    (q = 176 ∧ xs = [cls m250.term, cls m55.term]) ∨
    (q = 176 ∧ xs = [cls m251.term, cls m56.term]) ∨
    (q = 176 ∧ xs = [cls m251.term, cls m57.term]) ∨
    (q = 246 ∧ xs = [cls m249.term, cls m2.term]) ∨
    (q = 246 ∧ xs = [cls m250.term, cls m55.term]) ∨
    (q = 246 ∧ xs = [cls m251.term, cls m56.term]) ∨
    (q = 246 ∧ xs = [cls m251.term, cls m57.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(18, [m249.term, m2.term]), (35, [m249.term, m4.term]), (35, [m250.term, m17.term]), (35, [m251.term, m34.term]), (35, [m251.term, m35.term]), (38, [m249.term, m252.term]), (45, [m250.term, m55.term]), (45, [m251.term, m56.term]), (45, [m251.term, m57.term]), (46, [m250.term, m55.term]), (46, [m251.term, m56.term]), (46, [m251.term, m57.term]), (130, [m250.term, m107.term]), (130, [m251.term, m105.term]), (130, [m251.term, m104.term]), (135, [m250.term, m55.term]), (135, [m251.term, m56.term]), (135, [m251.term, m57.term]), (176, [m250.term, m55.term]), (176, [m251.term, m56.term]), (176, [m251.term, m57.term]), (246, [m249.term, m2.term]), (246, [m250.term, m55.term]), (246, [m251.term, m56.term]), (246, [m251.term, m57.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))))))))))))))))))))))

private theorem possibilities_KeyGen {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "KeyGen" xs q) :
    (q = 10 ∧ xs = [cls m17.term, cls m38.term]) ∨
    (q = 12 ∧ xs = [cls m56.term, cls m48.term]) ∨
    (q = 15 ∧ xs = [cls m57.term, cls m50.term]) ∨
    (q = 18 ∧ xs = [cls m2.term, cls m53.term]) ∨
    (q = 20 ∧ xs = [cls m107.term, cls m125.term]) ∨
    (q = 22 ∧ xs = [cls m105.term, cls m113.term]) ∨
    (q = 24 ∧ xs = [cls m104.term, cls m117.term]) ∨
    (q = 26 ∧ xs = [cls m34.term, cls m7.term]) ∨
    (q = 33 ∧ xs = [cls m35.term, cls m9.term]) ∨
    (q = 38 ∧ xs = [cls m252.term, cls m44.term]) ∨
    (q = 43 ∧ xs = [cls m55.term, cls m46.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(10, [m17.term, m38.term]), (12, [m56.term, m48.term]), (15, [m57.term, m50.term]), (18, [m2.term, m53.term]), (20, [m107.term, m125.term]), (22, [m105.term, m113.term]), (24, [m104.term, m117.term]), (26, [m34.term, m7.term]), (33, [m35.term, m9.term]), (38, [m252.term, m44.term]), (43, [m55.term, m46.term])] at hr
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

private theorem possibilities_NameInZone {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "NameInZone" xs q) :
    (q = 246 ∧ xs = [cls m43.term, cls m191.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(246, [m43.term, m191.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_NotEq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "NotEq" xs q) :
    (q = 35 ∧ xs = [cls m17.term, cls m34.term]) ∨
    (q = 35 ∧ xs = [cls m17.term, cls m35.term]) ∨
    (q = 35 ∧ xs = [cls m34.term, cls m35.term]) ∨
    (q = 46 ∧ xs = [cls m55.term, cls m56.term]) ∨
    (q = 46 ∧ xs = [cls m55.term, cls m57.term]) ∨
    (q = 46 ∧ xs = [cls m56.term, cls m57.term]) ∨
    (q = 130 ∧ xs = [cls m107.term, cls m105.term]) ∨
    (q = 130 ∧ xs = [cls m107.term, cls m104.term]) ∨
    (q = 130 ∧ xs = [cls m105.term, cls m104.term]) ∨
    (q = 135 ∧ xs = [cls m55.term, cls m56.term]) ∨
    (q = 135 ∧ xs = [cls m55.term, cls m57.term]) ∨
    (q = 135 ∧ xs = [cls m56.term, cls m57.term]) ∨
    (q = 176 ∧ xs = [cls m55.term, cls m56.term]) ∨
    (q = 176 ∧ xs = [cls m55.term, cls m57.term]) ∨
    (q = 176 ∧ xs = [cls m56.term, cls m57.term]) ∨
    (q = 246 ∧ xs = [cls m55.term, cls m56.term]) ∨
    (q = 246 ∧ xs = [cls m55.term, cls m57.term]) ∨
    (q = 246 ∧ xs = [cls m56.term, cls m57.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(35, [m17.term, m34.term]), (35, [m17.term, m35.term]), (35, [m34.term, m35.term]), (46, [m55.term, m56.term]), (46, [m55.term, m57.term]), (46, [m56.term, m57.term]), (130, [m107.term, m105.term]), (130, [m107.term, m104.term]), (130, [m105.term, m104.term]), (135, [m55.term, m56.term]), (135, [m55.term, m57.term]), (135, [m56.term, m57.term]), (176, [m55.term, m56.term]), (176, [m55.term, m57.term]), (176, [m56.term, m57.term]), (246, [m55.term, m56.term]), (246, [m55.term, m57.term]), (246, [m56.term, m57.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))))))))))))))

private theorem possibilities_OnlyOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyOnce" xs q) :
    (q = 18 ∧ xs = [cls m254.term]) ∨
    (q = 35 ∧ xs = [cls m255.term]) ∨
    (q = 36 ∧ xs = [cls m256.term]) ∨
    (q = 38 ∧ xs = [cls m257.term]) ∨
    (q = 40 ∧ xs = [cls m259.term]) ∨
    (q = 45 ∧ xs = [cls m260.term]) ∨
    (q = 130 ∧ xs = [cls m261.term]) ∨
    (q = 132 ∧ xs = [cls m263.term]) ∨
    (q = 135 ∧ xs = [cls m264.term]) ∨
    (q = 176 ∧ xs = [cls m265.term]) ∨
    (q = 193 ∧ xs = [cls m266.term]) ∨
    (q = 246 ∧ xs = [cls m268.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(18, [m254.term]), (35, [m255.term]), (36, [m256.term]), (38, [m257.term]), (40, [m259.term]), (45, [m260.term]), (130, [m261.term]), (132, [m263.term]), (135, [m264.term]), (176, [m265.term]), (193, [m266.term]), (246, [m268.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))))))))

private theorem possibilities_UserAcceptAnswer {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UserAcceptAnswer" xs q) :
    (q = 246 ∧ xs = [cls m195.term, cls m43.term, cls m269.term, cls m191.term, cls m203.term, cls m55.term, cls m56.term, cls m57.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(246, [m195.term, m43.term, m269.term, m191.term, m203.term, m55.term, m56.term, m57.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem rowsA_Compromised {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Compromised" [a0] q) :
    (q = 13 ∧ a0 = cls m56.term) ∨
    (q = 16 ∧ a0 = cls m57.term) ∨
    (q = 27 ∧ a0 = cls m105.term) ∨
    (q = 28 ∧ a0 = cls m104.term) ∨
    (q = 29 ∧ a0 = cls m107.term) ∨
    (q = 30 ∧ a0 = cls m56.term) ∨
    (q = 31 ∧ a0 = cls m57.term) ∨
    (q = 44 ∧ a0 = cls m55.term) := by
  rcases possibilities_Compromised h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; exact Or.inl ⟨hq, e0⟩
  · injection hx with e0 hx; exact Or.inr (Or.inl ⟨hq, e0⟩)
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0⟩)))))))

private theorem rowsA_Eq {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Eq" [a0, a1] q) :
    (q = 130 ∧ a0 = cls m232.term ∧ a1 = cls m233.term) ∨
    (q = 130 ∧ a0 = cls m234.term ∧ a1 = cls m233.term) ∨
    (q = 130 ∧ a0 = cls m235.term ∧ a1 = cls m233.term) ∨
    (q = 132 ∧ a0 = cls m236.term ∧ a1 = cls m233.term) ∨
    (q = 132 ∧ a0 = cls m237.term ∧ a1 = cls m233.term) ∨
    (q = 132 ∧ a0 = cls m238.term ∧ a1 = cls m233.term) ∨
    (q = 132 ∧ a0 = cls m239.term ∧ a1 = cls m233.term) ∨
    (q = 132 ∧ a0 = cls m91.term ∧ a1 = cls m91.term) ∨
    (q = 132 ∧ a0 = cls m78.term ∧ a1 = cls m78.term) ∨
    (q = 176 ∧ a0 = cls m240.term ∧ a1 = cls m233.term) ∨
    (q = 176 ∧ a0 = cls m241.term ∧ a1 = cls m233.term) ∨
    (q = 176 ∧ a0 = cls m242.term ∧ a1 = cls m233.term) ∨
    (q = 193 ∧ a0 = cls m243.term ∧ a1 = cls m233.term) ∨
    (q = 193 ∧ a0 = cls m241.term ∧ a1 = cls m233.term) ∨
    (q = 193 ∧ a0 = cls m242.term ∧ a1 = cls m233.term) ∨
    (q = 193 ∧ a0 = cls m244.term ∧ a1 = cls m233.term) ∨
    (q = 193 ∧ a0 = cls m176.term ∧ a1 = cls m176.term) ∨
    (q = 193 ∧ a0 = cls m150.term ∧ a1 = cls m150.term) ∨
    (q = 246 ∧ a0 = cls m245.term ∧ a1 = cls m233.term) ∨
    (q = 246 ∧ a0 = cls m246.term ∧ a1 = cls m233.term) ∨
    (q = 246 ∧ a0 = cls m247.term ∧ a1 = cls m233.term) ∨
    (q = 246 ∧ a0 = cls m248.term ∧ a1 = cls m233.term) ∨
    (q = 246 ∧ a0 = cls m211.term ∧ a1 = cls m211.term) ∨
    (q = 246 ∧ a0 = cls m25.term ∧ a1 = cls m25.term) ∨
    (q = 246 ∧ a0 = cls m25.term ∧ a1 = cls m25.term) := by
  rcases possibilities_Eq h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inl ⟨hq, e0, e1⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inl ⟨hq, e0, e1⟩)
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0, e1⟩))))))))))))))))))))))))

private theorem rowsA_IsType {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "IsType" [a0, a1] q) :
    (q = 18 ∧ a0 = cls m249.term ∧ a1 = cls m2.term) ∨
    (q = 35 ∧ a0 = cls m249.term ∧ a1 = cls m4.term) ∨
    (q = 35 ∧ a0 = cls m250.term ∧ a1 = cls m17.term) ∨
    (q = 35 ∧ a0 = cls m251.term ∧ a1 = cls m34.term) ∨
    (q = 35 ∧ a0 = cls m251.term ∧ a1 = cls m35.term) ∨
    (q = 38 ∧ a0 = cls m249.term ∧ a1 = cls m252.term) ∨
    (q = 45 ∧ a0 = cls m250.term ∧ a1 = cls m55.term) ∨
    (q = 45 ∧ a0 = cls m251.term ∧ a1 = cls m56.term) ∨
    (q = 45 ∧ a0 = cls m251.term ∧ a1 = cls m57.term) ∨
    (q = 46 ∧ a0 = cls m250.term ∧ a1 = cls m55.term) ∨
    (q = 46 ∧ a0 = cls m251.term ∧ a1 = cls m56.term) ∨
    (q = 46 ∧ a0 = cls m251.term ∧ a1 = cls m57.term) ∨
    (q = 130 ∧ a0 = cls m250.term ∧ a1 = cls m107.term) ∨
    (q = 130 ∧ a0 = cls m251.term ∧ a1 = cls m105.term) ∨
    (q = 130 ∧ a0 = cls m251.term ∧ a1 = cls m104.term) ∨
    (q = 135 ∧ a0 = cls m250.term ∧ a1 = cls m55.term) ∨
    (q = 135 ∧ a0 = cls m251.term ∧ a1 = cls m56.term) ∨
    (q = 135 ∧ a0 = cls m251.term ∧ a1 = cls m57.term) ∨
    (q = 176 ∧ a0 = cls m250.term ∧ a1 = cls m55.term) ∨
    (q = 176 ∧ a0 = cls m251.term ∧ a1 = cls m56.term) ∨
    (q = 176 ∧ a0 = cls m251.term ∧ a1 = cls m57.term) ∨
    (q = 246 ∧ a0 = cls m249.term ∧ a1 = cls m2.term) ∨
    (q = 246 ∧ a0 = cls m250.term ∧ a1 = cls m55.term) ∨
    (q = 246 ∧ a0 = cls m251.term ∧ a1 = cls m56.term) ∨
    (q = 246 ∧ a0 = cls m251.term ∧ a1 = cls m57.term) := by
  rcases possibilities_IsType h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inl ⟨hq, e0, e1⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inl ⟨hq, e0, e1⟩)
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0, e1⟩))))))))))))))))))))))))

private theorem rowsA_KeyGen {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "KeyGen" [a0, a1] q) :
    (q = 10 ∧ a0 = cls m17.term ∧ a1 = cls m38.term) ∨
    (q = 12 ∧ a0 = cls m56.term ∧ a1 = cls m48.term) ∨
    (q = 15 ∧ a0 = cls m57.term ∧ a1 = cls m50.term) ∨
    (q = 18 ∧ a0 = cls m2.term ∧ a1 = cls m53.term) ∨
    (q = 20 ∧ a0 = cls m107.term ∧ a1 = cls m125.term) ∨
    (q = 22 ∧ a0 = cls m105.term ∧ a1 = cls m113.term) ∨
    (q = 24 ∧ a0 = cls m104.term ∧ a1 = cls m117.term) ∨
    (q = 26 ∧ a0 = cls m34.term ∧ a1 = cls m7.term) ∨
    (q = 33 ∧ a0 = cls m35.term ∧ a1 = cls m9.term) ∨
    (q = 38 ∧ a0 = cls m252.term ∧ a1 = cls m44.term) ∨
    (q = 43 ∧ a0 = cls m55.term ∧ a1 = cls m46.term) := by
  rcases possibilities_KeyGen h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inl ⟨hq, e0, e1⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inl ⟨hq, e0, e1⟩)
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0, e1⟩))))))))))

private theorem rowsA_NameInZone {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "NameInZone" [a0, a1] q) :
    (q = 246 ∧ a0 = cls m43.term ∧ a1 = cls m191.term) := by
  rcases possibilities_NameInZone h with ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact ⟨hq, e0, e1⟩

private theorem rowsA_NotEq {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "NotEq" [a0, a1] q) :
    (q = 35 ∧ a0 = cls m17.term ∧ a1 = cls m34.term) ∨
    (q = 35 ∧ a0 = cls m17.term ∧ a1 = cls m35.term) ∨
    (q = 35 ∧ a0 = cls m34.term ∧ a1 = cls m35.term) ∨
    (q = 46 ∧ a0 = cls m55.term ∧ a1 = cls m56.term) ∨
    (q = 46 ∧ a0 = cls m55.term ∧ a1 = cls m57.term) ∨
    (q = 46 ∧ a0 = cls m56.term ∧ a1 = cls m57.term) ∨
    (q = 130 ∧ a0 = cls m107.term ∧ a1 = cls m105.term) ∨
    (q = 130 ∧ a0 = cls m107.term ∧ a1 = cls m104.term) ∨
    (q = 130 ∧ a0 = cls m105.term ∧ a1 = cls m104.term) ∨
    (q = 135 ∧ a0 = cls m55.term ∧ a1 = cls m56.term) ∨
    (q = 135 ∧ a0 = cls m55.term ∧ a1 = cls m57.term) ∨
    (q = 135 ∧ a0 = cls m56.term ∧ a1 = cls m57.term) ∨
    (q = 176 ∧ a0 = cls m55.term ∧ a1 = cls m56.term) ∨
    (q = 176 ∧ a0 = cls m55.term ∧ a1 = cls m57.term) ∨
    (q = 176 ∧ a0 = cls m56.term ∧ a1 = cls m57.term) ∨
    (q = 246 ∧ a0 = cls m55.term ∧ a1 = cls m56.term) ∨
    (q = 246 ∧ a0 = cls m55.term ∧ a1 = cls m57.term) ∨
    (q = 246 ∧ a0 = cls m56.term ∧ a1 = cls m57.term) := by
  rcases possibilities_NotEq h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inl ⟨hq, e0, e1⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inl ⟨hq, e0, e1⟩)
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0, e1⟩)))))))))))))))))

private theorem rowsA_OnlyOnce {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "OnlyOnce" [a0] q) :
    (q = 18 ∧ a0 = cls m254.term) ∨
    (q = 35 ∧ a0 = cls m255.term) ∨
    (q = 36 ∧ a0 = cls m256.term) ∨
    (q = 38 ∧ a0 = cls m257.term) ∨
    (q = 40 ∧ a0 = cls m259.term) ∨
    (q = 45 ∧ a0 = cls m260.term) ∨
    (q = 130 ∧ a0 = cls m261.term) ∨
    (q = 132 ∧ a0 = cls m263.term) ∨
    (q = 135 ∧ a0 = cls m264.term) ∨
    (q = 176 ∧ a0 = cls m265.term) ∨
    (q = 193 ∧ a0 = cls m266.term) ∨
    (q = 246 ∧ a0 = cls m268.term) := by
  rcases possibilities_OnlyOnce h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; exact Or.inl ⟨hq, e0⟩
  · injection hx with e0 hx; exact Or.inr (Or.inl ⟨hq, e0⟩)
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0⟩)))))))))))

private theorem law_Equality : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.Equality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Eq" [cls msg_x, cls msg_y] time_i) → (EqE sourceTheory.sig.equations msg_x msg_y)))))
  intro x_0 _ x_1 _ t_2
  rintro h_3
  rcases rowsA_Eq h_3 with ⟨rfl, e_4, e_5⟩ | ⟨rfl, e_6, e_7⟩ | ⟨rfl, e_8, e_9⟩ | ⟨rfl, e_10, e_11⟩ | ⟨rfl, e_12, e_13⟩ | ⟨rfl, e_14, e_15⟩ | ⟨rfl, e_16, e_17⟩ | ⟨rfl, e_18, e_19⟩ | ⟨rfl, e_20, e_21⟩ | ⟨rfl, e_22, e_23⟩ | ⟨rfl, e_24, e_25⟩ | ⟨rfl, e_26, e_27⟩ | ⟨rfl, e_28, e_29⟩ | ⟨rfl, e_30, e_31⟩ | ⟨rfl, e_32, e_33⟩ | ⟨rfl, e_34, e_35⟩ | ⟨rfl, e_36, e_37⟩ | ⟨rfl, e_38, e_39⟩ | ⟨rfl, e_40, e_41⟩ | ⟨rfl, e_42, e_43⟩ | ⟨rfl, e_44, e_45⟩ | ⟨rfl, e_46, e_47⟩ | ⟨rfl, e_48, e_49⟩ | ⟨rfl, e_50, e_51⟩ | ⟨rfl, e_52, e_53⟩
  · exact Msg.cls_eq_iff.mp ((e_4.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m232.term = rep.repr m233.term)).trans (rep.sound _)))).trans e_5.symm)
  · exact Msg.cls_eq_iff.mp ((e_6.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m234.term = rep.repr m233.term)).trans (rep.sound _)))).trans e_7.symm)
  · exact Msg.cls_eq_iff.mp ((e_8.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m235.term = rep.repr m233.term)).trans (rep.sound _)))).trans e_9.symm)
  · exact Msg.cls_eq_iff.mp ((e_10.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m236.term = rep.repr m233.term)).trans (rep.sound _)))).trans e_11.symm)
  · exact Msg.cls_eq_iff.mp ((e_12.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m237.term = rep.repr m233.term)).trans (rep.sound _)))).trans e_13.symm)
  · exact Msg.cls_eq_iff.mp ((e_14.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m238.term = rep.repr m233.term)).trans (rep.sound _)))).trans e_15.symm)
  · exact Msg.cls_eq_iff.mp ((e_16.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m239.term = rep.repr m233.term)).trans (rep.sound _)))).trans e_17.symm)
  · exact Msg.cls_eq_iff.mp (e_18.trans e_19.symm)
  · exact Msg.cls_eq_iff.mp (e_20.trans e_21.symm)
  · exact Msg.cls_eq_iff.mp ((e_22.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m240.term = rep.repr m233.term)).trans (rep.sound _)))).trans e_23.symm)
  · exact Msg.cls_eq_iff.mp ((e_24.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m241.term = rep.repr m233.term)).trans (rep.sound _)))).trans e_25.symm)
  · exact Msg.cls_eq_iff.mp ((e_26.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m242.term = rep.repr m233.term)).trans (rep.sound _)))).trans e_27.symm)
  · exact Msg.cls_eq_iff.mp ((e_28.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m243.term = rep.repr m233.term)).trans (rep.sound _)))).trans e_29.symm)
  · exact Msg.cls_eq_iff.mp ((e_30.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m241.term = rep.repr m233.term)).trans (rep.sound _)))).trans e_31.symm)
  · exact Msg.cls_eq_iff.mp ((e_32.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m242.term = rep.repr m233.term)).trans (rep.sound _)))).trans e_33.symm)
  · exact Msg.cls_eq_iff.mp ((e_34.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m244.term = rep.repr m233.term)).trans (rep.sound _)))).trans e_35.symm)
  · exact Msg.cls_eq_iff.mp (e_36.trans e_37.symm)
  · exact Msg.cls_eq_iff.mp (e_38.trans e_39.symm)
  · exact Msg.cls_eq_iff.mp ((e_40.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m245.term = rep.repr m233.term)).trans (rep.sound _)))).trans e_41.symm)
  · exact Msg.cls_eq_iff.mp ((e_42.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m246.term = rep.repr m233.term)).trans (rep.sound _)))).trans e_43.symm)
  · exact Msg.cls_eq_iff.mp ((e_44.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m247.term = rep.repr m233.term)).trans (rep.sound _)))).trans e_45.symm)
  · exact Msg.cls_eq_iff.mp ((e_46.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m248.term = rep.repr m233.term)).trans (rep.sound _)))).trans e_47.symm)
  · exact Msg.cls_eq_iff.mp (e_48.trans e_49.symm)
  · exact Msg.cls_eq_iff.mp (e_50.trans e_51.symm)
  · exact Msg.cls_eq_iff.mp (e_52.trans e_53.symm)

private theorem law_Inequality : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.Inequality.deep := by
  intro θ _
  change (¬ (∃ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x ∧ (∃ (time_i : Rat), (observed "NotEq" [cls msg_x, cls msg_x] time_i))))
  rintro ⟨x_55, _, t_56, h_57⟩
  rcases rowsA_NotEq h_57 with ⟨rfl, e_58, e_59⟩ | ⟨rfl, e_60, e_61⟩ | ⟨rfl, e_62, e_63⟩ | ⟨rfl, e_64, e_65⟩ | ⟨rfl, e_66, e_67⟩ | ⟨rfl, e_68, e_69⟩ | ⟨rfl, e_70, e_71⟩ | ⟨rfl, e_72, e_73⟩ | ⟨rfl, e_74, e_75⟩ | ⟨rfl, e_76, e_77⟩ | ⟨rfl, e_78, e_79⟩ | ⟨rfl, e_80, e_81⟩ | ⟨rfl, e_82, e_83⟩ | ⟨rfl, e_84, e_85⟩ | ⟨rfl, e_86, e_87⟩ | ⟨rfl, e_88, e_89⟩ | ⟨rfl, e_90, e_91⟩ | ⟨rfl, e_92, e_93⟩
  · exact absurd (e_58.symm.trans e_59) (distinctMessages m17.term m34.term (by decide +kernel))
  · exact absurd (e_60.symm.trans e_61) (distinctMessages m17.term m35.term (by decide +kernel))
  · exact absurd (e_62.symm.trans e_63) (distinctMessages m34.term m35.term (by decide +kernel))
  · exact absurd (e_64.symm.trans e_65) (distinctMessages m55.term m56.term (by decide +kernel))
  · exact absurd (e_66.symm.trans e_67) (distinctMessages m55.term m57.term (by decide +kernel))
  · exact absurd (e_68.symm.trans e_69) (distinctMessages m56.term m57.term (by decide +kernel))
  · exact absurd (e_70.symm.trans e_71) (distinctMessages m107.term m105.term (by decide +kernel))
  · exact absurd (e_72.symm.trans e_73) (distinctMessages m107.term m104.term (by decide +kernel))
  · exact absurd (e_74.symm.trans e_75) (distinctMessages m105.term m104.term (by decide +kernel))
  · exact absurd (e_76.symm.trans e_77) (distinctMessages m55.term m56.term (by decide +kernel))
  · exact absurd (e_78.symm.trans e_79) (distinctMessages m55.term m57.term (by decide +kernel))
  · exact absurd (e_80.symm.trans e_81) (distinctMessages m56.term m57.term (by decide +kernel))
  · exact absurd (e_82.symm.trans e_83) (distinctMessages m55.term m56.term (by decide +kernel))
  · exact absurd (e_84.symm.trans e_85) (distinctMessages m55.term m57.term (by decide +kernel))
  · exact absurd (e_86.symm.trans e_87) (distinctMessages m56.term m57.term (by decide +kernel))
  · exact absurd (e_88.symm.trans e_89) (distinctMessages m55.term m56.term (by decide +kernel))
  · exact absurd (e_90.symm.trans e_91) (distinctMessages m55.term m57.term (by decide +kernel))
  · exact absurd (e_92.symm.trans e_93) (distinctMessages m56.term m57.term (by decide +kernel))

private theorem law_OnlyOnce : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.OnlyOnce.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyOnce" [cls msg_x] time_i) ∧ (observed "OnlyOnce" [cls msg_x] time_j)) → (time_i = time_j)))))
  intro x_94 _ t_95 t_96
  rintro ⟨h_97, h_98⟩
  rcases rowsA_OnlyOnce h_97 with ⟨rfl, e_99⟩ | ⟨rfl, e_112⟩ | ⟨rfl, e_125⟩ | ⟨rfl, e_138⟩ | ⟨rfl, e_151⟩ | ⟨rfl, e_164⟩ | ⟨rfl, e_177⟩ | ⟨rfl, e_190⟩ | ⟨rfl, e_203⟩ | ⟨rfl, e_216⟩ | ⟨rfl, e_229⟩ | ⟨rfl, e_242⟩
  · rcases rowsA_OnlyOnce h_98 with ⟨rfl, e_100⟩ | ⟨rfl, e_101⟩ | ⟨rfl, e_102⟩ | ⟨rfl, e_103⟩ | ⟨rfl, e_104⟩ | ⟨rfl, e_105⟩ | ⟨rfl, e_106⟩ | ⟨rfl, e_107⟩ | ⟨rfl, e_108⟩ | ⟨rfl, e_109⟩ | ⟨rfl, e_110⟩ | ⟨rfl, e_111⟩
    · decide
    · exact absurd (e_99.symm.trans e_101) (distinctMessages m254.term m255.term (by decide +kernel))
    · exact absurd (e_99.symm.trans e_102) (distinctMessages m254.term m256.term (by decide +kernel))
    · exact absurd (e_99.symm.trans e_103) (distinctMessages m254.term m257.term (by decide +kernel))
    · exact absurd (e_99.symm.trans e_104) (distinctMessages m254.term m259.term (by decide +kernel))
    · exact absurd (e_99.symm.trans e_105) (distinctMessages m254.term m260.term (by decide +kernel))
    · exact absurd (e_99.symm.trans e_106) (distinctMessages m254.term m261.term (by decide +kernel))
    · exact absurd (e_99.symm.trans e_107) (distinctMessages m254.term m263.term (by decide +kernel))
    · exact absurd (e_99.symm.trans e_108) (distinctMessages m254.term m264.term (by decide +kernel))
    · exact absurd (e_99.symm.trans e_109) (distinctMessages m254.term m265.term (by decide +kernel))
    · exact absurd (e_99.symm.trans e_110) (distinctMessages m254.term m266.term (by decide +kernel))
    · exact absurd (e_99.symm.trans e_111) (distinctMessages m254.term m268.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_98 with ⟨rfl, e_113⟩ | ⟨rfl, e_114⟩ | ⟨rfl, e_115⟩ | ⟨rfl, e_116⟩ | ⟨rfl, e_117⟩ | ⟨rfl, e_118⟩ | ⟨rfl, e_119⟩ | ⟨rfl, e_120⟩ | ⟨rfl, e_121⟩ | ⟨rfl, e_122⟩ | ⟨rfl, e_123⟩ | ⟨rfl, e_124⟩
    · exact absurd (e_112.symm.trans e_113) (distinctMessages m255.term m254.term (by decide +kernel))
    · decide
    · exact absurd (e_112.symm.trans e_115) (distinctMessages m255.term m256.term (by decide +kernel))
    · exact absurd (e_112.symm.trans e_116) (distinctMessages m255.term m257.term (by decide +kernel))
    · exact absurd (e_112.symm.trans e_117) (distinctMessages m255.term m259.term (by decide +kernel))
    · exact absurd (e_112.symm.trans e_118) (distinctMessages m255.term m260.term (by decide +kernel))
    · exact absurd (e_112.symm.trans e_119) (distinctMessages m255.term m261.term (by decide +kernel))
    · exact absurd (e_112.symm.trans e_120) (distinctMessages m255.term m263.term (by decide +kernel))
    · exact absurd (e_112.symm.trans e_121) (distinctMessages m255.term m264.term (by decide +kernel))
    · exact absurd (e_112.symm.trans e_122) (distinctMessages m255.term m265.term (by decide +kernel))
    · exact absurd (e_112.symm.trans e_123) (distinctMessages m255.term m266.term (by decide +kernel))
    · exact absurd (e_112.symm.trans e_124) (distinctMessages m255.term m268.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_98 with ⟨rfl, e_126⟩ | ⟨rfl, e_127⟩ | ⟨rfl, e_128⟩ | ⟨rfl, e_129⟩ | ⟨rfl, e_130⟩ | ⟨rfl, e_131⟩ | ⟨rfl, e_132⟩ | ⟨rfl, e_133⟩ | ⟨rfl, e_134⟩ | ⟨rfl, e_135⟩ | ⟨rfl, e_136⟩ | ⟨rfl, e_137⟩
    · exact absurd (e_125.symm.trans e_126) (distinctMessages m256.term m254.term (by decide +kernel))
    · exact absurd (e_125.symm.trans e_127) (distinctMessages m256.term m255.term (by decide +kernel))
    · decide
    · exact absurd (e_125.symm.trans e_129) (distinctMessages m256.term m257.term (by decide +kernel))
    · exact absurd (e_125.symm.trans e_130) (distinctMessages m256.term m259.term (by decide +kernel))
    · exact absurd (e_125.symm.trans e_131) (distinctMessages m256.term m260.term (by decide +kernel))
    · exact absurd (e_125.symm.trans e_132) (distinctMessages m256.term m261.term (by decide +kernel))
    · exact absurd (e_125.symm.trans e_133) (distinctMessages m256.term m263.term (by decide +kernel))
    · exact absurd (e_125.symm.trans e_134) (distinctMessages m256.term m264.term (by decide +kernel))
    · exact absurd (e_125.symm.trans e_135) (distinctMessages m256.term m265.term (by decide +kernel))
    · exact absurd (e_125.symm.trans e_136) (distinctMessages m256.term m266.term (by decide +kernel))
    · exact absurd (e_125.symm.trans e_137) (distinctMessages m256.term m268.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_98 with ⟨rfl, e_139⟩ | ⟨rfl, e_140⟩ | ⟨rfl, e_141⟩ | ⟨rfl, e_142⟩ | ⟨rfl, e_143⟩ | ⟨rfl, e_144⟩ | ⟨rfl, e_145⟩ | ⟨rfl, e_146⟩ | ⟨rfl, e_147⟩ | ⟨rfl, e_148⟩ | ⟨rfl, e_149⟩ | ⟨rfl, e_150⟩
    · exact absurd (e_138.symm.trans e_139) (distinctMessages m257.term m254.term (by decide +kernel))
    · exact absurd (e_138.symm.trans e_140) (distinctMessages m257.term m255.term (by decide +kernel))
    · exact absurd (e_138.symm.trans e_141) (distinctMessages m257.term m256.term (by decide +kernel))
    · decide
    · exact absurd (e_138.symm.trans e_143) (distinctMessages m257.term m259.term (by decide +kernel))
    · exact absurd (e_138.symm.trans e_144) (distinctMessages m257.term m260.term (by decide +kernel))
    · exact absurd (e_138.symm.trans e_145) (distinctMessages m257.term m261.term (by decide +kernel))
    · exact absurd (e_138.symm.trans e_146) (distinctMessages m257.term m263.term (by decide +kernel))
    · exact absurd (e_138.symm.trans e_147) (distinctMessages m257.term m264.term (by decide +kernel))
    · exact absurd (e_138.symm.trans e_148) (distinctMessages m257.term m265.term (by decide +kernel))
    · exact absurd (e_138.symm.trans e_149) (distinctMessages m257.term m266.term (by decide +kernel))
    · exact absurd (e_138.symm.trans e_150) (distinctMessages m257.term m268.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_98 with ⟨rfl, e_152⟩ | ⟨rfl, e_153⟩ | ⟨rfl, e_154⟩ | ⟨rfl, e_155⟩ | ⟨rfl, e_156⟩ | ⟨rfl, e_157⟩ | ⟨rfl, e_158⟩ | ⟨rfl, e_159⟩ | ⟨rfl, e_160⟩ | ⟨rfl, e_161⟩ | ⟨rfl, e_162⟩ | ⟨rfl, e_163⟩
    · exact absurd (e_151.symm.trans e_152) (distinctMessages m259.term m254.term (by decide +kernel))
    · exact absurd (e_151.symm.trans e_153) (distinctMessages m259.term m255.term (by decide +kernel))
    · exact absurd (e_151.symm.trans e_154) (distinctMessages m259.term m256.term (by decide +kernel))
    · exact absurd (e_151.symm.trans e_155) (distinctMessages m259.term m257.term (by decide +kernel))
    · decide
    · exact absurd (e_151.symm.trans e_157) (distinctMessages m259.term m260.term (by decide +kernel))
    · exact absurd (e_151.symm.trans e_158) (distinctMessages m259.term m261.term (by decide +kernel))
    · exact absurd (e_151.symm.trans e_159) (distinctMessages m259.term m263.term (by decide +kernel))
    · exact absurd (e_151.symm.trans e_160) (distinctMessages m259.term m264.term (by decide +kernel))
    · exact absurd (e_151.symm.trans e_161) (distinctMessages m259.term m265.term (by decide +kernel))
    · exact absurd (e_151.symm.trans e_162) (distinctMessages m259.term m266.term (by decide +kernel))
    · exact absurd (e_151.symm.trans e_163) (distinctMessages m259.term m268.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_98 with ⟨rfl, e_165⟩ | ⟨rfl, e_166⟩ | ⟨rfl, e_167⟩ | ⟨rfl, e_168⟩ | ⟨rfl, e_169⟩ | ⟨rfl, e_170⟩ | ⟨rfl, e_171⟩ | ⟨rfl, e_172⟩ | ⟨rfl, e_173⟩ | ⟨rfl, e_174⟩ | ⟨rfl, e_175⟩ | ⟨rfl, e_176⟩
    · exact absurd (e_164.symm.trans e_165) (distinctMessages m260.term m254.term (by decide +kernel))
    · exact absurd (e_164.symm.trans e_166) (distinctMessages m260.term m255.term (by decide +kernel))
    · exact absurd (e_164.symm.trans e_167) (distinctMessages m260.term m256.term (by decide +kernel))
    · exact absurd (e_164.symm.trans e_168) (distinctMessages m260.term m257.term (by decide +kernel))
    · exact absurd (e_164.symm.trans e_169) (distinctMessages m260.term m259.term (by decide +kernel))
    · decide
    · exact absurd (e_164.symm.trans e_171) (distinctMessages m260.term m261.term (by decide +kernel))
    · exact absurd (e_164.symm.trans e_172) (distinctMessages m260.term m263.term (by decide +kernel))
    · exact absurd (e_164.symm.trans e_173) (distinctMessages m260.term m264.term (by decide +kernel))
    · exact absurd (e_164.symm.trans e_174) (distinctMessages m260.term m265.term (by decide +kernel))
    · exact absurd (e_164.symm.trans e_175) (distinctMessages m260.term m266.term (by decide +kernel))
    · exact absurd (e_164.symm.trans e_176) (distinctMessages m260.term m268.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_98 with ⟨rfl, e_178⟩ | ⟨rfl, e_179⟩ | ⟨rfl, e_180⟩ | ⟨rfl, e_181⟩ | ⟨rfl, e_182⟩ | ⟨rfl, e_183⟩ | ⟨rfl, e_184⟩ | ⟨rfl, e_185⟩ | ⟨rfl, e_186⟩ | ⟨rfl, e_187⟩ | ⟨rfl, e_188⟩ | ⟨rfl, e_189⟩
    · exact absurd (e_177.symm.trans e_178) (distinctMessages m261.term m254.term (by decide +kernel))
    · exact absurd (e_177.symm.trans e_179) (distinctMessages m261.term m255.term (by decide +kernel))
    · exact absurd (e_177.symm.trans e_180) (distinctMessages m261.term m256.term (by decide +kernel))
    · exact absurd (e_177.symm.trans e_181) (distinctMessages m261.term m257.term (by decide +kernel))
    · exact absurd (e_177.symm.trans e_182) (distinctMessages m261.term m259.term (by decide +kernel))
    · exact absurd (e_177.symm.trans e_183) (distinctMessages m261.term m260.term (by decide +kernel))
    · decide
    · exact absurd (e_177.symm.trans e_185) (distinctMessages m261.term m263.term (by decide +kernel))
    · exact absurd (e_177.symm.trans e_186) (distinctMessages m261.term m264.term (by decide +kernel))
    · exact absurd (e_177.symm.trans e_187) (distinctMessages m261.term m265.term (by decide +kernel))
    · exact absurd (e_177.symm.trans e_188) (distinctMessages m261.term m266.term (by decide +kernel))
    · exact absurd (e_177.symm.trans e_189) (distinctMessages m261.term m268.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_98 with ⟨rfl, e_191⟩ | ⟨rfl, e_192⟩ | ⟨rfl, e_193⟩ | ⟨rfl, e_194⟩ | ⟨rfl, e_195⟩ | ⟨rfl, e_196⟩ | ⟨rfl, e_197⟩ | ⟨rfl, e_198⟩ | ⟨rfl, e_199⟩ | ⟨rfl, e_200⟩ | ⟨rfl, e_201⟩ | ⟨rfl, e_202⟩
    · exact absurd (e_190.symm.trans e_191) (distinctMessages m263.term m254.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_192) (distinctMessages m263.term m255.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_193) (distinctMessages m263.term m256.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_194) (distinctMessages m263.term m257.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_195) (distinctMessages m263.term m259.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_196) (distinctMessages m263.term m260.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_197) (distinctMessages m263.term m261.term (by decide +kernel))
    · decide
    · exact absurd (e_190.symm.trans e_199) (distinctMessages m263.term m264.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_200) (distinctMessages m263.term m265.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_201) (distinctMessages m263.term m266.term (by decide +kernel))
    · exact absurd (e_190.symm.trans e_202) (distinctMessages m263.term m268.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_98 with ⟨rfl, e_204⟩ | ⟨rfl, e_205⟩ | ⟨rfl, e_206⟩ | ⟨rfl, e_207⟩ | ⟨rfl, e_208⟩ | ⟨rfl, e_209⟩ | ⟨rfl, e_210⟩ | ⟨rfl, e_211⟩ | ⟨rfl, e_212⟩ | ⟨rfl, e_213⟩ | ⟨rfl, e_214⟩ | ⟨rfl, e_215⟩
    · exact absurd (e_203.symm.trans e_204) (distinctMessages m264.term m254.term (by decide +kernel))
    · exact absurd (e_203.symm.trans e_205) (distinctMessages m264.term m255.term (by decide +kernel))
    · exact absurd (e_203.symm.trans e_206) (distinctMessages m264.term m256.term (by decide +kernel))
    · exact absurd (e_203.symm.trans e_207) (distinctMessages m264.term m257.term (by decide +kernel))
    · exact absurd (e_203.symm.trans e_208) (distinctMessages m264.term m259.term (by decide +kernel))
    · exact absurd (e_203.symm.trans e_209) (distinctMessages m264.term m260.term (by decide +kernel))
    · exact absurd (e_203.symm.trans e_210) (distinctMessages m264.term m261.term (by decide +kernel))
    · exact absurd (e_203.symm.trans e_211) (distinctMessages m264.term m263.term (by decide +kernel))
    · decide
    · exact absurd (e_203.symm.trans e_213) (distinctMessages m264.term m265.term (by decide +kernel))
    · exact absurd (e_203.symm.trans e_214) (distinctMessages m264.term m266.term (by decide +kernel))
    · exact absurd (e_203.symm.trans e_215) (distinctMessages m264.term m268.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_98 with ⟨rfl, e_217⟩ | ⟨rfl, e_218⟩ | ⟨rfl, e_219⟩ | ⟨rfl, e_220⟩ | ⟨rfl, e_221⟩ | ⟨rfl, e_222⟩ | ⟨rfl, e_223⟩ | ⟨rfl, e_224⟩ | ⟨rfl, e_225⟩ | ⟨rfl, e_226⟩ | ⟨rfl, e_227⟩ | ⟨rfl, e_228⟩
    · exact absurd (e_216.symm.trans e_217) (distinctMessages m265.term m254.term (by decide +kernel))
    · exact absurd (e_216.symm.trans e_218) (distinctMessages m265.term m255.term (by decide +kernel))
    · exact absurd (e_216.symm.trans e_219) (distinctMessages m265.term m256.term (by decide +kernel))
    · exact absurd (e_216.symm.trans e_220) (distinctMessages m265.term m257.term (by decide +kernel))
    · exact absurd (e_216.symm.trans e_221) (distinctMessages m265.term m259.term (by decide +kernel))
    · exact absurd (e_216.symm.trans e_222) (distinctMessages m265.term m260.term (by decide +kernel))
    · exact absurd (e_216.symm.trans e_223) (distinctMessages m265.term m261.term (by decide +kernel))
    · exact absurd (e_216.symm.trans e_224) (distinctMessages m265.term m263.term (by decide +kernel))
    · exact absurd (e_216.symm.trans e_225) (distinctMessages m265.term m264.term (by decide +kernel))
    · decide
    · exact absurd (e_216.symm.trans e_227) (distinctMessages m265.term m266.term (by decide +kernel))
    · exact absurd (e_216.symm.trans e_228) (distinctMessages m265.term m268.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_98 with ⟨rfl, e_230⟩ | ⟨rfl, e_231⟩ | ⟨rfl, e_232⟩ | ⟨rfl, e_233⟩ | ⟨rfl, e_234⟩ | ⟨rfl, e_235⟩ | ⟨rfl, e_236⟩ | ⟨rfl, e_237⟩ | ⟨rfl, e_238⟩ | ⟨rfl, e_239⟩ | ⟨rfl, e_240⟩ | ⟨rfl, e_241⟩
    · exact absurd (e_229.symm.trans e_230) (distinctMessages m266.term m254.term (by decide +kernel))
    · exact absurd (e_229.symm.trans e_231) (distinctMessages m266.term m255.term (by decide +kernel))
    · exact absurd (e_229.symm.trans e_232) (distinctMessages m266.term m256.term (by decide +kernel))
    · exact absurd (e_229.symm.trans e_233) (distinctMessages m266.term m257.term (by decide +kernel))
    · exact absurd (e_229.symm.trans e_234) (distinctMessages m266.term m259.term (by decide +kernel))
    · exact absurd (e_229.symm.trans e_235) (distinctMessages m266.term m260.term (by decide +kernel))
    · exact absurd (e_229.symm.trans e_236) (distinctMessages m266.term m261.term (by decide +kernel))
    · exact absurd (e_229.symm.trans e_237) (distinctMessages m266.term m263.term (by decide +kernel))
    · exact absurd (e_229.symm.trans e_238) (distinctMessages m266.term m264.term (by decide +kernel))
    · exact absurd (e_229.symm.trans e_239) (distinctMessages m266.term m265.term (by decide +kernel))
    · decide
    · exact absurd (e_229.symm.trans e_241) (distinctMessages m266.term m268.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_98 with ⟨rfl, e_243⟩ | ⟨rfl, e_244⟩ | ⟨rfl, e_245⟩ | ⟨rfl, e_246⟩ | ⟨rfl, e_247⟩ | ⟨rfl, e_248⟩ | ⟨rfl, e_249⟩ | ⟨rfl, e_250⟩ | ⟨rfl, e_251⟩ | ⟨rfl, e_252⟩ | ⟨rfl, e_253⟩ | ⟨rfl, e_254⟩
    · exact absurd (e_242.symm.trans e_243) (distinctMessages m268.term m254.term (by decide +kernel))
    · exact absurd (e_242.symm.trans e_244) (distinctMessages m268.term m255.term (by decide +kernel))
    · exact absurd (e_242.symm.trans e_245) (distinctMessages m268.term m256.term (by decide +kernel))
    · exact absurd (e_242.symm.trans e_246) (distinctMessages m268.term m257.term (by decide +kernel))
    · exact absurd (e_242.symm.trans e_247) (distinctMessages m268.term m259.term (by decide +kernel))
    · exact absurd (e_242.symm.trans e_248) (distinctMessages m268.term m260.term (by decide +kernel))
    · exact absurd (e_242.symm.trans e_249) (distinctMessages m268.term m261.term (by decide +kernel))
    · exact absurd (e_242.symm.trans e_250) (distinctMessages m268.term m263.term (by decide +kernel))
    · exact absurd (e_242.symm.trans e_251) (distinctMessages m268.term m264.term (by decide +kernel))
    · exact absurd (e_242.symm.trans e_252) (distinctMessages m268.term m265.term (by decide +kernel))
    · exact absurd (e_242.symm.trans e_253) (distinctMessages m268.term m266.term (by decide +kernel))
    · decide

private theorem law_TypesDistinct : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.TypesDistinct.deep := by
  intro θ _
  change (∀ (msg_type1 : Message), InDomain sourceTheory.sig .msg msg_type1 → (∀ (msg_type2 : Message), InDomain sourceTheory.sig .msg msg_type2 → (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "IsType" [cls msg_type1, cls msg_A] time_i) ∧ (observed "IsType" [cls msg_type2, cls msg_A] time_j)) → (EqE sourceTheory.sig.equations msg_type1 msg_type2)))))))
  intro x_255 _ x_256 _ x_257 _ t_258 t_259
  rintro ⟨h_260, h_261⟩
  rcases rowsA_IsType h_260 with ⟨rfl, e_262, e_263⟩ | ⟨rfl, e_314, e_315⟩ | ⟨rfl, e_366, e_367⟩ | ⟨rfl, e_418, e_419⟩ | ⟨rfl, e_470, e_471⟩ | ⟨rfl, e_522, e_523⟩ | ⟨rfl, e_574, e_575⟩ | ⟨rfl, e_626, e_627⟩ | ⟨rfl, e_678, e_679⟩ | ⟨rfl, e_730, e_731⟩ | ⟨rfl, e_782, e_783⟩ | ⟨rfl, e_834, e_835⟩ | ⟨rfl, e_886, e_887⟩ | ⟨rfl, e_938, e_939⟩ | ⟨rfl, e_990, e_991⟩ | ⟨rfl, e_1042, e_1043⟩ | ⟨rfl, e_1094, e_1095⟩ | ⟨rfl, e_1146, e_1147⟩ | ⟨rfl, e_1198, e_1199⟩ | ⟨rfl, e_1250, e_1251⟩ | ⟨rfl, e_1302, e_1303⟩ | ⟨rfl, e_1354, e_1355⟩ | ⟨rfl, e_1406, e_1407⟩ | ⟨rfl, e_1458, e_1459⟩ | ⟨rfl, e_1510, e_1511⟩
  · rcases rowsA_IsType h_261 with ⟨rfl, e_264, e_265⟩ | ⟨rfl, e_266, e_267⟩ | ⟨rfl, e_268, e_269⟩ | ⟨rfl, e_270, e_271⟩ | ⟨rfl, e_272, e_273⟩ | ⟨rfl, e_274, e_275⟩ | ⟨rfl, e_276, e_277⟩ | ⟨rfl, e_278, e_279⟩ | ⟨rfl, e_280, e_281⟩ | ⟨rfl, e_282, e_283⟩ | ⟨rfl, e_284, e_285⟩ | ⟨rfl, e_286, e_287⟩ | ⟨rfl, e_288, e_289⟩ | ⟨rfl, e_290, e_291⟩ | ⟨rfl, e_292, e_293⟩ | ⟨rfl, e_294, e_295⟩ | ⟨rfl, e_296, e_297⟩ | ⟨rfl, e_298, e_299⟩ | ⟨rfl, e_300, e_301⟩ | ⟨rfl, e_302, e_303⟩ | ⟨rfl, e_304, e_305⟩ | ⟨rfl, e_306, e_307⟩ | ⟨rfl, e_308, e_309⟩ | ⟨rfl, e_310, e_311⟩ | ⟨rfl, e_312, e_313⟩
    · exact Msg.cls_eq_iff.mp (e_262.trans e_264.symm)
    · exact absurd (e_263.symm.trans e_267) (distinctMessages m2.term m4.term (by decide +kernel))
    · exact absurd (e_263.symm.trans e_269) (distinctMessages m2.term m17.term (by decide +kernel))
    · exact absurd (e_263.symm.trans e_271) (distinctMessages m2.term m34.term (by decide +kernel))
    · exact absurd (e_263.symm.trans e_273) (distinctMessages m2.term m35.term (by decide +kernel))
    · exact absurd (e_263.symm.trans e_275) (distinctMessages m2.term m252.term (by decide +kernel))
    · exact absurd (e_263.symm.trans e_277) (distinctMessages m2.term m55.term (by decide +kernel))
    · exact absurd (e_263.symm.trans e_279) (distinctMessages m2.term m56.term (by decide +kernel))
    · exact absurd (e_263.symm.trans e_281) (distinctMessages m2.term m57.term (by decide +kernel))
    · exact absurd (e_263.symm.trans e_283) (distinctMessages m2.term m55.term (by decide +kernel))
    · exact absurd (e_263.symm.trans e_285) (distinctMessages m2.term m56.term (by decide +kernel))
    · exact absurd (e_263.symm.trans e_287) (distinctMessages m2.term m57.term (by decide +kernel))
    · exact absurd (e_263.symm.trans e_289) (distinctMessages m2.term m107.term (by decide +kernel))
    · exact absurd (e_263.symm.trans e_291) (distinctMessages m2.term m105.term (by decide +kernel))
    · exact absurd (e_263.symm.trans e_293) (distinctMessages m2.term m104.term (by decide +kernel))
    · exact absurd (e_263.symm.trans e_295) (distinctMessages m2.term m55.term (by decide +kernel))
    · exact absurd (e_263.symm.trans e_297) (distinctMessages m2.term m56.term (by decide +kernel))
    · exact absurd (e_263.symm.trans e_299) (distinctMessages m2.term m57.term (by decide +kernel))
    · exact absurd (e_263.symm.trans e_301) (distinctMessages m2.term m55.term (by decide +kernel))
    · exact absurd (e_263.symm.trans e_303) (distinctMessages m2.term m56.term (by decide +kernel))
    · exact absurd (e_263.symm.trans e_305) (distinctMessages m2.term m57.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_262.trans e_306.symm)
    · exact absurd (e_263.symm.trans e_309) (distinctMessages m2.term m55.term (by decide +kernel))
    · exact absurd (e_263.symm.trans e_311) (distinctMessages m2.term m56.term (by decide +kernel))
    · exact absurd (e_263.symm.trans e_313) (distinctMessages m2.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_261 with ⟨rfl, e_316, e_317⟩ | ⟨rfl, e_318, e_319⟩ | ⟨rfl, e_320, e_321⟩ | ⟨rfl, e_322, e_323⟩ | ⟨rfl, e_324, e_325⟩ | ⟨rfl, e_326, e_327⟩ | ⟨rfl, e_328, e_329⟩ | ⟨rfl, e_330, e_331⟩ | ⟨rfl, e_332, e_333⟩ | ⟨rfl, e_334, e_335⟩ | ⟨rfl, e_336, e_337⟩ | ⟨rfl, e_338, e_339⟩ | ⟨rfl, e_340, e_341⟩ | ⟨rfl, e_342, e_343⟩ | ⟨rfl, e_344, e_345⟩ | ⟨rfl, e_346, e_347⟩ | ⟨rfl, e_348, e_349⟩ | ⟨rfl, e_350, e_351⟩ | ⟨rfl, e_352, e_353⟩ | ⟨rfl, e_354, e_355⟩ | ⟨rfl, e_356, e_357⟩ | ⟨rfl, e_358, e_359⟩ | ⟨rfl, e_360, e_361⟩ | ⟨rfl, e_362, e_363⟩ | ⟨rfl, e_364, e_365⟩
    · exact absurd (e_315.symm.trans e_317) (distinctMessages m4.term m2.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_314.trans e_318.symm)
    · exact absurd (e_315.symm.trans e_321) (distinctMessages m4.term m17.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_323) (distinctMessages m4.term m34.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_325) (distinctMessages m4.term m35.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_327) (distinctMessages m4.term m252.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_329) (distinctMessages m4.term m55.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_331) (distinctMessages m4.term m56.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_333) (distinctMessages m4.term m57.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_335) (distinctMessages m4.term m55.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_337) (distinctMessages m4.term m56.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_339) (distinctMessages m4.term m57.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_341) (distinctMessages m4.term m107.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_343) (distinctMessages m4.term m105.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_345) (distinctMessages m4.term m104.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_347) (distinctMessages m4.term m55.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_349) (distinctMessages m4.term m56.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_351) (distinctMessages m4.term m57.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_353) (distinctMessages m4.term m55.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_355) (distinctMessages m4.term m56.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_357) (distinctMessages m4.term m57.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_359) (distinctMessages m4.term m2.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_361) (distinctMessages m4.term m55.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_363) (distinctMessages m4.term m56.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_365) (distinctMessages m4.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_261 with ⟨rfl, e_368, e_369⟩ | ⟨rfl, e_370, e_371⟩ | ⟨rfl, e_372, e_373⟩ | ⟨rfl, e_374, e_375⟩ | ⟨rfl, e_376, e_377⟩ | ⟨rfl, e_378, e_379⟩ | ⟨rfl, e_380, e_381⟩ | ⟨rfl, e_382, e_383⟩ | ⟨rfl, e_384, e_385⟩ | ⟨rfl, e_386, e_387⟩ | ⟨rfl, e_388, e_389⟩ | ⟨rfl, e_390, e_391⟩ | ⟨rfl, e_392, e_393⟩ | ⟨rfl, e_394, e_395⟩ | ⟨rfl, e_396, e_397⟩ | ⟨rfl, e_398, e_399⟩ | ⟨rfl, e_400, e_401⟩ | ⟨rfl, e_402, e_403⟩ | ⟨rfl, e_404, e_405⟩ | ⟨rfl, e_406, e_407⟩ | ⟨rfl, e_408, e_409⟩ | ⟨rfl, e_410, e_411⟩ | ⟨rfl, e_412, e_413⟩ | ⟨rfl, e_414, e_415⟩ | ⟨rfl, e_416, e_417⟩
    · exact absurd (e_367.symm.trans e_369) (distinctMessages m17.term m2.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_371) (distinctMessages m17.term m4.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_366.trans e_372.symm)
    · exact absurd (e_367.symm.trans e_375) (distinctMessages m17.term m34.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_377) (distinctMessages m17.term m35.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_379) (distinctMessages m17.term m252.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_381) (distinctMessages m17.term m55.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_383) (distinctMessages m17.term m56.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_385) (distinctMessages m17.term m57.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_387) (distinctMessages m17.term m55.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_389) (distinctMessages m17.term m56.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_391) (distinctMessages m17.term m57.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_393) (distinctMessages m17.term m107.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_395) (distinctMessages m17.term m105.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_397) (distinctMessages m17.term m104.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_399) (distinctMessages m17.term m55.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_401) (distinctMessages m17.term m56.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_403) (distinctMessages m17.term m57.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_405) (distinctMessages m17.term m55.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_407) (distinctMessages m17.term m56.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_409) (distinctMessages m17.term m57.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_411) (distinctMessages m17.term m2.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_413) (distinctMessages m17.term m55.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_415) (distinctMessages m17.term m56.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_417) (distinctMessages m17.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_261 with ⟨rfl, e_420, e_421⟩ | ⟨rfl, e_422, e_423⟩ | ⟨rfl, e_424, e_425⟩ | ⟨rfl, e_426, e_427⟩ | ⟨rfl, e_428, e_429⟩ | ⟨rfl, e_430, e_431⟩ | ⟨rfl, e_432, e_433⟩ | ⟨rfl, e_434, e_435⟩ | ⟨rfl, e_436, e_437⟩ | ⟨rfl, e_438, e_439⟩ | ⟨rfl, e_440, e_441⟩ | ⟨rfl, e_442, e_443⟩ | ⟨rfl, e_444, e_445⟩ | ⟨rfl, e_446, e_447⟩ | ⟨rfl, e_448, e_449⟩ | ⟨rfl, e_450, e_451⟩ | ⟨rfl, e_452, e_453⟩ | ⟨rfl, e_454, e_455⟩ | ⟨rfl, e_456, e_457⟩ | ⟨rfl, e_458, e_459⟩ | ⟨rfl, e_460, e_461⟩ | ⟨rfl, e_462, e_463⟩ | ⟨rfl, e_464, e_465⟩ | ⟨rfl, e_466, e_467⟩ | ⟨rfl, e_468, e_469⟩
    · exact absurd (e_419.symm.trans e_421) (distinctMessages m34.term m2.term (by decide +kernel))
    · exact absurd (e_419.symm.trans e_423) (distinctMessages m34.term m4.term (by decide +kernel))
    · exact absurd (e_419.symm.trans e_425) (distinctMessages m34.term m17.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_418.trans e_426.symm)
    · exact absurd (e_419.symm.trans e_429) (distinctMessages m34.term m35.term (by decide +kernel))
    · exact absurd (e_419.symm.trans e_431) (distinctMessages m34.term m252.term (by decide +kernel))
    · exact absurd (e_419.symm.trans e_433) (distinctMessages m34.term m55.term (by decide +kernel))
    · exact absurd (e_419.symm.trans e_435) (distinctMessages m34.term m56.term (by decide +kernel))
    · exact absurd (e_419.symm.trans e_437) (distinctMessages m34.term m57.term (by decide +kernel))
    · exact absurd (e_419.symm.trans e_439) (distinctMessages m34.term m55.term (by decide +kernel))
    · exact absurd (e_419.symm.trans e_441) (distinctMessages m34.term m56.term (by decide +kernel))
    · exact absurd (e_419.symm.trans e_443) (distinctMessages m34.term m57.term (by decide +kernel))
    · exact absurd (e_419.symm.trans e_445) (distinctMessages m34.term m107.term (by decide +kernel))
    · exact absurd (e_419.symm.trans e_447) (distinctMessages m34.term m105.term (by decide +kernel))
    · exact absurd (e_419.symm.trans e_449) (distinctMessages m34.term m104.term (by decide +kernel))
    · exact absurd (e_419.symm.trans e_451) (distinctMessages m34.term m55.term (by decide +kernel))
    · exact absurd (e_419.symm.trans e_453) (distinctMessages m34.term m56.term (by decide +kernel))
    · exact absurd (e_419.symm.trans e_455) (distinctMessages m34.term m57.term (by decide +kernel))
    · exact absurd (e_419.symm.trans e_457) (distinctMessages m34.term m55.term (by decide +kernel))
    · exact absurd (e_419.symm.trans e_459) (distinctMessages m34.term m56.term (by decide +kernel))
    · exact absurd (e_419.symm.trans e_461) (distinctMessages m34.term m57.term (by decide +kernel))
    · exact absurd (e_419.symm.trans e_463) (distinctMessages m34.term m2.term (by decide +kernel))
    · exact absurd (e_419.symm.trans e_465) (distinctMessages m34.term m55.term (by decide +kernel))
    · exact absurd (e_419.symm.trans e_467) (distinctMessages m34.term m56.term (by decide +kernel))
    · exact absurd (e_419.symm.trans e_469) (distinctMessages m34.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_261 with ⟨rfl, e_472, e_473⟩ | ⟨rfl, e_474, e_475⟩ | ⟨rfl, e_476, e_477⟩ | ⟨rfl, e_478, e_479⟩ | ⟨rfl, e_480, e_481⟩ | ⟨rfl, e_482, e_483⟩ | ⟨rfl, e_484, e_485⟩ | ⟨rfl, e_486, e_487⟩ | ⟨rfl, e_488, e_489⟩ | ⟨rfl, e_490, e_491⟩ | ⟨rfl, e_492, e_493⟩ | ⟨rfl, e_494, e_495⟩ | ⟨rfl, e_496, e_497⟩ | ⟨rfl, e_498, e_499⟩ | ⟨rfl, e_500, e_501⟩ | ⟨rfl, e_502, e_503⟩ | ⟨rfl, e_504, e_505⟩ | ⟨rfl, e_506, e_507⟩ | ⟨rfl, e_508, e_509⟩ | ⟨rfl, e_510, e_511⟩ | ⟨rfl, e_512, e_513⟩ | ⟨rfl, e_514, e_515⟩ | ⟨rfl, e_516, e_517⟩ | ⟨rfl, e_518, e_519⟩ | ⟨rfl, e_520, e_521⟩
    · exact absurd (e_471.symm.trans e_473) (distinctMessages m35.term m2.term (by decide +kernel))
    · exact absurd (e_471.symm.trans e_475) (distinctMessages m35.term m4.term (by decide +kernel))
    · exact absurd (e_471.symm.trans e_477) (distinctMessages m35.term m17.term (by decide +kernel))
    · exact absurd (e_471.symm.trans e_479) (distinctMessages m35.term m34.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_470.trans e_480.symm)
    · exact absurd (e_471.symm.trans e_483) (distinctMessages m35.term m252.term (by decide +kernel))
    · exact absurd (e_471.symm.trans e_485) (distinctMessages m35.term m55.term (by decide +kernel))
    · exact absurd (e_471.symm.trans e_487) (distinctMessages m35.term m56.term (by decide +kernel))
    · exact absurd (e_471.symm.trans e_489) (distinctMessages m35.term m57.term (by decide +kernel))
    · exact absurd (e_471.symm.trans e_491) (distinctMessages m35.term m55.term (by decide +kernel))
    · exact absurd (e_471.symm.trans e_493) (distinctMessages m35.term m56.term (by decide +kernel))
    · exact absurd (e_471.symm.trans e_495) (distinctMessages m35.term m57.term (by decide +kernel))
    · exact absurd (e_471.symm.trans e_497) (distinctMessages m35.term m107.term (by decide +kernel))
    · exact absurd (e_471.symm.trans e_499) (distinctMessages m35.term m105.term (by decide +kernel))
    · exact absurd (e_471.symm.trans e_501) (distinctMessages m35.term m104.term (by decide +kernel))
    · exact absurd (e_471.symm.trans e_503) (distinctMessages m35.term m55.term (by decide +kernel))
    · exact absurd (e_471.symm.trans e_505) (distinctMessages m35.term m56.term (by decide +kernel))
    · exact absurd (e_471.symm.trans e_507) (distinctMessages m35.term m57.term (by decide +kernel))
    · exact absurd (e_471.symm.trans e_509) (distinctMessages m35.term m55.term (by decide +kernel))
    · exact absurd (e_471.symm.trans e_511) (distinctMessages m35.term m56.term (by decide +kernel))
    · exact absurd (e_471.symm.trans e_513) (distinctMessages m35.term m57.term (by decide +kernel))
    · exact absurd (e_471.symm.trans e_515) (distinctMessages m35.term m2.term (by decide +kernel))
    · exact absurd (e_471.symm.trans e_517) (distinctMessages m35.term m55.term (by decide +kernel))
    · exact absurd (e_471.symm.trans e_519) (distinctMessages m35.term m56.term (by decide +kernel))
    · exact absurd (e_471.symm.trans e_521) (distinctMessages m35.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_261 with ⟨rfl, e_524, e_525⟩ | ⟨rfl, e_526, e_527⟩ | ⟨rfl, e_528, e_529⟩ | ⟨rfl, e_530, e_531⟩ | ⟨rfl, e_532, e_533⟩ | ⟨rfl, e_534, e_535⟩ | ⟨rfl, e_536, e_537⟩ | ⟨rfl, e_538, e_539⟩ | ⟨rfl, e_540, e_541⟩ | ⟨rfl, e_542, e_543⟩ | ⟨rfl, e_544, e_545⟩ | ⟨rfl, e_546, e_547⟩ | ⟨rfl, e_548, e_549⟩ | ⟨rfl, e_550, e_551⟩ | ⟨rfl, e_552, e_553⟩ | ⟨rfl, e_554, e_555⟩ | ⟨rfl, e_556, e_557⟩ | ⟨rfl, e_558, e_559⟩ | ⟨rfl, e_560, e_561⟩ | ⟨rfl, e_562, e_563⟩ | ⟨rfl, e_564, e_565⟩ | ⟨rfl, e_566, e_567⟩ | ⟨rfl, e_568, e_569⟩ | ⟨rfl, e_570, e_571⟩ | ⟨rfl, e_572, e_573⟩
    · exact absurd (e_523.symm.trans e_525) (distinctMessages m252.term m2.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_527) (distinctMessages m252.term m4.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_529) (distinctMessages m252.term m17.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_531) (distinctMessages m252.term m34.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_533) (distinctMessages m252.term m35.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_522.trans e_534.symm)
    · exact absurd (e_523.symm.trans e_537) (distinctMessages m252.term m55.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_539) (distinctMessages m252.term m56.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_541) (distinctMessages m252.term m57.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_543) (distinctMessages m252.term m55.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_545) (distinctMessages m252.term m56.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_547) (distinctMessages m252.term m57.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_549) (distinctMessages m252.term m107.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_551) (distinctMessages m252.term m105.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_553) (distinctMessages m252.term m104.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_555) (distinctMessages m252.term m55.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_557) (distinctMessages m252.term m56.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_559) (distinctMessages m252.term m57.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_561) (distinctMessages m252.term m55.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_563) (distinctMessages m252.term m56.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_565) (distinctMessages m252.term m57.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_567) (distinctMessages m252.term m2.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_569) (distinctMessages m252.term m55.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_571) (distinctMessages m252.term m56.term (by decide +kernel))
    · exact absurd (e_523.symm.trans e_573) (distinctMessages m252.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_261 with ⟨rfl, e_576, e_577⟩ | ⟨rfl, e_578, e_579⟩ | ⟨rfl, e_580, e_581⟩ | ⟨rfl, e_582, e_583⟩ | ⟨rfl, e_584, e_585⟩ | ⟨rfl, e_586, e_587⟩ | ⟨rfl, e_588, e_589⟩ | ⟨rfl, e_590, e_591⟩ | ⟨rfl, e_592, e_593⟩ | ⟨rfl, e_594, e_595⟩ | ⟨rfl, e_596, e_597⟩ | ⟨rfl, e_598, e_599⟩ | ⟨rfl, e_600, e_601⟩ | ⟨rfl, e_602, e_603⟩ | ⟨rfl, e_604, e_605⟩ | ⟨rfl, e_606, e_607⟩ | ⟨rfl, e_608, e_609⟩ | ⟨rfl, e_610, e_611⟩ | ⟨rfl, e_612, e_613⟩ | ⟨rfl, e_614, e_615⟩ | ⟨rfl, e_616, e_617⟩ | ⟨rfl, e_618, e_619⟩ | ⟨rfl, e_620, e_621⟩ | ⟨rfl, e_622, e_623⟩ | ⟨rfl, e_624, e_625⟩
    · exact absurd (e_575.symm.trans e_577) (distinctMessages m55.term m2.term (by decide +kernel))
    · exact absurd (e_575.symm.trans e_579) (distinctMessages m55.term m4.term (by decide +kernel))
    · exact absurd (e_575.symm.trans e_581) (distinctMessages m55.term m17.term (by decide +kernel))
    · exact absurd (e_575.symm.trans e_583) (distinctMessages m55.term m34.term (by decide +kernel))
    · exact absurd (e_575.symm.trans e_585) (distinctMessages m55.term m35.term (by decide +kernel))
    · exact absurd (e_575.symm.trans e_587) (distinctMessages m55.term m252.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_574.trans e_588.symm)
    · exact absurd (e_575.symm.trans e_591) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_575.symm.trans e_593) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_574.trans e_594.symm)
    · exact absurd (e_575.symm.trans e_597) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_575.symm.trans e_599) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact absurd (e_575.symm.trans e_601) (distinctMessages m55.term m107.term (by decide +kernel))
    · exact absurd (e_575.symm.trans e_603) (distinctMessages m55.term m105.term (by decide +kernel))
    · exact absurd (e_575.symm.trans e_605) (distinctMessages m55.term m104.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_574.trans e_606.symm)
    · exact absurd (e_575.symm.trans e_609) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_575.symm.trans e_611) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_574.trans e_612.symm)
    · exact absurd (e_575.symm.trans e_615) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_575.symm.trans e_617) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact absurd (e_575.symm.trans e_619) (distinctMessages m55.term m2.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_574.trans e_620.symm)
    · exact absurd (e_575.symm.trans e_623) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_575.symm.trans e_625) (distinctMessages m55.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_261 with ⟨rfl, e_628, e_629⟩ | ⟨rfl, e_630, e_631⟩ | ⟨rfl, e_632, e_633⟩ | ⟨rfl, e_634, e_635⟩ | ⟨rfl, e_636, e_637⟩ | ⟨rfl, e_638, e_639⟩ | ⟨rfl, e_640, e_641⟩ | ⟨rfl, e_642, e_643⟩ | ⟨rfl, e_644, e_645⟩ | ⟨rfl, e_646, e_647⟩ | ⟨rfl, e_648, e_649⟩ | ⟨rfl, e_650, e_651⟩ | ⟨rfl, e_652, e_653⟩ | ⟨rfl, e_654, e_655⟩ | ⟨rfl, e_656, e_657⟩ | ⟨rfl, e_658, e_659⟩ | ⟨rfl, e_660, e_661⟩ | ⟨rfl, e_662, e_663⟩ | ⟨rfl, e_664, e_665⟩ | ⟨rfl, e_666, e_667⟩ | ⟨rfl, e_668, e_669⟩ | ⟨rfl, e_670, e_671⟩ | ⟨rfl, e_672, e_673⟩ | ⟨rfl, e_674, e_675⟩ | ⟨rfl, e_676, e_677⟩
    · exact absurd (e_627.symm.trans e_629) (distinctMessages m56.term m2.term (by decide +kernel))
    · exact absurd (e_627.symm.trans e_631) (distinctMessages m56.term m4.term (by decide +kernel))
    · exact absurd (e_627.symm.trans e_633) (distinctMessages m56.term m17.term (by decide +kernel))
    · exact absurd (e_627.symm.trans e_635) (distinctMessages m56.term m34.term (by decide +kernel))
    · exact absurd (e_627.symm.trans e_637) (distinctMessages m56.term m35.term (by decide +kernel))
    · exact absurd (e_627.symm.trans e_639) (distinctMessages m56.term m252.term (by decide +kernel))
    · exact absurd (e_627.symm.trans e_641) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_626.trans e_642.symm)
    · exact absurd (e_627.symm.trans e_645) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_627.symm.trans e_647) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_626.trans e_648.symm)
    · exact absurd (e_627.symm.trans e_651) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_627.symm.trans e_653) (distinctMessages m56.term m107.term (by decide +kernel))
    · exact absurd (e_627.symm.trans e_655) (distinctMessages m56.term m105.term (by decide +kernel))
    · exact absurd (e_627.symm.trans e_657) (distinctMessages m56.term m104.term (by decide +kernel))
    · exact absurd (e_627.symm.trans e_659) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_626.trans e_660.symm)
    · exact absurd (e_627.symm.trans e_663) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_627.symm.trans e_665) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_626.trans e_666.symm)
    · exact absurd (e_627.symm.trans e_669) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_627.symm.trans e_671) (distinctMessages m56.term m2.term (by decide +kernel))
    · exact absurd (e_627.symm.trans e_673) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_626.trans e_674.symm)
    · exact absurd (e_627.symm.trans e_677) (distinctMessages m56.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_261 with ⟨rfl, e_680, e_681⟩ | ⟨rfl, e_682, e_683⟩ | ⟨rfl, e_684, e_685⟩ | ⟨rfl, e_686, e_687⟩ | ⟨rfl, e_688, e_689⟩ | ⟨rfl, e_690, e_691⟩ | ⟨rfl, e_692, e_693⟩ | ⟨rfl, e_694, e_695⟩ | ⟨rfl, e_696, e_697⟩ | ⟨rfl, e_698, e_699⟩ | ⟨rfl, e_700, e_701⟩ | ⟨rfl, e_702, e_703⟩ | ⟨rfl, e_704, e_705⟩ | ⟨rfl, e_706, e_707⟩ | ⟨rfl, e_708, e_709⟩ | ⟨rfl, e_710, e_711⟩ | ⟨rfl, e_712, e_713⟩ | ⟨rfl, e_714, e_715⟩ | ⟨rfl, e_716, e_717⟩ | ⟨rfl, e_718, e_719⟩ | ⟨rfl, e_720, e_721⟩ | ⟨rfl, e_722, e_723⟩ | ⟨rfl, e_724, e_725⟩ | ⟨rfl, e_726, e_727⟩ | ⟨rfl, e_728, e_729⟩
    · exact absurd (e_679.symm.trans e_681) (distinctMessages m57.term m2.term (by decide +kernel))
    · exact absurd (e_679.symm.trans e_683) (distinctMessages m57.term m4.term (by decide +kernel))
    · exact absurd (e_679.symm.trans e_685) (distinctMessages m57.term m17.term (by decide +kernel))
    · exact absurd (e_679.symm.trans e_687) (distinctMessages m57.term m34.term (by decide +kernel))
    · exact absurd (e_679.symm.trans e_689) (distinctMessages m57.term m35.term (by decide +kernel))
    · exact absurd (e_679.symm.trans e_691) (distinctMessages m57.term m252.term (by decide +kernel))
    · exact absurd (e_679.symm.trans e_693) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_679.symm.trans e_695) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_678.trans e_696.symm)
    · exact absurd (e_679.symm.trans e_699) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_679.symm.trans e_701) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_678.trans e_702.symm)
    · exact absurd (e_679.symm.trans e_705) (distinctMessages m57.term m107.term (by decide +kernel))
    · exact absurd (e_679.symm.trans e_707) (distinctMessages m57.term m105.term (by decide +kernel))
    · exact absurd (e_679.symm.trans e_709) (distinctMessages m57.term m104.term (by decide +kernel))
    · exact absurd (e_679.symm.trans e_711) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_679.symm.trans e_713) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_678.trans e_714.symm)
    · exact absurd (e_679.symm.trans e_717) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_679.symm.trans e_719) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_678.trans e_720.symm)
    · exact absurd (e_679.symm.trans e_723) (distinctMessages m57.term m2.term (by decide +kernel))
    · exact absurd (e_679.symm.trans e_725) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_679.symm.trans e_727) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_678.trans e_728.symm)
  · rcases rowsA_IsType h_261 with ⟨rfl, e_732, e_733⟩ | ⟨rfl, e_734, e_735⟩ | ⟨rfl, e_736, e_737⟩ | ⟨rfl, e_738, e_739⟩ | ⟨rfl, e_740, e_741⟩ | ⟨rfl, e_742, e_743⟩ | ⟨rfl, e_744, e_745⟩ | ⟨rfl, e_746, e_747⟩ | ⟨rfl, e_748, e_749⟩ | ⟨rfl, e_750, e_751⟩ | ⟨rfl, e_752, e_753⟩ | ⟨rfl, e_754, e_755⟩ | ⟨rfl, e_756, e_757⟩ | ⟨rfl, e_758, e_759⟩ | ⟨rfl, e_760, e_761⟩ | ⟨rfl, e_762, e_763⟩ | ⟨rfl, e_764, e_765⟩ | ⟨rfl, e_766, e_767⟩ | ⟨rfl, e_768, e_769⟩ | ⟨rfl, e_770, e_771⟩ | ⟨rfl, e_772, e_773⟩ | ⟨rfl, e_774, e_775⟩ | ⟨rfl, e_776, e_777⟩ | ⟨rfl, e_778, e_779⟩ | ⟨rfl, e_780, e_781⟩
    · exact absurd (e_731.symm.trans e_733) (distinctMessages m55.term m2.term (by decide +kernel))
    · exact absurd (e_731.symm.trans e_735) (distinctMessages m55.term m4.term (by decide +kernel))
    · exact absurd (e_731.symm.trans e_737) (distinctMessages m55.term m17.term (by decide +kernel))
    · exact absurd (e_731.symm.trans e_739) (distinctMessages m55.term m34.term (by decide +kernel))
    · exact absurd (e_731.symm.trans e_741) (distinctMessages m55.term m35.term (by decide +kernel))
    · exact absurd (e_731.symm.trans e_743) (distinctMessages m55.term m252.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_730.trans e_744.symm)
    · exact absurd (e_731.symm.trans e_747) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_731.symm.trans e_749) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_730.trans e_750.symm)
    · exact absurd (e_731.symm.trans e_753) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_731.symm.trans e_755) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact absurd (e_731.symm.trans e_757) (distinctMessages m55.term m107.term (by decide +kernel))
    · exact absurd (e_731.symm.trans e_759) (distinctMessages m55.term m105.term (by decide +kernel))
    · exact absurd (e_731.symm.trans e_761) (distinctMessages m55.term m104.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_730.trans e_762.symm)
    · exact absurd (e_731.symm.trans e_765) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_731.symm.trans e_767) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_730.trans e_768.symm)
    · exact absurd (e_731.symm.trans e_771) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_731.symm.trans e_773) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact absurd (e_731.symm.trans e_775) (distinctMessages m55.term m2.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_730.trans e_776.symm)
    · exact absurd (e_731.symm.trans e_779) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_731.symm.trans e_781) (distinctMessages m55.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_261 with ⟨rfl, e_784, e_785⟩ | ⟨rfl, e_786, e_787⟩ | ⟨rfl, e_788, e_789⟩ | ⟨rfl, e_790, e_791⟩ | ⟨rfl, e_792, e_793⟩ | ⟨rfl, e_794, e_795⟩ | ⟨rfl, e_796, e_797⟩ | ⟨rfl, e_798, e_799⟩ | ⟨rfl, e_800, e_801⟩ | ⟨rfl, e_802, e_803⟩ | ⟨rfl, e_804, e_805⟩ | ⟨rfl, e_806, e_807⟩ | ⟨rfl, e_808, e_809⟩ | ⟨rfl, e_810, e_811⟩ | ⟨rfl, e_812, e_813⟩ | ⟨rfl, e_814, e_815⟩ | ⟨rfl, e_816, e_817⟩ | ⟨rfl, e_818, e_819⟩ | ⟨rfl, e_820, e_821⟩ | ⟨rfl, e_822, e_823⟩ | ⟨rfl, e_824, e_825⟩ | ⟨rfl, e_826, e_827⟩ | ⟨rfl, e_828, e_829⟩ | ⟨rfl, e_830, e_831⟩ | ⟨rfl, e_832, e_833⟩
    · exact absurd (e_783.symm.trans e_785) (distinctMessages m56.term m2.term (by decide +kernel))
    · exact absurd (e_783.symm.trans e_787) (distinctMessages m56.term m4.term (by decide +kernel))
    · exact absurd (e_783.symm.trans e_789) (distinctMessages m56.term m17.term (by decide +kernel))
    · exact absurd (e_783.symm.trans e_791) (distinctMessages m56.term m34.term (by decide +kernel))
    · exact absurd (e_783.symm.trans e_793) (distinctMessages m56.term m35.term (by decide +kernel))
    · exact absurd (e_783.symm.trans e_795) (distinctMessages m56.term m252.term (by decide +kernel))
    · exact absurd (e_783.symm.trans e_797) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_782.trans e_798.symm)
    · exact absurd (e_783.symm.trans e_801) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_783.symm.trans e_803) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_782.trans e_804.symm)
    · exact absurd (e_783.symm.trans e_807) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_783.symm.trans e_809) (distinctMessages m56.term m107.term (by decide +kernel))
    · exact absurd (e_783.symm.trans e_811) (distinctMessages m56.term m105.term (by decide +kernel))
    · exact absurd (e_783.symm.trans e_813) (distinctMessages m56.term m104.term (by decide +kernel))
    · exact absurd (e_783.symm.trans e_815) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_782.trans e_816.symm)
    · exact absurd (e_783.symm.trans e_819) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_783.symm.trans e_821) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_782.trans e_822.symm)
    · exact absurd (e_783.symm.trans e_825) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_783.symm.trans e_827) (distinctMessages m56.term m2.term (by decide +kernel))
    · exact absurd (e_783.symm.trans e_829) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_782.trans e_830.symm)
    · exact absurd (e_783.symm.trans e_833) (distinctMessages m56.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_261 with ⟨rfl, e_836, e_837⟩ | ⟨rfl, e_838, e_839⟩ | ⟨rfl, e_840, e_841⟩ | ⟨rfl, e_842, e_843⟩ | ⟨rfl, e_844, e_845⟩ | ⟨rfl, e_846, e_847⟩ | ⟨rfl, e_848, e_849⟩ | ⟨rfl, e_850, e_851⟩ | ⟨rfl, e_852, e_853⟩ | ⟨rfl, e_854, e_855⟩ | ⟨rfl, e_856, e_857⟩ | ⟨rfl, e_858, e_859⟩ | ⟨rfl, e_860, e_861⟩ | ⟨rfl, e_862, e_863⟩ | ⟨rfl, e_864, e_865⟩ | ⟨rfl, e_866, e_867⟩ | ⟨rfl, e_868, e_869⟩ | ⟨rfl, e_870, e_871⟩ | ⟨rfl, e_872, e_873⟩ | ⟨rfl, e_874, e_875⟩ | ⟨rfl, e_876, e_877⟩ | ⟨rfl, e_878, e_879⟩ | ⟨rfl, e_880, e_881⟩ | ⟨rfl, e_882, e_883⟩ | ⟨rfl, e_884, e_885⟩
    · exact absurd (e_835.symm.trans e_837) (distinctMessages m57.term m2.term (by decide +kernel))
    · exact absurd (e_835.symm.trans e_839) (distinctMessages m57.term m4.term (by decide +kernel))
    · exact absurd (e_835.symm.trans e_841) (distinctMessages m57.term m17.term (by decide +kernel))
    · exact absurd (e_835.symm.trans e_843) (distinctMessages m57.term m34.term (by decide +kernel))
    · exact absurd (e_835.symm.trans e_845) (distinctMessages m57.term m35.term (by decide +kernel))
    · exact absurd (e_835.symm.trans e_847) (distinctMessages m57.term m252.term (by decide +kernel))
    · exact absurd (e_835.symm.trans e_849) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_835.symm.trans e_851) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_834.trans e_852.symm)
    · exact absurd (e_835.symm.trans e_855) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_835.symm.trans e_857) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_834.trans e_858.symm)
    · exact absurd (e_835.symm.trans e_861) (distinctMessages m57.term m107.term (by decide +kernel))
    · exact absurd (e_835.symm.trans e_863) (distinctMessages m57.term m105.term (by decide +kernel))
    · exact absurd (e_835.symm.trans e_865) (distinctMessages m57.term m104.term (by decide +kernel))
    · exact absurd (e_835.symm.trans e_867) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_835.symm.trans e_869) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_834.trans e_870.symm)
    · exact absurd (e_835.symm.trans e_873) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_835.symm.trans e_875) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_834.trans e_876.symm)
    · exact absurd (e_835.symm.trans e_879) (distinctMessages m57.term m2.term (by decide +kernel))
    · exact absurd (e_835.symm.trans e_881) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_835.symm.trans e_883) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_834.trans e_884.symm)
  · rcases rowsA_IsType h_261 with ⟨rfl, e_888, e_889⟩ | ⟨rfl, e_890, e_891⟩ | ⟨rfl, e_892, e_893⟩ | ⟨rfl, e_894, e_895⟩ | ⟨rfl, e_896, e_897⟩ | ⟨rfl, e_898, e_899⟩ | ⟨rfl, e_900, e_901⟩ | ⟨rfl, e_902, e_903⟩ | ⟨rfl, e_904, e_905⟩ | ⟨rfl, e_906, e_907⟩ | ⟨rfl, e_908, e_909⟩ | ⟨rfl, e_910, e_911⟩ | ⟨rfl, e_912, e_913⟩ | ⟨rfl, e_914, e_915⟩ | ⟨rfl, e_916, e_917⟩ | ⟨rfl, e_918, e_919⟩ | ⟨rfl, e_920, e_921⟩ | ⟨rfl, e_922, e_923⟩ | ⟨rfl, e_924, e_925⟩ | ⟨rfl, e_926, e_927⟩ | ⟨rfl, e_928, e_929⟩ | ⟨rfl, e_930, e_931⟩ | ⟨rfl, e_932, e_933⟩ | ⟨rfl, e_934, e_935⟩ | ⟨rfl, e_936, e_937⟩
    · exact absurd (e_887.symm.trans e_889) (distinctMessages m107.term m2.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_891) (distinctMessages m107.term m4.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_893) (distinctMessages m107.term m17.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_895) (distinctMessages m107.term m34.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_897) (distinctMessages m107.term m35.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_899) (distinctMessages m107.term m252.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_901) (distinctMessages m107.term m55.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_903) (distinctMessages m107.term m56.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_905) (distinctMessages m107.term m57.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_907) (distinctMessages m107.term m55.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_909) (distinctMessages m107.term m56.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_911) (distinctMessages m107.term m57.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_886.trans e_912.symm)
    · exact absurd (e_887.symm.trans e_915) (distinctMessages m107.term m105.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_917) (distinctMessages m107.term m104.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_919) (distinctMessages m107.term m55.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_921) (distinctMessages m107.term m56.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_923) (distinctMessages m107.term m57.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_925) (distinctMessages m107.term m55.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_927) (distinctMessages m107.term m56.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_929) (distinctMessages m107.term m57.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_931) (distinctMessages m107.term m2.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_933) (distinctMessages m107.term m55.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_935) (distinctMessages m107.term m56.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_937) (distinctMessages m107.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_261 with ⟨rfl, e_940, e_941⟩ | ⟨rfl, e_942, e_943⟩ | ⟨rfl, e_944, e_945⟩ | ⟨rfl, e_946, e_947⟩ | ⟨rfl, e_948, e_949⟩ | ⟨rfl, e_950, e_951⟩ | ⟨rfl, e_952, e_953⟩ | ⟨rfl, e_954, e_955⟩ | ⟨rfl, e_956, e_957⟩ | ⟨rfl, e_958, e_959⟩ | ⟨rfl, e_960, e_961⟩ | ⟨rfl, e_962, e_963⟩ | ⟨rfl, e_964, e_965⟩ | ⟨rfl, e_966, e_967⟩ | ⟨rfl, e_968, e_969⟩ | ⟨rfl, e_970, e_971⟩ | ⟨rfl, e_972, e_973⟩ | ⟨rfl, e_974, e_975⟩ | ⟨rfl, e_976, e_977⟩ | ⟨rfl, e_978, e_979⟩ | ⟨rfl, e_980, e_981⟩ | ⟨rfl, e_982, e_983⟩ | ⟨rfl, e_984, e_985⟩ | ⟨rfl, e_986, e_987⟩ | ⟨rfl, e_988, e_989⟩
    · exact absurd (e_939.symm.trans e_941) (distinctMessages m105.term m2.term (by decide +kernel))
    · exact absurd (e_939.symm.trans e_943) (distinctMessages m105.term m4.term (by decide +kernel))
    · exact absurd (e_939.symm.trans e_945) (distinctMessages m105.term m17.term (by decide +kernel))
    · exact absurd (e_939.symm.trans e_947) (distinctMessages m105.term m34.term (by decide +kernel))
    · exact absurd (e_939.symm.trans e_949) (distinctMessages m105.term m35.term (by decide +kernel))
    · exact absurd (e_939.symm.trans e_951) (distinctMessages m105.term m252.term (by decide +kernel))
    · exact absurd (e_939.symm.trans e_953) (distinctMessages m105.term m55.term (by decide +kernel))
    · exact absurd (e_939.symm.trans e_955) (distinctMessages m105.term m56.term (by decide +kernel))
    · exact absurd (e_939.symm.trans e_957) (distinctMessages m105.term m57.term (by decide +kernel))
    · exact absurd (e_939.symm.trans e_959) (distinctMessages m105.term m55.term (by decide +kernel))
    · exact absurd (e_939.symm.trans e_961) (distinctMessages m105.term m56.term (by decide +kernel))
    · exact absurd (e_939.symm.trans e_963) (distinctMessages m105.term m57.term (by decide +kernel))
    · exact absurd (e_939.symm.trans e_965) (distinctMessages m105.term m107.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_938.trans e_966.symm)
    · exact absurd (e_939.symm.trans e_969) (distinctMessages m105.term m104.term (by decide +kernel))
    · exact absurd (e_939.symm.trans e_971) (distinctMessages m105.term m55.term (by decide +kernel))
    · exact absurd (e_939.symm.trans e_973) (distinctMessages m105.term m56.term (by decide +kernel))
    · exact absurd (e_939.symm.trans e_975) (distinctMessages m105.term m57.term (by decide +kernel))
    · exact absurd (e_939.symm.trans e_977) (distinctMessages m105.term m55.term (by decide +kernel))
    · exact absurd (e_939.symm.trans e_979) (distinctMessages m105.term m56.term (by decide +kernel))
    · exact absurd (e_939.symm.trans e_981) (distinctMessages m105.term m57.term (by decide +kernel))
    · exact absurd (e_939.symm.trans e_983) (distinctMessages m105.term m2.term (by decide +kernel))
    · exact absurd (e_939.symm.trans e_985) (distinctMessages m105.term m55.term (by decide +kernel))
    · exact absurd (e_939.symm.trans e_987) (distinctMessages m105.term m56.term (by decide +kernel))
    · exact absurd (e_939.symm.trans e_989) (distinctMessages m105.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_261 with ⟨rfl, e_992, e_993⟩ | ⟨rfl, e_994, e_995⟩ | ⟨rfl, e_996, e_997⟩ | ⟨rfl, e_998, e_999⟩ | ⟨rfl, e_1000, e_1001⟩ | ⟨rfl, e_1002, e_1003⟩ | ⟨rfl, e_1004, e_1005⟩ | ⟨rfl, e_1006, e_1007⟩ | ⟨rfl, e_1008, e_1009⟩ | ⟨rfl, e_1010, e_1011⟩ | ⟨rfl, e_1012, e_1013⟩ | ⟨rfl, e_1014, e_1015⟩ | ⟨rfl, e_1016, e_1017⟩ | ⟨rfl, e_1018, e_1019⟩ | ⟨rfl, e_1020, e_1021⟩ | ⟨rfl, e_1022, e_1023⟩ | ⟨rfl, e_1024, e_1025⟩ | ⟨rfl, e_1026, e_1027⟩ | ⟨rfl, e_1028, e_1029⟩ | ⟨rfl, e_1030, e_1031⟩ | ⟨rfl, e_1032, e_1033⟩ | ⟨rfl, e_1034, e_1035⟩ | ⟨rfl, e_1036, e_1037⟩ | ⟨rfl, e_1038, e_1039⟩ | ⟨rfl, e_1040, e_1041⟩
    · exact absurd (e_991.symm.trans e_993) (distinctMessages m104.term m2.term (by decide +kernel))
    · exact absurd (e_991.symm.trans e_995) (distinctMessages m104.term m4.term (by decide +kernel))
    · exact absurd (e_991.symm.trans e_997) (distinctMessages m104.term m17.term (by decide +kernel))
    · exact absurd (e_991.symm.trans e_999) (distinctMessages m104.term m34.term (by decide +kernel))
    · exact absurd (e_991.symm.trans e_1001) (distinctMessages m104.term m35.term (by decide +kernel))
    · exact absurd (e_991.symm.trans e_1003) (distinctMessages m104.term m252.term (by decide +kernel))
    · exact absurd (e_991.symm.trans e_1005) (distinctMessages m104.term m55.term (by decide +kernel))
    · exact absurd (e_991.symm.trans e_1007) (distinctMessages m104.term m56.term (by decide +kernel))
    · exact absurd (e_991.symm.trans e_1009) (distinctMessages m104.term m57.term (by decide +kernel))
    · exact absurd (e_991.symm.trans e_1011) (distinctMessages m104.term m55.term (by decide +kernel))
    · exact absurd (e_991.symm.trans e_1013) (distinctMessages m104.term m56.term (by decide +kernel))
    · exact absurd (e_991.symm.trans e_1015) (distinctMessages m104.term m57.term (by decide +kernel))
    · exact absurd (e_991.symm.trans e_1017) (distinctMessages m104.term m107.term (by decide +kernel))
    · exact absurd (e_991.symm.trans e_1019) (distinctMessages m104.term m105.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_990.trans e_1020.symm)
    · exact absurd (e_991.symm.trans e_1023) (distinctMessages m104.term m55.term (by decide +kernel))
    · exact absurd (e_991.symm.trans e_1025) (distinctMessages m104.term m56.term (by decide +kernel))
    · exact absurd (e_991.symm.trans e_1027) (distinctMessages m104.term m57.term (by decide +kernel))
    · exact absurd (e_991.symm.trans e_1029) (distinctMessages m104.term m55.term (by decide +kernel))
    · exact absurd (e_991.symm.trans e_1031) (distinctMessages m104.term m56.term (by decide +kernel))
    · exact absurd (e_991.symm.trans e_1033) (distinctMessages m104.term m57.term (by decide +kernel))
    · exact absurd (e_991.symm.trans e_1035) (distinctMessages m104.term m2.term (by decide +kernel))
    · exact absurd (e_991.symm.trans e_1037) (distinctMessages m104.term m55.term (by decide +kernel))
    · exact absurd (e_991.symm.trans e_1039) (distinctMessages m104.term m56.term (by decide +kernel))
    · exact absurd (e_991.symm.trans e_1041) (distinctMessages m104.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_261 with ⟨rfl, e_1044, e_1045⟩ | ⟨rfl, e_1046, e_1047⟩ | ⟨rfl, e_1048, e_1049⟩ | ⟨rfl, e_1050, e_1051⟩ | ⟨rfl, e_1052, e_1053⟩ | ⟨rfl, e_1054, e_1055⟩ | ⟨rfl, e_1056, e_1057⟩ | ⟨rfl, e_1058, e_1059⟩ | ⟨rfl, e_1060, e_1061⟩ | ⟨rfl, e_1062, e_1063⟩ | ⟨rfl, e_1064, e_1065⟩ | ⟨rfl, e_1066, e_1067⟩ | ⟨rfl, e_1068, e_1069⟩ | ⟨rfl, e_1070, e_1071⟩ | ⟨rfl, e_1072, e_1073⟩ | ⟨rfl, e_1074, e_1075⟩ | ⟨rfl, e_1076, e_1077⟩ | ⟨rfl, e_1078, e_1079⟩ | ⟨rfl, e_1080, e_1081⟩ | ⟨rfl, e_1082, e_1083⟩ | ⟨rfl, e_1084, e_1085⟩ | ⟨rfl, e_1086, e_1087⟩ | ⟨rfl, e_1088, e_1089⟩ | ⟨rfl, e_1090, e_1091⟩ | ⟨rfl, e_1092, e_1093⟩
    · exact absurd (e_1043.symm.trans e_1045) (distinctMessages m55.term m2.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1047) (distinctMessages m55.term m4.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1049) (distinctMessages m55.term m17.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1051) (distinctMessages m55.term m34.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1053) (distinctMessages m55.term m35.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1055) (distinctMessages m55.term m252.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1042.trans e_1056.symm)
    · exact absurd (e_1043.symm.trans e_1059) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1061) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1042.trans e_1062.symm)
    · exact absurd (e_1043.symm.trans e_1065) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1067) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1069) (distinctMessages m55.term m107.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1071) (distinctMessages m55.term m105.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1073) (distinctMessages m55.term m104.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1042.trans e_1074.symm)
    · exact absurd (e_1043.symm.trans e_1077) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1079) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1042.trans e_1080.symm)
    · exact absurd (e_1043.symm.trans e_1083) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1085) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1087) (distinctMessages m55.term m2.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1042.trans e_1088.symm)
    · exact absurd (e_1043.symm.trans e_1091) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1093) (distinctMessages m55.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_261 with ⟨rfl, e_1096, e_1097⟩ | ⟨rfl, e_1098, e_1099⟩ | ⟨rfl, e_1100, e_1101⟩ | ⟨rfl, e_1102, e_1103⟩ | ⟨rfl, e_1104, e_1105⟩ | ⟨rfl, e_1106, e_1107⟩ | ⟨rfl, e_1108, e_1109⟩ | ⟨rfl, e_1110, e_1111⟩ | ⟨rfl, e_1112, e_1113⟩ | ⟨rfl, e_1114, e_1115⟩ | ⟨rfl, e_1116, e_1117⟩ | ⟨rfl, e_1118, e_1119⟩ | ⟨rfl, e_1120, e_1121⟩ | ⟨rfl, e_1122, e_1123⟩ | ⟨rfl, e_1124, e_1125⟩ | ⟨rfl, e_1126, e_1127⟩ | ⟨rfl, e_1128, e_1129⟩ | ⟨rfl, e_1130, e_1131⟩ | ⟨rfl, e_1132, e_1133⟩ | ⟨rfl, e_1134, e_1135⟩ | ⟨rfl, e_1136, e_1137⟩ | ⟨rfl, e_1138, e_1139⟩ | ⟨rfl, e_1140, e_1141⟩ | ⟨rfl, e_1142, e_1143⟩ | ⟨rfl, e_1144, e_1145⟩
    · exact absurd (e_1095.symm.trans e_1097) (distinctMessages m56.term m2.term (by decide +kernel))
    · exact absurd (e_1095.symm.trans e_1099) (distinctMessages m56.term m4.term (by decide +kernel))
    · exact absurd (e_1095.symm.trans e_1101) (distinctMessages m56.term m17.term (by decide +kernel))
    · exact absurd (e_1095.symm.trans e_1103) (distinctMessages m56.term m34.term (by decide +kernel))
    · exact absurd (e_1095.symm.trans e_1105) (distinctMessages m56.term m35.term (by decide +kernel))
    · exact absurd (e_1095.symm.trans e_1107) (distinctMessages m56.term m252.term (by decide +kernel))
    · exact absurd (e_1095.symm.trans e_1109) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1094.trans e_1110.symm)
    · exact absurd (e_1095.symm.trans e_1113) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_1095.symm.trans e_1115) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1094.trans e_1116.symm)
    · exact absurd (e_1095.symm.trans e_1119) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_1095.symm.trans e_1121) (distinctMessages m56.term m107.term (by decide +kernel))
    · exact absurd (e_1095.symm.trans e_1123) (distinctMessages m56.term m105.term (by decide +kernel))
    · exact absurd (e_1095.symm.trans e_1125) (distinctMessages m56.term m104.term (by decide +kernel))
    · exact absurd (e_1095.symm.trans e_1127) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1094.trans e_1128.symm)
    · exact absurd (e_1095.symm.trans e_1131) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_1095.symm.trans e_1133) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1094.trans e_1134.symm)
    · exact absurd (e_1095.symm.trans e_1137) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_1095.symm.trans e_1139) (distinctMessages m56.term m2.term (by decide +kernel))
    · exact absurd (e_1095.symm.trans e_1141) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1094.trans e_1142.symm)
    · exact absurd (e_1095.symm.trans e_1145) (distinctMessages m56.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_261 with ⟨rfl, e_1148, e_1149⟩ | ⟨rfl, e_1150, e_1151⟩ | ⟨rfl, e_1152, e_1153⟩ | ⟨rfl, e_1154, e_1155⟩ | ⟨rfl, e_1156, e_1157⟩ | ⟨rfl, e_1158, e_1159⟩ | ⟨rfl, e_1160, e_1161⟩ | ⟨rfl, e_1162, e_1163⟩ | ⟨rfl, e_1164, e_1165⟩ | ⟨rfl, e_1166, e_1167⟩ | ⟨rfl, e_1168, e_1169⟩ | ⟨rfl, e_1170, e_1171⟩ | ⟨rfl, e_1172, e_1173⟩ | ⟨rfl, e_1174, e_1175⟩ | ⟨rfl, e_1176, e_1177⟩ | ⟨rfl, e_1178, e_1179⟩ | ⟨rfl, e_1180, e_1181⟩ | ⟨rfl, e_1182, e_1183⟩ | ⟨rfl, e_1184, e_1185⟩ | ⟨rfl, e_1186, e_1187⟩ | ⟨rfl, e_1188, e_1189⟩ | ⟨rfl, e_1190, e_1191⟩ | ⟨rfl, e_1192, e_1193⟩ | ⟨rfl, e_1194, e_1195⟩ | ⟨rfl, e_1196, e_1197⟩
    · exact absurd (e_1147.symm.trans e_1149) (distinctMessages m57.term m2.term (by decide +kernel))
    · exact absurd (e_1147.symm.trans e_1151) (distinctMessages m57.term m4.term (by decide +kernel))
    · exact absurd (e_1147.symm.trans e_1153) (distinctMessages m57.term m17.term (by decide +kernel))
    · exact absurd (e_1147.symm.trans e_1155) (distinctMessages m57.term m34.term (by decide +kernel))
    · exact absurd (e_1147.symm.trans e_1157) (distinctMessages m57.term m35.term (by decide +kernel))
    · exact absurd (e_1147.symm.trans e_1159) (distinctMessages m57.term m252.term (by decide +kernel))
    · exact absurd (e_1147.symm.trans e_1161) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_1147.symm.trans e_1163) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1146.trans e_1164.symm)
    · exact absurd (e_1147.symm.trans e_1167) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_1147.symm.trans e_1169) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1146.trans e_1170.symm)
    · exact absurd (e_1147.symm.trans e_1173) (distinctMessages m57.term m107.term (by decide +kernel))
    · exact absurd (e_1147.symm.trans e_1175) (distinctMessages m57.term m105.term (by decide +kernel))
    · exact absurd (e_1147.symm.trans e_1177) (distinctMessages m57.term m104.term (by decide +kernel))
    · exact absurd (e_1147.symm.trans e_1179) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_1147.symm.trans e_1181) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1146.trans e_1182.symm)
    · exact absurd (e_1147.symm.trans e_1185) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_1147.symm.trans e_1187) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1146.trans e_1188.symm)
    · exact absurd (e_1147.symm.trans e_1191) (distinctMessages m57.term m2.term (by decide +kernel))
    · exact absurd (e_1147.symm.trans e_1193) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_1147.symm.trans e_1195) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1146.trans e_1196.symm)
  · rcases rowsA_IsType h_261 with ⟨rfl, e_1200, e_1201⟩ | ⟨rfl, e_1202, e_1203⟩ | ⟨rfl, e_1204, e_1205⟩ | ⟨rfl, e_1206, e_1207⟩ | ⟨rfl, e_1208, e_1209⟩ | ⟨rfl, e_1210, e_1211⟩ | ⟨rfl, e_1212, e_1213⟩ | ⟨rfl, e_1214, e_1215⟩ | ⟨rfl, e_1216, e_1217⟩ | ⟨rfl, e_1218, e_1219⟩ | ⟨rfl, e_1220, e_1221⟩ | ⟨rfl, e_1222, e_1223⟩ | ⟨rfl, e_1224, e_1225⟩ | ⟨rfl, e_1226, e_1227⟩ | ⟨rfl, e_1228, e_1229⟩ | ⟨rfl, e_1230, e_1231⟩ | ⟨rfl, e_1232, e_1233⟩ | ⟨rfl, e_1234, e_1235⟩ | ⟨rfl, e_1236, e_1237⟩ | ⟨rfl, e_1238, e_1239⟩ | ⟨rfl, e_1240, e_1241⟩ | ⟨rfl, e_1242, e_1243⟩ | ⟨rfl, e_1244, e_1245⟩ | ⟨rfl, e_1246, e_1247⟩ | ⟨rfl, e_1248, e_1249⟩
    · exact absurd (e_1199.symm.trans e_1201) (distinctMessages m55.term m2.term (by decide +kernel))
    · exact absurd (e_1199.symm.trans e_1203) (distinctMessages m55.term m4.term (by decide +kernel))
    · exact absurd (e_1199.symm.trans e_1205) (distinctMessages m55.term m17.term (by decide +kernel))
    · exact absurd (e_1199.symm.trans e_1207) (distinctMessages m55.term m34.term (by decide +kernel))
    · exact absurd (e_1199.symm.trans e_1209) (distinctMessages m55.term m35.term (by decide +kernel))
    · exact absurd (e_1199.symm.trans e_1211) (distinctMessages m55.term m252.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1198.trans e_1212.symm)
    · exact absurd (e_1199.symm.trans e_1215) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_1199.symm.trans e_1217) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1198.trans e_1218.symm)
    · exact absurd (e_1199.symm.trans e_1221) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_1199.symm.trans e_1223) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact absurd (e_1199.symm.trans e_1225) (distinctMessages m55.term m107.term (by decide +kernel))
    · exact absurd (e_1199.symm.trans e_1227) (distinctMessages m55.term m105.term (by decide +kernel))
    · exact absurd (e_1199.symm.trans e_1229) (distinctMessages m55.term m104.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1198.trans e_1230.symm)
    · exact absurd (e_1199.symm.trans e_1233) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_1199.symm.trans e_1235) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1198.trans e_1236.symm)
    · exact absurd (e_1199.symm.trans e_1239) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_1199.symm.trans e_1241) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact absurd (e_1199.symm.trans e_1243) (distinctMessages m55.term m2.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1198.trans e_1244.symm)
    · exact absurd (e_1199.symm.trans e_1247) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_1199.symm.trans e_1249) (distinctMessages m55.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_261 with ⟨rfl, e_1252, e_1253⟩ | ⟨rfl, e_1254, e_1255⟩ | ⟨rfl, e_1256, e_1257⟩ | ⟨rfl, e_1258, e_1259⟩ | ⟨rfl, e_1260, e_1261⟩ | ⟨rfl, e_1262, e_1263⟩ | ⟨rfl, e_1264, e_1265⟩ | ⟨rfl, e_1266, e_1267⟩ | ⟨rfl, e_1268, e_1269⟩ | ⟨rfl, e_1270, e_1271⟩ | ⟨rfl, e_1272, e_1273⟩ | ⟨rfl, e_1274, e_1275⟩ | ⟨rfl, e_1276, e_1277⟩ | ⟨rfl, e_1278, e_1279⟩ | ⟨rfl, e_1280, e_1281⟩ | ⟨rfl, e_1282, e_1283⟩ | ⟨rfl, e_1284, e_1285⟩ | ⟨rfl, e_1286, e_1287⟩ | ⟨rfl, e_1288, e_1289⟩ | ⟨rfl, e_1290, e_1291⟩ | ⟨rfl, e_1292, e_1293⟩ | ⟨rfl, e_1294, e_1295⟩ | ⟨rfl, e_1296, e_1297⟩ | ⟨rfl, e_1298, e_1299⟩ | ⟨rfl, e_1300, e_1301⟩
    · exact absurd (e_1251.symm.trans e_1253) (distinctMessages m56.term m2.term (by decide +kernel))
    · exact absurd (e_1251.symm.trans e_1255) (distinctMessages m56.term m4.term (by decide +kernel))
    · exact absurd (e_1251.symm.trans e_1257) (distinctMessages m56.term m17.term (by decide +kernel))
    · exact absurd (e_1251.symm.trans e_1259) (distinctMessages m56.term m34.term (by decide +kernel))
    · exact absurd (e_1251.symm.trans e_1261) (distinctMessages m56.term m35.term (by decide +kernel))
    · exact absurd (e_1251.symm.trans e_1263) (distinctMessages m56.term m252.term (by decide +kernel))
    · exact absurd (e_1251.symm.trans e_1265) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1250.trans e_1266.symm)
    · exact absurd (e_1251.symm.trans e_1269) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_1251.symm.trans e_1271) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1250.trans e_1272.symm)
    · exact absurd (e_1251.symm.trans e_1275) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_1251.symm.trans e_1277) (distinctMessages m56.term m107.term (by decide +kernel))
    · exact absurd (e_1251.symm.trans e_1279) (distinctMessages m56.term m105.term (by decide +kernel))
    · exact absurd (e_1251.symm.trans e_1281) (distinctMessages m56.term m104.term (by decide +kernel))
    · exact absurd (e_1251.symm.trans e_1283) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1250.trans e_1284.symm)
    · exact absurd (e_1251.symm.trans e_1287) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_1251.symm.trans e_1289) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1250.trans e_1290.symm)
    · exact absurd (e_1251.symm.trans e_1293) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_1251.symm.trans e_1295) (distinctMessages m56.term m2.term (by decide +kernel))
    · exact absurd (e_1251.symm.trans e_1297) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1250.trans e_1298.symm)
    · exact absurd (e_1251.symm.trans e_1301) (distinctMessages m56.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_261 with ⟨rfl, e_1304, e_1305⟩ | ⟨rfl, e_1306, e_1307⟩ | ⟨rfl, e_1308, e_1309⟩ | ⟨rfl, e_1310, e_1311⟩ | ⟨rfl, e_1312, e_1313⟩ | ⟨rfl, e_1314, e_1315⟩ | ⟨rfl, e_1316, e_1317⟩ | ⟨rfl, e_1318, e_1319⟩ | ⟨rfl, e_1320, e_1321⟩ | ⟨rfl, e_1322, e_1323⟩ | ⟨rfl, e_1324, e_1325⟩ | ⟨rfl, e_1326, e_1327⟩ | ⟨rfl, e_1328, e_1329⟩ | ⟨rfl, e_1330, e_1331⟩ | ⟨rfl, e_1332, e_1333⟩ | ⟨rfl, e_1334, e_1335⟩ | ⟨rfl, e_1336, e_1337⟩ | ⟨rfl, e_1338, e_1339⟩ | ⟨rfl, e_1340, e_1341⟩ | ⟨rfl, e_1342, e_1343⟩ | ⟨rfl, e_1344, e_1345⟩ | ⟨rfl, e_1346, e_1347⟩ | ⟨rfl, e_1348, e_1349⟩ | ⟨rfl, e_1350, e_1351⟩ | ⟨rfl, e_1352, e_1353⟩
    · exact absurd (e_1303.symm.trans e_1305) (distinctMessages m57.term m2.term (by decide +kernel))
    · exact absurd (e_1303.symm.trans e_1307) (distinctMessages m57.term m4.term (by decide +kernel))
    · exact absurd (e_1303.symm.trans e_1309) (distinctMessages m57.term m17.term (by decide +kernel))
    · exact absurd (e_1303.symm.trans e_1311) (distinctMessages m57.term m34.term (by decide +kernel))
    · exact absurd (e_1303.symm.trans e_1313) (distinctMessages m57.term m35.term (by decide +kernel))
    · exact absurd (e_1303.symm.trans e_1315) (distinctMessages m57.term m252.term (by decide +kernel))
    · exact absurd (e_1303.symm.trans e_1317) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_1303.symm.trans e_1319) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1302.trans e_1320.symm)
    · exact absurd (e_1303.symm.trans e_1323) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_1303.symm.trans e_1325) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1302.trans e_1326.symm)
    · exact absurd (e_1303.symm.trans e_1329) (distinctMessages m57.term m107.term (by decide +kernel))
    · exact absurd (e_1303.symm.trans e_1331) (distinctMessages m57.term m105.term (by decide +kernel))
    · exact absurd (e_1303.symm.trans e_1333) (distinctMessages m57.term m104.term (by decide +kernel))
    · exact absurd (e_1303.symm.trans e_1335) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_1303.symm.trans e_1337) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1302.trans e_1338.symm)
    · exact absurd (e_1303.symm.trans e_1341) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_1303.symm.trans e_1343) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1302.trans e_1344.symm)
    · exact absurd (e_1303.symm.trans e_1347) (distinctMessages m57.term m2.term (by decide +kernel))
    · exact absurd (e_1303.symm.trans e_1349) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_1303.symm.trans e_1351) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1302.trans e_1352.symm)
  · rcases rowsA_IsType h_261 with ⟨rfl, e_1356, e_1357⟩ | ⟨rfl, e_1358, e_1359⟩ | ⟨rfl, e_1360, e_1361⟩ | ⟨rfl, e_1362, e_1363⟩ | ⟨rfl, e_1364, e_1365⟩ | ⟨rfl, e_1366, e_1367⟩ | ⟨rfl, e_1368, e_1369⟩ | ⟨rfl, e_1370, e_1371⟩ | ⟨rfl, e_1372, e_1373⟩ | ⟨rfl, e_1374, e_1375⟩ | ⟨rfl, e_1376, e_1377⟩ | ⟨rfl, e_1378, e_1379⟩ | ⟨rfl, e_1380, e_1381⟩ | ⟨rfl, e_1382, e_1383⟩ | ⟨rfl, e_1384, e_1385⟩ | ⟨rfl, e_1386, e_1387⟩ | ⟨rfl, e_1388, e_1389⟩ | ⟨rfl, e_1390, e_1391⟩ | ⟨rfl, e_1392, e_1393⟩ | ⟨rfl, e_1394, e_1395⟩ | ⟨rfl, e_1396, e_1397⟩ | ⟨rfl, e_1398, e_1399⟩ | ⟨rfl, e_1400, e_1401⟩ | ⟨rfl, e_1402, e_1403⟩ | ⟨rfl, e_1404, e_1405⟩
    · exact Msg.cls_eq_iff.mp (e_1354.trans e_1356.symm)
    · exact absurd (e_1355.symm.trans e_1359) (distinctMessages m2.term m4.term (by decide +kernel))
    · exact absurd (e_1355.symm.trans e_1361) (distinctMessages m2.term m17.term (by decide +kernel))
    · exact absurd (e_1355.symm.trans e_1363) (distinctMessages m2.term m34.term (by decide +kernel))
    · exact absurd (e_1355.symm.trans e_1365) (distinctMessages m2.term m35.term (by decide +kernel))
    · exact absurd (e_1355.symm.trans e_1367) (distinctMessages m2.term m252.term (by decide +kernel))
    · exact absurd (e_1355.symm.trans e_1369) (distinctMessages m2.term m55.term (by decide +kernel))
    · exact absurd (e_1355.symm.trans e_1371) (distinctMessages m2.term m56.term (by decide +kernel))
    · exact absurd (e_1355.symm.trans e_1373) (distinctMessages m2.term m57.term (by decide +kernel))
    · exact absurd (e_1355.symm.trans e_1375) (distinctMessages m2.term m55.term (by decide +kernel))
    · exact absurd (e_1355.symm.trans e_1377) (distinctMessages m2.term m56.term (by decide +kernel))
    · exact absurd (e_1355.symm.trans e_1379) (distinctMessages m2.term m57.term (by decide +kernel))
    · exact absurd (e_1355.symm.trans e_1381) (distinctMessages m2.term m107.term (by decide +kernel))
    · exact absurd (e_1355.symm.trans e_1383) (distinctMessages m2.term m105.term (by decide +kernel))
    · exact absurd (e_1355.symm.trans e_1385) (distinctMessages m2.term m104.term (by decide +kernel))
    · exact absurd (e_1355.symm.trans e_1387) (distinctMessages m2.term m55.term (by decide +kernel))
    · exact absurd (e_1355.symm.trans e_1389) (distinctMessages m2.term m56.term (by decide +kernel))
    · exact absurd (e_1355.symm.trans e_1391) (distinctMessages m2.term m57.term (by decide +kernel))
    · exact absurd (e_1355.symm.trans e_1393) (distinctMessages m2.term m55.term (by decide +kernel))
    · exact absurd (e_1355.symm.trans e_1395) (distinctMessages m2.term m56.term (by decide +kernel))
    · exact absurd (e_1355.symm.trans e_1397) (distinctMessages m2.term m57.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1354.trans e_1398.symm)
    · exact absurd (e_1355.symm.trans e_1401) (distinctMessages m2.term m55.term (by decide +kernel))
    · exact absurd (e_1355.symm.trans e_1403) (distinctMessages m2.term m56.term (by decide +kernel))
    · exact absurd (e_1355.symm.trans e_1405) (distinctMessages m2.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_261 with ⟨rfl, e_1408, e_1409⟩ | ⟨rfl, e_1410, e_1411⟩ | ⟨rfl, e_1412, e_1413⟩ | ⟨rfl, e_1414, e_1415⟩ | ⟨rfl, e_1416, e_1417⟩ | ⟨rfl, e_1418, e_1419⟩ | ⟨rfl, e_1420, e_1421⟩ | ⟨rfl, e_1422, e_1423⟩ | ⟨rfl, e_1424, e_1425⟩ | ⟨rfl, e_1426, e_1427⟩ | ⟨rfl, e_1428, e_1429⟩ | ⟨rfl, e_1430, e_1431⟩ | ⟨rfl, e_1432, e_1433⟩ | ⟨rfl, e_1434, e_1435⟩ | ⟨rfl, e_1436, e_1437⟩ | ⟨rfl, e_1438, e_1439⟩ | ⟨rfl, e_1440, e_1441⟩ | ⟨rfl, e_1442, e_1443⟩ | ⟨rfl, e_1444, e_1445⟩ | ⟨rfl, e_1446, e_1447⟩ | ⟨rfl, e_1448, e_1449⟩ | ⟨rfl, e_1450, e_1451⟩ | ⟨rfl, e_1452, e_1453⟩ | ⟨rfl, e_1454, e_1455⟩ | ⟨rfl, e_1456, e_1457⟩
    · exact absurd (e_1407.symm.trans e_1409) (distinctMessages m55.term m2.term (by decide +kernel))
    · exact absurd (e_1407.symm.trans e_1411) (distinctMessages m55.term m4.term (by decide +kernel))
    · exact absurd (e_1407.symm.trans e_1413) (distinctMessages m55.term m17.term (by decide +kernel))
    · exact absurd (e_1407.symm.trans e_1415) (distinctMessages m55.term m34.term (by decide +kernel))
    · exact absurd (e_1407.symm.trans e_1417) (distinctMessages m55.term m35.term (by decide +kernel))
    · exact absurd (e_1407.symm.trans e_1419) (distinctMessages m55.term m252.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1406.trans e_1420.symm)
    · exact absurd (e_1407.symm.trans e_1423) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_1407.symm.trans e_1425) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1406.trans e_1426.symm)
    · exact absurd (e_1407.symm.trans e_1429) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_1407.symm.trans e_1431) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact absurd (e_1407.symm.trans e_1433) (distinctMessages m55.term m107.term (by decide +kernel))
    · exact absurd (e_1407.symm.trans e_1435) (distinctMessages m55.term m105.term (by decide +kernel))
    · exact absurd (e_1407.symm.trans e_1437) (distinctMessages m55.term m104.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1406.trans e_1438.symm)
    · exact absurd (e_1407.symm.trans e_1441) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_1407.symm.trans e_1443) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1406.trans e_1444.symm)
    · exact absurd (e_1407.symm.trans e_1447) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_1407.symm.trans e_1449) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact absurd (e_1407.symm.trans e_1451) (distinctMessages m55.term m2.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1406.trans e_1452.symm)
    · exact absurd (e_1407.symm.trans e_1455) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_1407.symm.trans e_1457) (distinctMessages m55.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_261 with ⟨rfl, e_1460, e_1461⟩ | ⟨rfl, e_1462, e_1463⟩ | ⟨rfl, e_1464, e_1465⟩ | ⟨rfl, e_1466, e_1467⟩ | ⟨rfl, e_1468, e_1469⟩ | ⟨rfl, e_1470, e_1471⟩ | ⟨rfl, e_1472, e_1473⟩ | ⟨rfl, e_1474, e_1475⟩ | ⟨rfl, e_1476, e_1477⟩ | ⟨rfl, e_1478, e_1479⟩ | ⟨rfl, e_1480, e_1481⟩ | ⟨rfl, e_1482, e_1483⟩ | ⟨rfl, e_1484, e_1485⟩ | ⟨rfl, e_1486, e_1487⟩ | ⟨rfl, e_1488, e_1489⟩ | ⟨rfl, e_1490, e_1491⟩ | ⟨rfl, e_1492, e_1493⟩ | ⟨rfl, e_1494, e_1495⟩ | ⟨rfl, e_1496, e_1497⟩ | ⟨rfl, e_1498, e_1499⟩ | ⟨rfl, e_1500, e_1501⟩ | ⟨rfl, e_1502, e_1503⟩ | ⟨rfl, e_1504, e_1505⟩ | ⟨rfl, e_1506, e_1507⟩ | ⟨rfl, e_1508, e_1509⟩
    · exact absurd (e_1459.symm.trans e_1461) (distinctMessages m56.term m2.term (by decide +kernel))
    · exact absurd (e_1459.symm.trans e_1463) (distinctMessages m56.term m4.term (by decide +kernel))
    · exact absurd (e_1459.symm.trans e_1465) (distinctMessages m56.term m17.term (by decide +kernel))
    · exact absurd (e_1459.symm.trans e_1467) (distinctMessages m56.term m34.term (by decide +kernel))
    · exact absurd (e_1459.symm.trans e_1469) (distinctMessages m56.term m35.term (by decide +kernel))
    · exact absurd (e_1459.symm.trans e_1471) (distinctMessages m56.term m252.term (by decide +kernel))
    · exact absurd (e_1459.symm.trans e_1473) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1458.trans e_1474.symm)
    · exact absurd (e_1459.symm.trans e_1477) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_1459.symm.trans e_1479) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1458.trans e_1480.symm)
    · exact absurd (e_1459.symm.trans e_1483) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_1459.symm.trans e_1485) (distinctMessages m56.term m107.term (by decide +kernel))
    · exact absurd (e_1459.symm.trans e_1487) (distinctMessages m56.term m105.term (by decide +kernel))
    · exact absurd (e_1459.symm.trans e_1489) (distinctMessages m56.term m104.term (by decide +kernel))
    · exact absurd (e_1459.symm.trans e_1491) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1458.trans e_1492.symm)
    · exact absurd (e_1459.symm.trans e_1495) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_1459.symm.trans e_1497) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1458.trans e_1498.symm)
    · exact absurd (e_1459.symm.trans e_1501) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_1459.symm.trans e_1503) (distinctMessages m56.term m2.term (by decide +kernel))
    · exact absurd (e_1459.symm.trans e_1505) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1458.trans e_1506.symm)
    · exact absurd (e_1459.symm.trans e_1509) (distinctMessages m56.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_261 with ⟨rfl, e_1512, e_1513⟩ | ⟨rfl, e_1514, e_1515⟩ | ⟨rfl, e_1516, e_1517⟩ | ⟨rfl, e_1518, e_1519⟩ | ⟨rfl, e_1520, e_1521⟩ | ⟨rfl, e_1522, e_1523⟩ | ⟨rfl, e_1524, e_1525⟩ | ⟨rfl, e_1526, e_1527⟩ | ⟨rfl, e_1528, e_1529⟩ | ⟨rfl, e_1530, e_1531⟩ | ⟨rfl, e_1532, e_1533⟩ | ⟨rfl, e_1534, e_1535⟩ | ⟨rfl, e_1536, e_1537⟩ | ⟨rfl, e_1538, e_1539⟩ | ⟨rfl, e_1540, e_1541⟩ | ⟨rfl, e_1542, e_1543⟩ | ⟨rfl, e_1544, e_1545⟩ | ⟨rfl, e_1546, e_1547⟩ | ⟨rfl, e_1548, e_1549⟩ | ⟨rfl, e_1550, e_1551⟩ | ⟨rfl, e_1552, e_1553⟩ | ⟨rfl, e_1554, e_1555⟩ | ⟨rfl, e_1556, e_1557⟩ | ⟨rfl, e_1558, e_1559⟩ | ⟨rfl, e_1560, e_1561⟩
    · exact absurd (e_1511.symm.trans e_1513) (distinctMessages m57.term m2.term (by decide +kernel))
    · exact absurd (e_1511.symm.trans e_1515) (distinctMessages m57.term m4.term (by decide +kernel))
    · exact absurd (e_1511.symm.trans e_1517) (distinctMessages m57.term m17.term (by decide +kernel))
    · exact absurd (e_1511.symm.trans e_1519) (distinctMessages m57.term m34.term (by decide +kernel))
    · exact absurd (e_1511.symm.trans e_1521) (distinctMessages m57.term m35.term (by decide +kernel))
    · exact absurd (e_1511.symm.trans e_1523) (distinctMessages m57.term m252.term (by decide +kernel))
    · exact absurd (e_1511.symm.trans e_1525) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_1511.symm.trans e_1527) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1510.trans e_1528.symm)
    · exact absurd (e_1511.symm.trans e_1531) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_1511.symm.trans e_1533) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1510.trans e_1534.symm)
    · exact absurd (e_1511.symm.trans e_1537) (distinctMessages m57.term m107.term (by decide +kernel))
    · exact absurd (e_1511.symm.trans e_1539) (distinctMessages m57.term m105.term (by decide +kernel))
    · exact absurd (e_1511.symm.trans e_1541) (distinctMessages m57.term m104.term (by decide +kernel))
    · exact absurd (e_1511.symm.trans e_1543) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_1511.symm.trans e_1545) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1510.trans e_1546.symm)
    · exact absurd (e_1511.symm.trans e_1549) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_1511.symm.trans e_1551) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1510.trans e_1552.symm)
    · exact absurd (e_1511.symm.trans e_1555) (distinctMessages m57.term m2.term (by decide +kernel))
    · exact absurd (e_1511.symm.trans e_1557) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_1511.symm.trans e_1559) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1510.trans e_1560.symm)

private theorem law_SingleKeyPerName : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.SingleKeyPerName.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (msg_ltk1 : Message), InDomain sourceTheory.sig .msg msg_ltk1 → (∀ (msg_ltk2 : Message), InDomain sourceTheory.sig .msg msg_ltk2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "KeyGen" [cls msg_A, cls msg_ltk1] time_i) ∧ (observed "KeyGen" [cls msg_A, cls msg_ltk2] time_j)) → (time_i = time_j)))))))
  intro x_1562 _ x_1563 _ x_1564 _ t_1565 t_1566
  rintro ⟨h_1567, h_1568⟩
  rcases rowsA_KeyGen h_1567 with ⟨rfl, e_1569, e_1570⟩ | ⟨rfl, e_1593, e_1594⟩ | ⟨rfl, e_1617, e_1618⟩ | ⟨rfl, e_1641, e_1642⟩ | ⟨rfl, e_1665, e_1666⟩ | ⟨rfl, e_1689, e_1690⟩ | ⟨rfl, e_1713, e_1714⟩ | ⟨rfl, e_1737, e_1738⟩ | ⟨rfl, e_1761, e_1762⟩ | ⟨rfl, e_1785, e_1786⟩ | ⟨rfl, e_1809, e_1810⟩
  · rcases rowsA_KeyGen h_1568 with ⟨rfl, e_1571, e_1572⟩ | ⟨rfl, e_1573, e_1574⟩ | ⟨rfl, e_1575, e_1576⟩ | ⟨rfl, e_1577, e_1578⟩ | ⟨rfl, e_1579, e_1580⟩ | ⟨rfl, e_1581, e_1582⟩ | ⟨rfl, e_1583, e_1584⟩ | ⟨rfl, e_1585, e_1586⟩ | ⟨rfl, e_1587, e_1588⟩ | ⟨rfl, e_1589, e_1590⟩ | ⟨rfl, e_1591, e_1592⟩
    · decide
    · exact absurd (e_1569.symm.trans e_1573) (distinctMessages m17.term m56.term (by decide +kernel))
    · exact absurd (e_1569.symm.trans e_1575) (distinctMessages m17.term m57.term (by decide +kernel))
    · exact absurd (e_1569.symm.trans e_1577) (distinctMessages m17.term m2.term (by decide +kernel))
    · exact absurd (e_1569.symm.trans e_1579) (distinctMessages m17.term m107.term (by decide +kernel))
    · exact absurd (e_1569.symm.trans e_1581) (distinctMessages m17.term m105.term (by decide +kernel))
    · exact absurd (e_1569.symm.trans e_1583) (distinctMessages m17.term m104.term (by decide +kernel))
    · exact absurd (e_1569.symm.trans e_1585) (distinctMessages m17.term m34.term (by decide +kernel))
    · exact absurd (e_1569.symm.trans e_1587) (distinctMessages m17.term m35.term (by decide +kernel))
    · exact absurd (e_1569.symm.trans e_1589) (distinctMessages m17.term m252.term (by decide +kernel))
    · exact absurd (e_1569.symm.trans e_1591) (distinctMessages m17.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_1568 with ⟨rfl, e_1595, e_1596⟩ | ⟨rfl, e_1597, e_1598⟩ | ⟨rfl, e_1599, e_1600⟩ | ⟨rfl, e_1601, e_1602⟩ | ⟨rfl, e_1603, e_1604⟩ | ⟨rfl, e_1605, e_1606⟩ | ⟨rfl, e_1607, e_1608⟩ | ⟨rfl, e_1609, e_1610⟩ | ⟨rfl, e_1611, e_1612⟩ | ⟨rfl, e_1613, e_1614⟩ | ⟨rfl, e_1615, e_1616⟩
    · exact absurd (e_1593.symm.trans e_1595) (distinctMessages m56.term m17.term (by decide +kernel))
    · decide
    · exact absurd (e_1593.symm.trans e_1599) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_1593.symm.trans e_1601) (distinctMessages m56.term m2.term (by decide +kernel))
    · exact absurd (e_1593.symm.trans e_1603) (distinctMessages m56.term m107.term (by decide +kernel))
    · exact absurd (e_1593.symm.trans e_1605) (distinctMessages m56.term m105.term (by decide +kernel))
    · exact absurd (e_1593.symm.trans e_1607) (distinctMessages m56.term m104.term (by decide +kernel))
    · exact absurd (e_1593.symm.trans e_1609) (distinctMessages m56.term m34.term (by decide +kernel))
    · exact absurd (e_1593.symm.trans e_1611) (distinctMessages m56.term m35.term (by decide +kernel))
    · exact absurd (e_1593.symm.trans e_1613) (distinctMessages m56.term m252.term (by decide +kernel))
    · exact absurd (e_1593.symm.trans e_1615) (distinctMessages m56.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_1568 with ⟨rfl, e_1619, e_1620⟩ | ⟨rfl, e_1621, e_1622⟩ | ⟨rfl, e_1623, e_1624⟩ | ⟨rfl, e_1625, e_1626⟩ | ⟨rfl, e_1627, e_1628⟩ | ⟨rfl, e_1629, e_1630⟩ | ⟨rfl, e_1631, e_1632⟩ | ⟨rfl, e_1633, e_1634⟩ | ⟨rfl, e_1635, e_1636⟩ | ⟨rfl, e_1637, e_1638⟩ | ⟨rfl, e_1639, e_1640⟩
    · exact absurd (e_1617.symm.trans e_1619) (distinctMessages m57.term m17.term (by decide +kernel))
    · exact absurd (e_1617.symm.trans e_1621) (distinctMessages m57.term m56.term (by decide +kernel))
    · decide
    · exact absurd (e_1617.symm.trans e_1625) (distinctMessages m57.term m2.term (by decide +kernel))
    · exact absurd (e_1617.symm.trans e_1627) (distinctMessages m57.term m107.term (by decide +kernel))
    · exact absurd (e_1617.symm.trans e_1629) (distinctMessages m57.term m105.term (by decide +kernel))
    · exact absurd (e_1617.symm.trans e_1631) (distinctMessages m57.term m104.term (by decide +kernel))
    · exact absurd (e_1617.symm.trans e_1633) (distinctMessages m57.term m34.term (by decide +kernel))
    · exact absurd (e_1617.symm.trans e_1635) (distinctMessages m57.term m35.term (by decide +kernel))
    · exact absurd (e_1617.symm.trans e_1637) (distinctMessages m57.term m252.term (by decide +kernel))
    · exact absurd (e_1617.symm.trans e_1639) (distinctMessages m57.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_1568 with ⟨rfl, e_1643, e_1644⟩ | ⟨rfl, e_1645, e_1646⟩ | ⟨rfl, e_1647, e_1648⟩ | ⟨rfl, e_1649, e_1650⟩ | ⟨rfl, e_1651, e_1652⟩ | ⟨rfl, e_1653, e_1654⟩ | ⟨rfl, e_1655, e_1656⟩ | ⟨rfl, e_1657, e_1658⟩ | ⟨rfl, e_1659, e_1660⟩ | ⟨rfl, e_1661, e_1662⟩ | ⟨rfl, e_1663, e_1664⟩
    · exact absurd (e_1641.symm.trans e_1643) (distinctMessages m2.term m17.term (by decide +kernel))
    · exact absurd (e_1641.symm.trans e_1645) (distinctMessages m2.term m56.term (by decide +kernel))
    · exact absurd (e_1641.symm.trans e_1647) (distinctMessages m2.term m57.term (by decide +kernel))
    · decide
    · exact absurd (e_1641.symm.trans e_1651) (distinctMessages m2.term m107.term (by decide +kernel))
    · exact absurd (e_1641.symm.trans e_1653) (distinctMessages m2.term m105.term (by decide +kernel))
    · exact absurd (e_1641.symm.trans e_1655) (distinctMessages m2.term m104.term (by decide +kernel))
    · exact absurd (e_1641.symm.trans e_1657) (distinctMessages m2.term m34.term (by decide +kernel))
    · exact absurd (e_1641.symm.trans e_1659) (distinctMessages m2.term m35.term (by decide +kernel))
    · exact absurd (e_1641.symm.trans e_1661) (distinctMessages m2.term m252.term (by decide +kernel))
    · exact absurd (e_1641.symm.trans e_1663) (distinctMessages m2.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_1568 with ⟨rfl, e_1667, e_1668⟩ | ⟨rfl, e_1669, e_1670⟩ | ⟨rfl, e_1671, e_1672⟩ | ⟨rfl, e_1673, e_1674⟩ | ⟨rfl, e_1675, e_1676⟩ | ⟨rfl, e_1677, e_1678⟩ | ⟨rfl, e_1679, e_1680⟩ | ⟨rfl, e_1681, e_1682⟩ | ⟨rfl, e_1683, e_1684⟩ | ⟨rfl, e_1685, e_1686⟩ | ⟨rfl, e_1687, e_1688⟩
    · exact absurd (e_1665.symm.trans e_1667) (distinctMessages m107.term m17.term (by decide +kernel))
    · exact absurd (e_1665.symm.trans e_1669) (distinctMessages m107.term m56.term (by decide +kernel))
    · exact absurd (e_1665.symm.trans e_1671) (distinctMessages m107.term m57.term (by decide +kernel))
    · exact absurd (e_1665.symm.trans e_1673) (distinctMessages m107.term m2.term (by decide +kernel))
    · decide
    · exact absurd (e_1665.symm.trans e_1677) (distinctMessages m107.term m105.term (by decide +kernel))
    · exact absurd (e_1665.symm.trans e_1679) (distinctMessages m107.term m104.term (by decide +kernel))
    · exact absurd (e_1665.symm.trans e_1681) (distinctMessages m107.term m34.term (by decide +kernel))
    · exact absurd (e_1665.symm.trans e_1683) (distinctMessages m107.term m35.term (by decide +kernel))
    · exact absurd (e_1665.symm.trans e_1685) (distinctMessages m107.term m252.term (by decide +kernel))
    · exact absurd (e_1665.symm.trans e_1687) (distinctMessages m107.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_1568 with ⟨rfl, e_1691, e_1692⟩ | ⟨rfl, e_1693, e_1694⟩ | ⟨rfl, e_1695, e_1696⟩ | ⟨rfl, e_1697, e_1698⟩ | ⟨rfl, e_1699, e_1700⟩ | ⟨rfl, e_1701, e_1702⟩ | ⟨rfl, e_1703, e_1704⟩ | ⟨rfl, e_1705, e_1706⟩ | ⟨rfl, e_1707, e_1708⟩ | ⟨rfl, e_1709, e_1710⟩ | ⟨rfl, e_1711, e_1712⟩
    · exact absurd (e_1689.symm.trans e_1691) (distinctMessages m105.term m17.term (by decide +kernel))
    · exact absurd (e_1689.symm.trans e_1693) (distinctMessages m105.term m56.term (by decide +kernel))
    · exact absurd (e_1689.symm.trans e_1695) (distinctMessages m105.term m57.term (by decide +kernel))
    · exact absurd (e_1689.symm.trans e_1697) (distinctMessages m105.term m2.term (by decide +kernel))
    · exact absurd (e_1689.symm.trans e_1699) (distinctMessages m105.term m107.term (by decide +kernel))
    · decide
    · exact absurd (e_1689.symm.trans e_1703) (distinctMessages m105.term m104.term (by decide +kernel))
    · exact absurd (e_1689.symm.trans e_1705) (distinctMessages m105.term m34.term (by decide +kernel))
    · exact absurd (e_1689.symm.trans e_1707) (distinctMessages m105.term m35.term (by decide +kernel))
    · exact absurd (e_1689.symm.trans e_1709) (distinctMessages m105.term m252.term (by decide +kernel))
    · exact absurd (e_1689.symm.trans e_1711) (distinctMessages m105.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_1568 with ⟨rfl, e_1715, e_1716⟩ | ⟨rfl, e_1717, e_1718⟩ | ⟨rfl, e_1719, e_1720⟩ | ⟨rfl, e_1721, e_1722⟩ | ⟨rfl, e_1723, e_1724⟩ | ⟨rfl, e_1725, e_1726⟩ | ⟨rfl, e_1727, e_1728⟩ | ⟨rfl, e_1729, e_1730⟩ | ⟨rfl, e_1731, e_1732⟩ | ⟨rfl, e_1733, e_1734⟩ | ⟨rfl, e_1735, e_1736⟩
    · exact absurd (e_1713.symm.trans e_1715) (distinctMessages m104.term m17.term (by decide +kernel))
    · exact absurd (e_1713.symm.trans e_1717) (distinctMessages m104.term m56.term (by decide +kernel))
    · exact absurd (e_1713.symm.trans e_1719) (distinctMessages m104.term m57.term (by decide +kernel))
    · exact absurd (e_1713.symm.trans e_1721) (distinctMessages m104.term m2.term (by decide +kernel))
    · exact absurd (e_1713.symm.trans e_1723) (distinctMessages m104.term m107.term (by decide +kernel))
    · exact absurd (e_1713.symm.trans e_1725) (distinctMessages m104.term m105.term (by decide +kernel))
    · decide
    · exact absurd (e_1713.symm.trans e_1729) (distinctMessages m104.term m34.term (by decide +kernel))
    · exact absurd (e_1713.symm.trans e_1731) (distinctMessages m104.term m35.term (by decide +kernel))
    · exact absurd (e_1713.symm.trans e_1733) (distinctMessages m104.term m252.term (by decide +kernel))
    · exact absurd (e_1713.symm.trans e_1735) (distinctMessages m104.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_1568 with ⟨rfl, e_1739, e_1740⟩ | ⟨rfl, e_1741, e_1742⟩ | ⟨rfl, e_1743, e_1744⟩ | ⟨rfl, e_1745, e_1746⟩ | ⟨rfl, e_1747, e_1748⟩ | ⟨rfl, e_1749, e_1750⟩ | ⟨rfl, e_1751, e_1752⟩ | ⟨rfl, e_1753, e_1754⟩ | ⟨rfl, e_1755, e_1756⟩ | ⟨rfl, e_1757, e_1758⟩ | ⟨rfl, e_1759, e_1760⟩
    · exact absurd (e_1737.symm.trans e_1739) (distinctMessages m34.term m17.term (by decide +kernel))
    · exact absurd (e_1737.symm.trans e_1741) (distinctMessages m34.term m56.term (by decide +kernel))
    · exact absurd (e_1737.symm.trans e_1743) (distinctMessages m34.term m57.term (by decide +kernel))
    · exact absurd (e_1737.symm.trans e_1745) (distinctMessages m34.term m2.term (by decide +kernel))
    · exact absurd (e_1737.symm.trans e_1747) (distinctMessages m34.term m107.term (by decide +kernel))
    · exact absurd (e_1737.symm.trans e_1749) (distinctMessages m34.term m105.term (by decide +kernel))
    · exact absurd (e_1737.symm.trans e_1751) (distinctMessages m34.term m104.term (by decide +kernel))
    · decide
    · exact absurd (e_1737.symm.trans e_1755) (distinctMessages m34.term m35.term (by decide +kernel))
    · exact absurd (e_1737.symm.trans e_1757) (distinctMessages m34.term m252.term (by decide +kernel))
    · exact absurd (e_1737.symm.trans e_1759) (distinctMessages m34.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_1568 with ⟨rfl, e_1763, e_1764⟩ | ⟨rfl, e_1765, e_1766⟩ | ⟨rfl, e_1767, e_1768⟩ | ⟨rfl, e_1769, e_1770⟩ | ⟨rfl, e_1771, e_1772⟩ | ⟨rfl, e_1773, e_1774⟩ | ⟨rfl, e_1775, e_1776⟩ | ⟨rfl, e_1777, e_1778⟩ | ⟨rfl, e_1779, e_1780⟩ | ⟨rfl, e_1781, e_1782⟩ | ⟨rfl, e_1783, e_1784⟩
    · exact absurd (e_1761.symm.trans e_1763) (distinctMessages m35.term m17.term (by decide +kernel))
    · exact absurd (e_1761.symm.trans e_1765) (distinctMessages m35.term m56.term (by decide +kernel))
    · exact absurd (e_1761.symm.trans e_1767) (distinctMessages m35.term m57.term (by decide +kernel))
    · exact absurd (e_1761.symm.trans e_1769) (distinctMessages m35.term m2.term (by decide +kernel))
    · exact absurd (e_1761.symm.trans e_1771) (distinctMessages m35.term m107.term (by decide +kernel))
    · exact absurd (e_1761.symm.trans e_1773) (distinctMessages m35.term m105.term (by decide +kernel))
    · exact absurd (e_1761.symm.trans e_1775) (distinctMessages m35.term m104.term (by decide +kernel))
    · exact absurd (e_1761.symm.trans e_1777) (distinctMessages m35.term m34.term (by decide +kernel))
    · decide
    · exact absurd (e_1761.symm.trans e_1781) (distinctMessages m35.term m252.term (by decide +kernel))
    · exact absurd (e_1761.symm.trans e_1783) (distinctMessages m35.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_1568 with ⟨rfl, e_1787, e_1788⟩ | ⟨rfl, e_1789, e_1790⟩ | ⟨rfl, e_1791, e_1792⟩ | ⟨rfl, e_1793, e_1794⟩ | ⟨rfl, e_1795, e_1796⟩ | ⟨rfl, e_1797, e_1798⟩ | ⟨rfl, e_1799, e_1800⟩ | ⟨rfl, e_1801, e_1802⟩ | ⟨rfl, e_1803, e_1804⟩ | ⟨rfl, e_1805, e_1806⟩ | ⟨rfl, e_1807, e_1808⟩
    · exact absurd (e_1785.symm.trans e_1787) (distinctMessages m252.term m17.term (by decide +kernel))
    · exact absurd (e_1785.symm.trans e_1789) (distinctMessages m252.term m56.term (by decide +kernel))
    · exact absurd (e_1785.symm.trans e_1791) (distinctMessages m252.term m57.term (by decide +kernel))
    · exact absurd (e_1785.symm.trans e_1793) (distinctMessages m252.term m2.term (by decide +kernel))
    · exact absurd (e_1785.symm.trans e_1795) (distinctMessages m252.term m107.term (by decide +kernel))
    · exact absurd (e_1785.symm.trans e_1797) (distinctMessages m252.term m105.term (by decide +kernel))
    · exact absurd (e_1785.symm.trans e_1799) (distinctMessages m252.term m104.term (by decide +kernel))
    · exact absurd (e_1785.symm.trans e_1801) (distinctMessages m252.term m34.term (by decide +kernel))
    · exact absurd (e_1785.symm.trans e_1803) (distinctMessages m252.term m35.term (by decide +kernel))
    · decide
    · exact absurd (e_1785.symm.trans e_1807) (distinctMessages m252.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_1568 with ⟨rfl, e_1811, e_1812⟩ | ⟨rfl, e_1813, e_1814⟩ | ⟨rfl, e_1815, e_1816⟩ | ⟨rfl, e_1817, e_1818⟩ | ⟨rfl, e_1819, e_1820⟩ | ⟨rfl, e_1821, e_1822⟩ | ⟨rfl, e_1823, e_1824⟩ | ⟨rfl, e_1825, e_1826⟩ | ⟨rfl, e_1827, e_1828⟩ | ⟨rfl, e_1829, e_1830⟩ | ⟨rfl, e_1831, e_1832⟩
    · exact absurd (e_1809.symm.trans e_1811) (distinctMessages m55.term m17.term (by decide +kernel))
    · exact absurd (e_1809.symm.trans e_1813) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_1809.symm.trans e_1815) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact absurd (e_1809.symm.trans e_1817) (distinctMessages m55.term m2.term (by decide +kernel))
    · exact absurd (e_1809.symm.trans e_1819) (distinctMessages m55.term m107.term (by decide +kernel))
    · exact absurd (e_1809.symm.trans e_1821) (distinctMessages m55.term m105.term (by decide +kernel))
    · exact absurd (e_1809.symm.trans e_1823) (distinctMessages m55.term m104.term (by decide +kernel))
    · exact absurd (e_1809.symm.trans e_1825) (distinctMessages m55.term m34.term (by decide +kernel))
    · exact absurd (e_1809.symm.trans e_1827) (distinctMessages m55.term m35.term (by decide +kernel))
    · exact absurd (e_1809.symm.trans e_1829) (distinctMessages m55.term m252.term (by decide +kernel))
    · decide

private theorem law_Naming_Structure : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.Naming_Structure.deep := by
  intro θ _
  change (∀ (msg_zone : Message), InDomain sourceTheory.sig .msg msg_zone → (∀ (msg_name : Message), InDomain sourceTheory.sig .msg msg_name → (∀ (time_i : Rat), ((observed "NameInZone" [cls msg_zone, cls msg_name] time_i) → (((EqE sourceTheory.sig.equations msg_zone m13.term) ∧ (EqE sourceTheory.sig.equations msg_name m191.term)) ∨ ((EqE sourceTheory.sig.equations msg_zone m43.term) ∧ (EqE sourceTheory.sig.equations msg_name m191.term)))))))
  intro x_1833 _ x_1834 _ t_1835
  rintro h_1836
  rcases rowsA_NameInZone h_1836 with ⟨rfl, e_1837, e_1838⟩
  refine Or.inr (?_)
  refine ⟨?_, ?_⟩
  · exact Msg.cls_eq_iff.mp e_1837
  · exact Msg.cls_eq_iff.mp e_1838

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

theorem refutation : ¬ RHINE_Protocol_NSDI23_Revision.E2E_Authenticity_Robust_Trust_With_Update := by
  intro claim
  let b : GroundBindings sourceTheory.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  have claimed := claim (actionsTrace witness) admissible θ b.sorted
  change (∀ (msg_P : Message), InDomain sourceTheory.sig .msg msg_P → (∀ (msg_C_0 : Message), InDomain sourceTheory.sig .msg msg_C_0 → (∀ (msg_zskC_0 : Message), InDomain sourceTheory.sig .msg msg_zskC_0 → (∀ (msg_CA_0 : Message), InDomain sourceTheory.sig .msg msg_CA_0 → (∀ (msg_L1_0 : Message), InDomain sourceTheory.sig .msg msg_L1_0 → (∀ (msg_L2_0 : Message), InDomain sourceTheory.sig .msg msg_L2_0 → (∀ (msg_C_1 : Message), InDomain sourceTheory.sig .msg msg_C_1 → (∀ (msg_zskC_1 : Message), InDomain sourceTheory.sig .msg msg_zskC_1 → (∀ (msg_CA_1 : Message), InDomain sourceTheory.sig .msg msg_CA_1 → (∀ (msg_L1_1 : Message), InDomain sourceTheory.sig .msg msg_L1_1 → (∀ (msg_L2_1 : Message), InDomain sourceTheory.sig .msg msg_L2_1 → (∀ (msg_zskC : Message), InDomain sourceTheory.sig .msg msg_zskC → (∀ (msg_CA : Message), InDomain sourceTheory.sig .msg msg_CA → (∀ (msg_L1 : Message), InDomain sourceTheory.sig .msg msg_L1 → (∀ (msg_L2 : Message), InDomain sourceTheory.sig .msg msg_L2 → (∀ (msg_zone : Message), InDomain sourceTheory.sig .msg msg_zone → (∀ (msg_U : Message), InDomain sourceTheory.sig .msg msg_U → (∀ (time_i1 : Rat), (∀ (time_i2 : Rat), (∀ (time_i3 : Rat), (((observed "ChildZoneDelegated" [cls m32.term, cls m43.term, cls msg_P, cls msg_C_0, cls msg_zskC_0, cls msg_CA_0, cls msg_L1_0, cls msg_L2_0] time_i1) ∧ ((observed "ChildZoneUpdated" [cls m135.term, cls m43.term, cls msg_C_1, cls msg_zskC_0, cls msg_zskC_1, cls msg_CA_1, cls msg_L1_1, cls msg_L2_1] time_i2) ∧ ((observed "UserAcceptAnswer" [cls m195.term, cls msg_zone, cls msg_U, cls m191.term, cls (.app "pk" [msg_zskC]), cls msg_CA, cls msg_L1, cls msg_L2] time_i3) ∧ ((¬ (∃ (time_j : Rat), ((observed "Compromised" [cls msg_L1] time_j) ∧ (time_i2 < time_j)))) ∨ (¬ (∃ (time_j : Rat), ((observed "Compromised" [cls msg_L2] time_j) ∧ (time_i2 < time_j)))))))) → ((EqE sourceTheory.sig.equations msg_zone m43.term) ∧ ((EqE sourceTheory.sig.equations msg_zskC_1 msg_zskC) ∧ ((EqE sourceTheory.sig.equations msg_CA_1 msg_CA) ∧ ((EqE sourceTheory.sig.equations msg_L1_1 msg_L1) ∧ (EqE sourceTheory.sig.equations msg_L2_1 msg_L2)))))))))))))))))))))))))) at claimed
  have h_1839 := claimed m4.term m4.built m2.term m2.built m53.term m53.built m55.term m55.built m56.term m56.built m57.term m57.built m2.term m2.built m136.term m136.built m55.term m55.built m56.term m56.built m57.term m57.built m198.term m198.built m55.term m55.built m56.term m56.built m57.term m57.built m43.term m43.built m269.term m269.built 132 193 246
  have h_1840 := h_1839 (by
      refine ⟨?_, ?_⟩
      · exact (hasAction_sound (i := 131) (rep := rep) («as» := witness) (name := "ChildZoneDelegated") (args := [m32.term, m43.term, m4.term, m2.term, m53.term, m55.term, m56.term, m57.term]) (by decide +kernel))
      · refine ⟨?_, ?_⟩
        · exact (hasAction_sound (i := 192) (rep := rep) («as» := witness) (name := "ChildZoneUpdated") (args := [m135.term, m43.term, m2.term, m53.term, m136.term, m55.term, m56.term, m57.term]) (by decide +kernel))
        · refine ⟨?_, ?_⟩
          · exact (hasAction_sound (i := 245) (rep := rep) («as» := witness) (name := "UserAcceptAnswer") (args := [m195.term, m43.term, m269.term, m191.term, (.app "pk" [m198.term]), m55.term, m56.term, m57.term]) (by decide +kernel))
          · refine Or.inl ?_
            rintro ⟨t_1842, ⟨h_1843, h_1844⟩⟩
            rcases rowsA_Compromised h_1843 with ⟨rfl, e_1845⟩ | ⟨rfl, e_1846⟩ | ⟨rfl, e_1847⟩ | ⟨rfl, e_1848⟩ | ⟨rfl, e_1849⟩ | ⟨rfl, e_1850⟩ | ⟨rfl, e_1851⟩ | ⟨rfl, e_1852⟩
            · exact absurd h_1844 (by decide)
            · exact absurd e_1846 (distinctMessages m56.term m57.term (by decide +kernel))
            · exact absurd e_1847 (distinctMessages m56.term m105.term (by decide +kernel))
            · exact absurd e_1848 (distinctMessages m56.term m104.term (by decide +kernel))
            · exact absurd e_1849 (distinctMessages m56.term m107.term (by decide +kernel))
            · exact absurd h_1844 (by decide)
            · exact absurd e_1851 (distinctMessages m56.term m57.term (by decide +kernel))
            · exact absurd e_1852 (distinctMessages m56.term m55.term (by decide +kernel)))
  obtain ⟨h_1853, ⟨h_1854, ⟨h_1855, ⟨h_1856, h_1857⟩⟩⟩⟩ := h_1840
  exact absurd (Msg.cls_eq_iff.mpr h_1854) (distinctMessages m136.term m198.term (by decide +kernel))

#tamarin_check_axioms refutation

end RHINE_Protocol_NSDI23_Revision.E2E_Authenticity_Robust_Trust_With_Update
