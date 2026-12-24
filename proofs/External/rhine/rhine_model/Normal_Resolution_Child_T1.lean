import External.rhine.rhine_model.Trace
import TamarinDyLean.ProtocolProofs.GroundAC

namespace RHINE_Protocol_NSDI23_Revision.Normal_Resolution_Child_T1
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
private def m7 : Value sourceTheory.sig := .fresh 15
private def m8 : Value sourceTheory.sig := .app "pk" [m7] (by decide)
private def m9 : Value sourceTheory.sig := .fresh 20
private def m10 : Value sourceTheory.sig := .app "pk" [m9] (by decide)
private def m11 : Value sourceTheory.sig := .pub "DSum"
private def m12 : Value sourceTheory.sig := .pub "Parent"
private def m13 : Value sourceTheory.sig := .app "zone" [m12] (by decide)
private def m14 : Value sourceTheory.sig := .pub "TBSCert"
private def m15 : Value sourceTheory.sig := .fresh 25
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
private def m38 : Value sourceTheory.sig := .fresh 6
private def m39 : Value sourceTheory.sig := .app "sign" [m37, m38] (by decide)
private def m40 : Value sourceTheory.sig := .app "pair" [m37, m39] (by decide)
private def m41 : Value sourceTheory.sig := .app "pair" [m33, m40] (by decide)
private def m42 : Value sourceTheory.sig := .pub "ChildX"
private def m43 : Value sourceTheory.sig := .app "zone" [m42] (by decide)
private def m44 : Value sourceTheory.sig := .fresh 37
private def m45 : Value sourceTheory.sig := .app "pk" [m44] (by decide)
private def m46 : Value sourceTheory.sig := .fresh 46
private def m47 : Value sourceTheory.sig := .app "pk" [m46] (by decide)
private def m48 : Value sourceTheory.sig := .fresh 53
private def m49 : Value sourceTheory.sig := .app "pk" [m48] (by decide)
private def m50 : Value sourceTheory.sig := .fresh 60
private def m51 : Value sourceTheory.sig := .app "pk" [m50] (by decide)
private def m52 : Value sourceTheory.sig := .pub "SDReq"
private def m53 : Value sourceTheory.sig := .pub "$CA.1"
private def m54 : Value sourceTheory.sig := .pub "$L1.1"
private def m55 : Value sourceTheory.sig := .pub "$L2.1"
private def m56 : Value sourceTheory.sig := .app "pair" [m54, m55] (by decide)
private def m57 : Value sourceTheory.sig := .app "pair" [m53, m56] (by decide)
private def m58 : Value sourceTheory.sig := .app "pair" [m4, m57] (by decide)
private def m59 : Value sourceTheory.sig := .app "pair" [m45, m58] (by decide)
private def m60 : Value sourceTheory.sig := .app "pair" [m2, m59] (by decide)
private def m61 : Value sourceTheory.sig := .app "pair" [m43, m60] (by decide)
private def m62 : Value sourceTheory.sig := .app "pair" [m32, m61] (by decide)
private def m63 : Value sourceTheory.sig := .app "pair" [m52, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "sign" [m63, m44] (by decide)
private def m65 : Value sourceTheory.sig := .app "pair" [m63, m64] (by decide)
private def m66 : Value sourceTheory.sig := .app "pair" [m4, m65] (by decide)
private def m67 : Value sourceTheory.sig := .app "pair" [m2, m66] (by decide)
private def m68 : Value sourceTheory.sig := .pub "SDApproval"
private def m69 : Value sourceTheory.sig := .app "h" [m65] (by decide)
private def m70 : Value sourceTheory.sig := .app "pair" [m68, m69] (by decide)
private def m71 : Value sourceTheory.sig := .app "sign" [m70, m15] (by decide)
private def m72 : Value sourceTheory.sig := .app "pair" [m71, m41] (by decide)
private def m73 : Value sourceTheory.sig := .app "pair" [m2, m72] (by decide)
private def m74 : Value sourceTheory.sig := .app "pair" [m4, m73] (by decide)
private def m75 : Value sourceTheory.sig := .pub "$L1_P"
private def m76 : Value sourceTheory.sig := .pub "$L2_P"
private def m77 : Value sourceTheory.sig := .app "pair" [m75, m76] (by decide)
private def m78 : Value sourceTheory.sig := .app "pair" [m21, m77] (by decide)
private def m79 : Value sourceTheory.sig := .pub "?rcP_sig"
private def m80 : Value sourceTheory.sig := .app "pair" [m78, m79] (by decide)
private def m81 : Value sourceTheory.sig := .app "pair" [m33, m80] (by decide)
private def m82 : Value sourceTheory.sig := .app "pair" [m71, m81] (by decide)
private def m83 : Value sourceTheory.sig := .app "pair" [m65, m82] (by decide)
private def m84 : Value sourceTheory.sig := .app "pair" [m53, m83] (by decide)
private def m85 : Value sourceTheory.sig := .app "pair" [m2, m84] (by decide)
private def m86 : Value sourceTheory.sig := .app "pair" [m30, m32] (by decide)
private def m87 : Value sourceTheory.sig := .app "sign" [m86, m48] (by decide)
private def m88 : Value sourceTheory.sig := .app "sign" [m86, m50] (by decide)
private def m89 : Value sourceTheory.sig := .pub "PreLog"
private def m90 : Value sourceTheory.sig := .app "pair" [m45, m53] (by decide)
private def m91 : Value sourceTheory.sig := .app "pair" [m2, m90] (by decide)
private def m92 : Value sourceTheory.sig := .app "pair" [m43, m91] (by decide)
private def m93 : Value sourceTheory.sig := .app "pair" [m14, m92] (by decide)
private def m94 : Value sourceTheory.sig := .app "pair" [m71, m93] (by decide)
private def m95 : Value sourceTheory.sig := .app "pair" [m65, m94] (by decide)
private def m96 : Value sourceTheory.sig := .app "pair" [m89, m95] (by decide)
private def m97 : Value sourceTheory.sig := .app "sign" [m96, m46] (by decide)
private def m98 : Value sourceTheory.sig := .app "pair" [m96, m97] (by decide)
private def m99 : Value sourceTheory.sig := .app "pair" [m55, m98] (by decide)
private def m100 : Value sourceTheory.sig := .app "pair" [m54, m99] (by decide)
private def m101 : Value sourceTheory.sig := .app "pair" [m53, m100] (by decide)
private def m102 : Value sourceTheory.sig := .pub "$L1_P.1"
private def m103 : Value sourceTheory.sig := .pub "$L2_P.1"
private def m104 : Value sourceTheory.sig := .app "pair" [m102, m103] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m21, m104] (by decide)
private def m106 : Value sourceTheory.sig := .pub "?rcP_sig.1"
private def m107 : Value sourceTheory.sig := .app "pair" [m105, m106] (by decide)
private def m108 : Value sourceTheory.sig := .app "pair" [m33, m107] (by decide)
private def m109 : Value sourceTheory.sig := .app "pair" [m98, m108] (by decide)
private def m110 : Value sourceTheory.sig := .app "pair" [m55, m109] (by decide)
private def m111 : Value sourceTheory.sig := .app "pair" [m54, m110] (by decide)
private def m112 : Value sourceTheory.sig := .app "pair" [m53, m111] (by decide)
private def m113 : Value sourceTheory.sig := .pub "LogAttest"
private def m114 : Value sourceTheory.sig := .app "h" [m93] (by decide)
private def m115 : Value sourceTheory.sig := .app "pair" [m43, m114] (by decide)
private def m116 : Value sourceTheory.sig := .app "pair" [m55, m115] (by decide)
private def m117 : Value sourceTheory.sig := .app "pair" [m54, m116] (by decide)
private def m118 : Value sourceTheory.sig := .app "pair" [m53, m117] (by decide)
private def m119 : Value sourceTheory.sig := .app "pair" [m32, m118] (by decide)
private def m120 : Value sourceTheory.sig := .app "pair" [m54, m119] (by decide)
private def m121 : Value sourceTheory.sig := .app "h" [m120] (by decide)
private def m122 : Value sourceTheory.sig := .app "pair" [m113, m121] (by decide)
private def m123 : Value sourceTheory.sig := .app "sign" [m122, m48] (by decide)
private def m124 : Value sourceTheory.sig := .app "pair" [m55, m119] (by decide)
private def m125 : Value sourceTheory.sig := .app "h" [m124] (by decide)
private def m126 : Value sourceTheory.sig := .app "pair" [m113, m125] (by decide)
private def m127 : Value sourceTheory.sig := .app "sign" [m126, m50] (by decide)
private def m128 : Value sourceTheory.sig := .app "pair" [m123, m127] (by decide)
private def m129 : Value sourceTheory.sig := .app "pair" [m53, m128] (by decide)
private def m130 : Value sourceTheory.sig := .app "pair" [m55, m129] (by decide)
private def m131 : Value sourceTheory.sig := .app "pair" [m54, m130] (by decide)
private def m132 : Value sourceTheory.sig := .pub "DTAdd"
private def m133 : Value sourceTheory.sig := .app "pair" [m119, m128] (by decide)
private def m134 : Value sourceTheory.sig := .app "pair" [m54, m133] (by decide)
private def m135 : Value sourceTheory.sig := .app "pair" [m132, m134] (by decide)
private def m136 : Value sourceTheory.sig := .app "sign" [m135, m46] (by decide)
private def m137 : Value sourceTheory.sig := .app "pair" [m135, m136] (by decide)
private def m138 : Value sourceTheory.sig := .app "pair" [m54, m137] (by decide)
private def m139 : Value sourceTheory.sig := .app "pair" [m53, m138] (by decide)
private def m140 : Value sourceTheory.sig := .pub "LogCfm"
private def m141 : Value sourceTheory.sig := .app "h" [m119] (by decide)
private def m142 : Value sourceTheory.sig := .app "pair" [m54, m141] (by decide)
private def m143 : Value sourceTheory.sig := .app "pair" [m140, m142] (by decide)
private def m144 : Value sourceTheory.sig := .app "sign" [m143, m48] (by decide)
private def m145 : Value sourceTheory.sig := .app "pair" [m143, m144] (by decide)
private def m146 : Value sourceTheory.sig := .app "pair" [m53, m145] (by decide)
private def m147 : Value sourceTheory.sig := .app "pair" [m54, m146] (by decide)
private def m148 : Value sourceTheory.sig := .app "pair" [m93, m56] (by decide)
private def m149 : Value sourceTheory.sig := .app "sign" [m148, m46] (by decide)
private def m150 : Value sourceTheory.sig := .app "pair" [m148, m149] (by decide)
private def m151 : Value sourceTheory.sig := .app "pair" [m33, m150] (by decide)
private def m152 : Value sourceTheory.sig := .app "pair" [m2, m151] (by decide)
private def m153 : Value sourceTheory.sig := .app "pair" [m53, m152] (by decide)
private def m154 : Value sourceTheory.sig := .app "pair" [m127, m145] (by decide)
private def m155 : Value sourceTheory.sig := .app "pair" [m123, m154] (by decide)
private def m156 : Value sourceTheory.sig := .app "pair" [m151, m155] (by decide)
private def m157 : Value sourceTheory.sig := .app "pair" [m2, m156] (by decide)
private def m158 : Value sourceTheory.sig := .app "pair" [m53, m157] (by decide)
private def m159 : Value sourceTheory.sig := .pub "T1"
private def m160 : Value sourceTheory.sig := .app "epoch" [m159] (by decide)
private def m161 : Value sourceTheory.sig := .app "pair" [m43, m25] (by decide)
private def m162 : Value sourceTheory.sig := .app "pair" [m23, m161] (by decide)
private def m163 : Value sourceTheory.sig := .app "pair" [m22, m162] (by decide)
private def m164 : Value sourceTheory.sig := .app "pair" [m13, m163] (by decide)
private def m165 : Value sourceTheory.sig := .app "pair" [m11, m164] (by decide)
private def m166 : Value sourceTheory.sig := .app "pair" [m114, m27] (by decide)
private def m167 : Value sourceTheory.sig := .app "pair" [m43, m166] (by decide)
private def m168 : Value sourceTheory.sig := .app "pair" [m11, m167] (by decide)
private def m169 : Value sourceTheory.sig := .app "pair" [m168, m160] (by decide)
private def m170 : Value sourceTheory.sig := .app "sign" [m169, m48] (by decide)
private def m171 : Value sourceTheory.sig := .app "sign" [m169, m50] (by decide)
private def m172 : Value sourceTheory.sig := .pub "NameX"
private def m173 : Value sourceTheory.sig := .app "name" [m172] (by decide)
private def m174 : Value sourceTheory.sig := .pub "NameQuery"
private def m175 : Value sourceTheory.sig := .fresh 11
private def m176 : Value sourceTheory.sig := .app "pair" [m175, m173] (by decide)
private def m177 : Value sourceTheory.sig := .app "pair" [m174, m176] (by decide)
private def m178 : Value sourceTheory.sig := .pub "ZoneData"
private def m179 : Value sourceTheory.sig := .pub "RRecord"
private def m180 : Value sourceTheory.sig := .app "pair" [m43, m173] (by decide)
private def m181 : Value sourceTheory.sig := .app "pair" [m160, m180] (by decide)
private def m182 : Value sourceTheory.sig := .app "sign" [m181, m44] (by decide)
private def m183 : Value sourceTheory.sig := .app "pair" [m160, m182] (by decide)
private def m184 : Value sourceTheory.sig := .app "pair" [m43, m183] (by decide)
private def m185 : Value sourceTheory.sig := .app "pair" [m179, m184] (by decide)
private def m186 : Value sourceTheory.sig := .pub "RoA"
private def m187 : Value sourceTheory.sig := .pub "DSPSet"
private def m188 : Value sourceTheory.sig := .app "pair" [m170, m171] (by decide)
private def m189 : Value sourceTheory.sig := .app "pair" [m168, m188] (by decide)
private def m190 : Value sourceTheory.sig := .app "pair" [m160, m189] (by decide)
private def m191 : Value sourceTheory.sig := .app "pair" [m187, m190] (by decide)
private def m192 : Value sourceTheory.sig := .app "pair" [m186, m191] (by decide)
private def m193 : Value sourceTheory.sig := .app "pair" [m185, m192] (by decide)
private def m194 : Value sourceTheory.sig := .app "pair" [m178, m193] (by decide)
private def m195 : Value sourceTheory.sig := .app "pair" [m151, m191] (by decide)
private def m196 : Value sourceTheory.sig := .app "pair" [m186, m195] (by decide)
private def m197 : Value sourceTheory.sig := .app "pair" [m185, m196] (by decide)
private def m198 : Value sourceTheory.sig := .pub "NameResponse"
private def m199 : Value sourceTheory.sig := .app "pair" [m175, m197] (by decide)
private def m200 : Value sourceTheory.sig := .app "pair" [m198, m199] (by decide)
private def m201 : Value sourceTheory.sig := .app "verify" [m64, m63, m45] (by decide)
private def m202 : Value sourceTheory.sig := .app "true" [] (by decide)
private def m203 : Value sourceTheory.sig := .app "verify" [m71, m70, m16] (by decide)
private def m204 : Value sourceTheory.sig := .app "verify" [m87, m86, m49] (by decide)
private def m205 : Value sourceTheory.sig := .app "verify" [m88, m86, m51] (by decide)
private def m206 : Value sourceTheory.sig := .app "verify" [m97, m96, m47] (by decide)
private def m207 : Value sourceTheory.sig := .app "verify" [m123, m122, m49] (by decide)
private def m208 : Value sourceTheory.sig := .app "verify" [m127, m126, m51] (by decide)
private def m209 : Value sourceTheory.sig := .app "verify" [m136, m135, m47] (by decide)
private def m210 : Value sourceTheory.sig := .app "verify" [m144, m143, m49] (by decide)
private def m211 : Value sourceTheory.sig := .app "verify" [m149, m148, m47] (by decide)
private def m212 : Value sourceTheory.sig := .app "verify" [m170, m169, m49] (by decide)
private def m213 : Value sourceTheory.sig := .app "verify" [m171, m169, m51] (by decide)
private def m214 : Value sourceTheory.sig := .app "verify" [m182, m181, m45] (by decide)
private def m215 : Value sourceTheory.sig := .pub "Role_Zone"
private def m216 : Value sourceTheory.sig := .pub "Role_CA"
private def m217 : Value sourceTheory.sig := .pub "Role_Logger"
private def m218 : Value sourceTheory.sig := .pub "Parent_Init"
private def m219 : Value sourceTheory.sig := .pub "DT_Global_Init_Log"
private def m220 : Value sourceTheory.sig := .pub "Child_Init"
private def m221 : Value sourceTheory.sig := .app "pair" [m220, m44] (by decide)
private def m222 : Value sourceTheory.sig := .pub "Child_Key_Registered"
private def m223 : Value sourceTheory.sig := .app "pair" [m222, m43] (by decide)
private def m224 : Value sourceTheory.sig := .pub "CA_Init"
private def m225 : Value sourceTheory.sig := .app "pair" [m224, m46] (by decide)
private def m226 : Value sourceTheory.sig := .pub "Logger_Init"
private def m227 : Value sourceTheory.sig := .app "pair" [m226, m48] (by decide)
private def m228 : Value sourceTheory.sig := .app "pair" [m226, m50] (by decide)
private def m229 : Value sourceTheory.sig := .pub "CA_Preissuance_1"
private def m230 : Value sourceTheory.sig := .app "pair" [m229, m32] (by decide)
private def m231 : Value sourceTheory.sig := .pub "DSP_Retrieval"
private def m232 : Value sourceTheory.sig := .fresh 79
private def m233 : Value sourceTheory.sig := .app "pair" [m231, m232] (by decide)
private def m234 : Value sourceTheory.sig := .pub "CA_Preissuance_2"
private def m235 : Value sourceTheory.sig := .app "pair" [m234, m32] (by decide)
private def m236 : Value sourceTheory.sig := .pub "Logger_Attest"
private def m237 : Value sourceTheory.sig := .app "pair" [m236, m32] (by decide)
private def m238 : Value sourceTheory.sig := .pub "CA_Request_Logging"
private def m239 : Value sourceTheory.sig := .app "pair" [m238, m32] (by decide)
private def m240 : Value sourceTheory.sig := .pub "DT_Aggregate_T0"
private def m241 : Value sourceTheory.sig := .pub "Logger_Confirm"
private def m242 : Value sourceTheory.sig := .app "pair" [m241, m32] (by decide)
private def m243 : Value sourceTheory.sig := .pub "CA_Issuance"
private def m244 : Value sourceTheory.sig := .app "pair" [m243, m32] (by decide)
private def m245 : Value sourceTheory.sig := .pub "Child_Accept"
private def m246 : Value sourceTheory.sig := .app "pair" [m245, m32] (by decide)
private def m247 : Value sourceTheory.sig := .fresh 120
private def m248 : Value sourceTheory.sig := .app "pair" [m231, m247] (by decide)
private def m249 : Value sourceTheory.sig := .pub "Zone_Publish"
private def m250 : Value sourceTheory.sig := .app "pair" [m43, m160] (by decide)
private def m251 : Value sourceTheory.sig := .app "pair" [m249, m250] (by decide)
private def m252 : Value sourceTheory.sig := .pub "User_Receive_Verify"
private def m253 : Value sourceTheory.sig := .app "pair" [m252, m160] (by decide)
private def m254 : Value sourceTheory.sig := .pub "$U"
private def m255 : Value sourceTheory.sig := .fresh 0

private def rep : Representatives sourceTheory.sig.equations :=
  (GroundAC.extend (RootReducer.pairing (by decide +kernel) (by decide +kernel))
    "union" (by decide +kernel) (by decide +kernel) 32
    GroundAC.ordered).representatives

private def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    -- User_Query_X
    GroundBindings.protocolStep sourceTheory 41 (by decide) {
        fresh := [("qid", 0)],
        publicNames := [("U", "$U")] },
    publicName sourceTheory "$P",
    publicName sourceTheory "$C",
    publicName sourceTheory "?apv",
    publicName sourceTheory "?rcP",
    construct sourceTheory "pair" [m0, m1] (by decide +kernel),
    construct sourceTheory "pair" [m2, m3] (by decide +kernel),
    construct sourceTheory "pair" [m4, m5] (by decide +kernel),
    send sourceTheory m6,
    fresh sourceTheory 6,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 6)],
        publicNames := [("A", "$CA")] },
    fresh sourceTheory 11,
    -- User_Query_X
    GroundBindings.protocolStep sourceTheory 41 (by decide) {
        fresh := [("qid", 11)],
        publicNames := [("U", "$U")] },
    fresh sourceTheory 15,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 15)],
        publicNames := [("A", "$L1")] },
    fresh sourceTheory 20,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 20)],
        publicNames := [("A", "$L2")] },
    fresh sourceTheory 25,
    -- Parent_Init
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("skCA", 6), ("zskP", 25)],
        messages := [("pkL1", m8), ("pkL2", m10)],
        publicNames := [("CA", "$CA"), ("L1", "$L1"), ("L2", "$L2"), ("P", "$P")] },
    -- DT_Global_Init_Log
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
        messages := [("dsum_P", m30)] },
    fresh sourceTheory 37,
    -- Child_Init
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("zskC", 37)],
        publicNames := [("C", "$C")] },
    -- Child_Init_Select_T0_X
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("zskC", 37)],
        publicNames := [("C", "$C")] },
    -- Parent_ChildRegister
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("zskP", 25)],
        messages := [("epoch", m32), ("rcP", m41), ("zone", m43), ("zpkC", m45)],
        publicNames := [("C", "$C"), ("P", "$P")] },
    fresh sourceTheory 46,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 46)],
        publicNames := [("A", "$CA.1")] },
    -- CA_Init
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("skCA", 46)],
        publicNames := [("CA", "$CA.1")] },
    fresh sourceTheory 53,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 53)],
        publicNames := [("A", "$L1.1")] },
    -- Logger_Init
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("skL", 53)],
        publicNames := [("L", "$L1.1")] },
    fresh sourceTheory 60,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 60)],
        publicNames := [("A", "$L2.1")] },
    -- Logger_Init
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("skL", 60)],
        publicNames := [("L", "$L2.1")] },
    -- Child_Submit_SDR
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("zskC", 37)],
        messages := [("epoch", m32), ("pkCA", m47), ("pkL1", m49), ("pkL2", m51), ("zone", m43), ("zpkP", m16)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    -- Child_Send_Approved_SDR
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("zskC", 37)],
        messages := [("apv", m0), ("epoch", m32), ("rcP", m1), ("sdr_sig", m64), ("zone", m43), ("zpkC", m45), ("zpkP", m16)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    observe sourceTheory m67,
    send sourceTheory m67,
    -- Parent_Approve_SDR
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("zskP", 25)],
        messages := [("epoch", m32), ("rcP", m41), ("sdr_sig", m64), ("zone", m43), ("zpkC", m45)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    publicName sourceTheory "$CA.1",
    construct sourceTheory "snd" [m67] (by decide +kernel),
    construct sourceTheory "snd" [m66] (by decide +kernel),
    observe sourceTheory m74,
    construct sourceTheory "snd" [m74] (by decide +kernel),
    construct sourceTheory "snd" [m73] (by decide +kernel),
    construct sourceTheory "fst" [m72] (by decide +kernel),
    publicName sourceTheory "RCert",
    construct sourceTheory "snd" [m72] (by decide +kernel),
    construct sourceTheory "snd" [m41] (by decide +kernel),
    construct sourceTheory "fst" [m40] (by decide +kernel),
    construct sourceTheory "fst" [m37] (by decide +kernel),
    publicName sourceTheory "$L1_P",
    publicName sourceTheory "$L2_P",
    construct sourceTheory "pair" [m75, m76] (by decide +kernel),
    construct sourceTheory "pair" [m21, m77] (by decide +kernel),
    publicName sourceTheory "?rcP_sig",
    construct sourceTheory "pair" [m78, m79] (by decide +kernel),
    construct sourceTheory "pair" [m33, m80] (by decide +kernel),
    construct sourceTheory "pair" [m71, m81] (by decide +kernel),
    construct sourceTheory "pair" [m65, m82] (by decide +kernel),
    construct sourceTheory "pair" [m53, m83] (by decide +kernel),
    construct sourceTheory "pair" [m2, m84] (by decide +kernel),
    send sourceTheory m85,
    fresh sourceTheory 79,
    -- CA_Preissuance_1
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("dsrid", 79), ("skCA", 46)],
        messages := [("apv", m71), ("epoch", m32), ("rcP", m81), ("sdr_sig", m64), ("zone", m43), ("zpkC", m45), ("zpkP", m16)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    -- DSP_Retrieval
    GroundBindings.protocolStep sourceTheory 33 (by decide) {
        fresh := [("dsrid", 79), ("skL1", 53), ("skL2", 60)],
        messages := [("dlgts", m27), ("epoch", m32), ("htbs", m22), ("rest", m24), ("zone", m13)],
        publicNames := [("Client", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1")] },
    -- CA_Preissuance_2
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
        fresh := [("dsrid", 79), ("skCA", 46)],
        messages := [("apv", m71), ("dlgt1", m25), ("dlgt2", m25), ("dsp_sig1", m87), ("dsp_sig2", m88), ("epoch", m32), ("htbsP", m22), ("pkL1", m49), ("pkL2", m51), ("rcP_sig", m79), ("sdr_sig", m64), ("tbsP", m21), ("zone", m43), ("zpkC", m45)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L1_P", "$L1_P"), ("L2", "$L2.1"), ("L2_P", "$L2_P"), ("P", "$P")] },
    publicName sourceTheory "$L1.1",
    publicName sourceTheory "$L2.1",
    observe sourceTheory m101,
    construct sourceTheory "snd" [m101] (by decide +kernel),
    construct sourceTheory "snd" [m100] (by decide +kernel),
    construct sourceTheory "snd" [m99] (by decide +kernel),
    publicName sourceTheory "$L1_P.1",
    publicName sourceTheory "$L2_P.1",
    construct sourceTheory "pair" [m102, m103] (by decide +kernel),
    construct sourceTheory "pair" [m21, m104] (by decide +kernel),
    publicName sourceTheory "?rcP_sig.1",
    construct sourceTheory "pair" [m105, m106] (by decide +kernel),
    construct sourceTheory "pair" [m33, m107] (by decide +kernel),
    construct sourceTheory "pair" [m98, m108] (by decide +kernel),
    construct sourceTheory "pair" [m55, m109] (by decide +kernel),
    construct sourceTheory "pair" [m54, m110] (by decide +kernel),
    construct sourceTheory "pair" [m53, m111] (by decide +kernel),
    send sourceTheory m112,
    -- Logger_Attest
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("skL1", 53), ("skL2", 60)],
        messages := [("apv", m71), ("dlgt1", m25), ("dlgt2", m25), ("epoch", m32), ("hrcp", m22), ("pkCA", m47), ("prl_sig", m97), ("rcP_sig", m106), ("rest", m24), ("sdr_sig", m64), ("tbsP", m21), ("zone", m43), ("zpkC", m45), ("zpkP", m16)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L1_P", "$L1_P.1"), ("L2", "$L2.1"), ("L2_P", "$L2_P.1"), ("P", "$P")] },
    observe sourceTheory m131,
    send sourceTheory m131,
    -- CA_Request_Logging
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("skCA", 46)],
        messages := [("att1", m123), ("att2", m127), ("epoch", m32), ("pkL1", m49), ("pkL2", m51), ("sdr_sig", m64), ("tbsrc", m93), ("zone", m43), ("zpkC", m45)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    observe sourceTheory m139,
    construct sourceTheory "snd" [m139] (by decide +kernel),
    send sourceTheory m138,
    send sourceTheory m139,
    -- DT_Aggregate_T0_New
    GroundBindings.protocolStep sourceTheory 34 (by decide) {
        messages := [("att1", m123), ("att2", m127), ("htbs", m114), ("htbsP", m22), ("lreq_sig", m136), ("pkCA", m47), ("pkL1", m49), ("pkL2", m51), ("zone", m43)],
        publicNames := [("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1")] },
    -- Logger_Confirm
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
        fresh := [("skL1", 53)],
        messages := [("att1", m123), ("att2", m127), ("epoch", m32), ("htbs", m114), ("lreq_sig", m136), ("pkCA", m47), ("pkL1", m49), ("pkL2", m51), ("zone", m43)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P.2")] },
    observe sourceTheory m147,
    send sourceTheory m147,
    -- CA_Issuance
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
        fresh := [("skCA", 46)],
        messages := [("att1", m123), ("att2", m127), ("epoch", m32), ("hnds", m141), ("htbs", m114), ("lcfm_sig", m144), ("lreq", m137), ("pkL1", m49), ("zone", m43), ("zpkC", m45)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P.1")] },
    observe sourceTheory m153,
    construct sourceTheory "snd" [m153] (by decide +kernel),
    construct sourceTheory "snd" [m152] (by decide +kernel),
    construct sourceTheory "snd" [m131] (by decide +kernel),
    construct sourceTheory "snd" [m130] (by decide +kernel),
    construct sourceTheory "snd" [m129] (by decide +kernel),
    construct sourceTheory "fst" [m128] (by decide +kernel),
    construct sourceTheory "snd" [m128] (by decide +kernel),
    construct sourceTheory "snd" [m147] (by decide +kernel),
    construct sourceTheory "snd" [m146] (by decide +kernel),
    construct sourceTheory "pair" [m127, m145] (by decide +kernel),
    construct sourceTheory "pair" [m123, m154] (by decide +kernel),
    construct sourceTheory "pair" [m151, m155] (by decide +kernel),
    construct sourceTheory "pair" [m2, m156] (by decide +kernel),
    construct sourceTheory "pair" [m53, m157] (by decide +kernel),
    send sourceTheory m158,
    -- Child_Accept
    GroundBindings.protocolStep sourceTheory 21 (by decide) {
        fresh := [("zskC", 37)],
        messages := [("att1", m123), ("att2", m127), ("epoch", m32), ("hnds", m141), ("lcfm_sig", m144), ("logged_htbs", m114), ("pkCA", m47), ("pkL1", m49), ("pkL2", m51), ("rcert_sig", m149), ("sdr_sig", m64), ("zone", m43), ("zpkC", m45)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    -- ChildZonePublishableSelect_T0
    GroundBindings.protocolStep sourceTheory 22 (by decide) {
        fresh := [("zskC", 37)],
        messages := [("rcert", m151), ("zone", m43)],
        publicNames := [("C", "$C")] },
    fresh sourceTheory 120,
    -- Zone_Pre_Publish
    GroundBindings.protocolStep sourceTheory 39 (by decide) {
        fresh := [("dsrid", 120), ("zsk", 37)],
        messages := [("epoch", m160), ("rcert_sig", m149), ("tbsrc", m93), ("zone", m43)],
        publicNames := [("L1", "$L1.1"), ("L2", "$L2.1"), ("Z", "$C")] },
    -- DSP_Retrieval
    GroundBindings.protocolStep sourceTheory 33 (by decide) {
        fresh := [("dsrid", 120), ("skL1", 53), ("skL2", 60)],
        messages := [("dlgts", m27), ("epoch", m160), ("htbs", m114), ("rest", m165), ("zone", m43)],
        publicNames := [("Client", "$C"), ("L1", "$L1.1"), ("L2", "$L2.1")] },
    -- Zone_Record_Generator_CX
    GroundBindings.protocolStep sourceTheory 38 (by decide) {},
    -- Zone_Publish
    GroundBindings.protocolStep sourceTheory 40 (by decide) {
        fresh := [("dsrid", 120), ("zsk", 37)],
        messages := [("dlgt1", m25), ("dlgt2", m25), ("dsp_sig1", m170), ("dsp_sig2", m171), ("epoch", m160), ("htbs", m114), ("name", m173), ("pkL1", m49), ("pkL2", m51), ("rcert_sig", m149), ("zone", m43), ("zpk", m45)],
        publicNames := [("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("Z", "$C")] },
    publicName sourceTheory "NameResponse",
    observe sourceTheory m177,
    construct sourceTheory "snd" [m177] (by decide +kernel),
    construct sourceTheory "fst" [m176] (by decide +kernel),
    observe sourceTheory m194,
    construct sourceTheory "snd" [m194] (by decide +kernel),
    construct sourceTheory "fst" [m193] (by decide +kernel),
    publicName sourceTheory "RoA",
    construct sourceTheory "snd" [m193] (by decide +kernel),
    construct sourceTheory "snd" [m192] (by decide +kernel),
    construct sourceTheory "pair" [m151, m191] (by decide +kernel),
    construct sourceTheory "pair" [m186, m195] (by decide +kernel),
    construct sourceTheory "pair" [m185, m196] (by decide +kernel),
    construct sourceTheory "pair" [m175, m197] (by decide +kernel),
    construct sourceTheory "pair" [m198, m199] (by decide +kernel),
    send sourceTheory m200,
    -- User_Receive_Verify
    GroundBindings.protocolStep sourceTheory 42 (by decide) {
        fresh := [("qid", 11)],
        messages := [("dlgt1", m25), ("dlgt2", m25), ("dsp_sig1", m170), ("dsp_sig2", m171), ("epoch", m160), ("htbs", m114), ("pkCA", m47), ("pkL1", m49), ("pkL2", m51), ("qname", m173), ("rcert_sig", m149), ("rsig", m182), ("zone", m43), ("zpk", m45)],
        publicNames := [("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("U", "$U"), ("Z", "$C")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_ChildKeyRegistered {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ChildKeyRegistered" xs q) :
    (q = 25 ∧ xs = [cls m32.term, cls m43.term, cls m4.term, cls m2.term, cls m45.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(25, [m32.term, m43.term, m4.term, m2.term, m45.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ChildRCertRequested {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ChildRCertRequested" xs q) :
    (q = 36 ∧ xs = [cls m32.term, cls m43.term, cls m4.term, cls m2.term, cls m44.term, cls m53.term, cls m54.term, cls m55.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(36, [m32.term, m43.term, m4.term, m2.term, m44.term, m53.term, m54.term, m55.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ChildZoneDelegated {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ChildZoneDelegated" xs q) :
    (q = 115 ∧ xs = [cls m32.term, cls m43.term, cls m4.term, cls m2.term, cls m44.term, cls m53.term, cls m54.term, cls m55.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(115, [m32.term, m43.term, m4.term, m2.term, m44.term, m53.term, m54.term, m55.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Eq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Eq" xs q) :
    (q = 39 ∧ xs = [cls m201.term, cls m202.term]) ∨
    (q = 65 ∧ xs = [cls m203.term, cls m202.term]) ∨
    (q = 65 ∧ xs = [cls m201.term, cls m202.term]) ∨
    (q = 67 ∧ xs = [cls m204.term, cls m202.term]) ∨
    (q = 67 ∧ xs = [cls m205.term, cls m202.term]) ∨
    (q = 67 ∧ xs = [cls m22.term, cls m22.term]) ∨
    (q = 86 ∧ xs = [cls m206.term, cls m202.term]) ∨
    (q = 86 ∧ xs = [cls m203.term, cls m202.term]) ∨
    (q = 86 ∧ xs = [cls m201.term, cls m202.term]) ∨
    (q = 86 ∧ xs = [cls m22.term, cls m22.term]) ∨
    (q = 89 ∧ xs = [cls m207.term, cls m202.term]) ∨
    (q = 89 ∧ xs = [cls m208.term, cls m202.term]) ∨
    (q = 94 ∧ xs = [cls m209.term, cls m202.term]) ∨
    (q = 94 ∧ xs = [cls m207.term, cls m202.term]) ∨
    (q = 94 ∧ xs = [cls m208.term, cls m202.term]) ∨
    (q = 95 ∧ xs = [cls m209.term, cls m202.term]) ∨
    (q = 95 ∧ xs = [cls m207.term, cls m202.term]) ∨
    (q = 95 ∧ xs = [cls m208.term, cls m202.term]) ∨
    (q = 98 ∧ xs = [cls m210.term, cls m202.term]) ∨
    (q = 98 ∧ xs = [cls m141.term, cls m141.term]) ∨
    (q = 115 ∧ xs = [cls m211.term, cls m202.term]) ∨
    (q = 115 ∧ xs = [cls m207.term, cls m202.term]) ∨
    (q = 115 ∧ xs = [cls m208.term, cls m202.term]) ∨
    (q = 115 ∧ xs = [cls m210.term, cls m202.term]) ∨
    (q = 115 ∧ xs = [cls m141.term, cls m141.term]) ∨
    (q = 115 ∧ xs = [cls m114.term, cls m114.term]) ∨
    (q = 121 ∧ xs = [cls m212.term, cls m202.term]) ∨
    (q = 121 ∧ xs = [cls m213.term, cls m202.term]) ∨
    (q = 121 ∧ xs = [cls m114.term, cls m114.term]) ∨
    (q = 138 ∧ xs = [cls m214.term, cls m202.term]) ∨
    (q = 138 ∧ xs = [cls m211.term, cls m202.term]) ∨
    (q = 138 ∧ xs = [cls m212.term, cls m202.term]) ∨
    (q = 138 ∧ xs = [cls m213.term, cls m202.term]) ∨
    (q = 138 ∧ xs = [cls m114.term, cls m114.term]) ∨
    (q = 138 ∧ xs = [cls m25.term, cls m25.term]) ∨
    (q = 138 ∧ xs = [cls m25.term, cls m25.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(39, [m201.term, m202.term]), (65, [m203.term, m202.term]), (65, [m201.term, m202.term]), (67, [m204.term, m202.term]), (67, [m205.term, m202.term]), (67, [m22.term, m22.term]), (86, [m206.term, m202.term]), (86, [m203.term, m202.term]), (86, [m201.term, m202.term]), (86, [m22.term, m22.term]), (89, [m207.term, m202.term]), (89, [m208.term, m202.term]), (94, [m209.term, m202.term]), (94, [m207.term, m202.term]), (94, [m208.term, m202.term]), (95, [m209.term, m202.term]), (95, [m207.term, m202.term]), (95, [m208.term, m202.term]), (98, [m210.term, m202.term]), (98, [m141.term, m141.term]), (115, [m211.term, m202.term]), (115, [m207.term, m202.term]), (115, [m208.term, m202.term]), (115, [m210.term, m202.term]), (115, [m141.term, m141.term]), (115, [m114.term, m114.term]), (121, [m212.term, m202.term]), (121, [m213.term, m202.term]), (121, [m114.term, m114.term]), (138, [m214.term, m202.term]), (138, [m211.term, m202.term]), (138, [m212.term, m202.term]), (138, [m213.term, m202.term]), (138, [m114.term, m114.term]), (138, [m25.term, m25.term]), (138, [m25.term, m25.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))))))))))))))))))))))))))))))))

private theorem possibilities_IsType {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "IsType" xs q) :
    (q = 20 ∧ xs = [cls m215.term, cls m4.term]) ∨
    (q = 20 ∧ xs = [cls m216.term, cls m17.term]) ∨
    (q = 20 ∧ xs = [cls m217.term, cls m34.term]) ∨
    (q = 20 ∧ xs = [cls m217.term, cls m35.term]) ∨
    (q = 23 ∧ xs = [cls m215.term, cls m2.term]) ∨
    (q = 28 ∧ xs = [cls m216.term, cls m53.term]) ∨
    (q = 31 ∧ xs = [cls m217.term, cls m54.term]) ∨
    (q = 34 ∧ xs = [cls m217.term, cls m55.term]) ∨
    (q = 35 ∧ xs = [cls m216.term, cls m53.term]) ∨
    (q = 35 ∧ xs = [cls m217.term, cls m54.term]) ∨
    (q = 35 ∧ xs = [cls m217.term, cls m55.term]) ∨
    (q = 39 ∧ xs = [cls m216.term, cls m53.term]) ∨
    (q = 39 ∧ xs = [cls m217.term, cls m54.term]) ∨
    (q = 39 ∧ xs = [cls m217.term, cls m55.term]) ∨
    (q = 65 ∧ xs = [cls m215.term, cls m2.term]) ∨
    (q = 65 ∧ xs = [cls m215.term, cls m4.term]) ∨
    (q = 65 ∧ xs = [cls m216.term, cls m53.term]) ∨
    (q = 65 ∧ xs = [cls m217.term, cls m54.term]) ∨
    (q = 65 ∧ xs = [cls m217.term, cls m55.term]) ∨
    (q = 66 ∧ xs = [cls m217.term, cls m54.term]) ∨
    (q = 66 ∧ xs = [cls m217.term, cls m55.term]) ∨
    (q = 86 ∧ xs = [cls m215.term, cls m2.term]) ∨
    (q = 86 ∧ xs = [cls m215.term, cls m4.term]) ∨
    (q = 86 ∧ xs = [cls m216.term, cls m53.term]) ∨
    (q = 86 ∧ xs = [cls m217.term, cls m54.term]) ∨
    (q = 86 ∧ xs = [cls m217.term, cls m55.term]) ∨
    (q = 94 ∧ xs = [cls m216.term, cls m53.term]) ∨
    (q = 94 ∧ xs = [cls m217.term, cls m54.term]) ∨
    (q = 94 ∧ xs = [cls m217.term, cls m55.term]) ∨
    (q = 119 ∧ xs = [cls m217.term, cls m54.term]) ∨
    (q = 119 ∧ xs = [cls m217.term, cls m55.term]) ∨
    (q = 138 ∧ xs = [cls m215.term, cls m2.term]) ∨
    (q = 138 ∧ xs = [cls m216.term, cls m53.term]) ∨
    (q = 138 ∧ xs = [cls m217.term, cls m54.term]) ∨
    (q = 138 ∧ xs = [cls m217.term, cls m55.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(20, [m215.term, m4.term]), (20, [m216.term, m17.term]), (20, [m217.term, m34.term]), (20, [m217.term, m35.term]), (23, [m215.term, m2.term]), (28, [m216.term, m53.term]), (31, [m217.term, m54.term]), (34, [m217.term, m55.term]), (35, [m216.term, m53.term]), (35, [m217.term, m54.term]), (35, [m217.term, m55.term]), (39, [m216.term, m53.term]), (39, [m217.term, m54.term]), (39, [m217.term, m55.term]), (65, [m215.term, m2.term]), (65, [m215.term, m4.term]), (65, [m216.term, m53.term]), (65, [m217.term, m54.term]), (65, [m217.term, m55.term]), (66, [m217.term, m54.term]), (66, [m217.term, m55.term]), (86, [m215.term, m2.term]), (86, [m215.term, m4.term]), (86, [m216.term, m53.term]), (86, [m217.term, m54.term]), (86, [m217.term, m55.term]), (94, [m216.term, m53.term]), (94, [m217.term, m54.term]), (94, [m217.term, m55.term]), (119, [m217.term, m54.term]), (119, [m217.term, m55.term]), (138, [m215.term, m2.term]), (138, [m216.term, m53.term]), (138, [m217.term, m54.term]), (138, [m217.term, m55.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))))

private theorem possibilities_KeyGen {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "KeyGen" xs q) :
    (q = 12 ∧ xs = [cls m17.term, cls m38.term]) ∨
    (q = 16 ∧ xs = [cls m34.term, cls m7.term]) ∨
    (q = 18 ∧ xs = [cls m35.term, cls m9.term]) ∨
    (q = 23 ∧ xs = [cls m2.term, cls m44.term]) ∨
    (q = 27 ∧ xs = [cls m53.term, cls m46.term]) ∨
    (q = 30 ∧ xs = [cls m54.term, cls m48.term]) ∨
    (q = 33 ∧ xs = [cls m55.term, cls m50.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(12, [m17.term, m38.term]), (16, [m34.term, m7.term]), (18, [m35.term, m9.term]), (23, [m2.term, m44.term]), (27, [m53.term, m46.term]), (30, [m54.term, m48.term]), (33, [m55.term, m50.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))))

private theorem possibilities_NameInZone {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "NameInZone" xs q) :
    (q = 138 ∧ xs = [cls m43.term, cls m173.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(138, [m43.term, m173.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_NotEq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "NotEq" xs q) :
    (q = 20 ∧ xs = [cls m17.term, cls m34.term]) ∨
    (q = 20 ∧ xs = [cls m17.term, cls m35.term]) ∨
    (q = 20 ∧ xs = [cls m34.term, cls m35.term]) ∨
    (q = 35 ∧ xs = [cls m53.term, cls m54.term]) ∨
    (q = 35 ∧ xs = [cls m53.term, cls m55.term]) ∨
    (q = 35 ∧ xs = [cls m54.term, cls m55.term]) ∨
    (q = 39 ∧ xs = [cls m53.term, cls m54.term]) ∨
    (q = 39 ∧ xs = [cls m53.term, cls m55.term]) ∨
    (q = 39 ∧ xs = [cls m54.term, cls m55.term]) ∨
    (q = 65 ∧ xs = [cls m53.term, cls m54.term]) ∨
    (q = 65 ∧ xs = [cls m53.term, cls m55.term]) ∨
    (q = 65 ∧ xs = [cls m54.term, cls m55.term]) ∨
    (q = 66 ∧ xs = [cls m54.term, cls m55.term]) ∨
    (q = 67 ∧ xs = [cls m25.term, cls m43.term]) ∨
    (q = 67 ∧ xs = [cls m25.term, cls m43.term]) ∨
    (q = 86 ∧ xs = [cls m53.term, cls m54.term]) ∨
    (q = 86 ∧ xs = [cls m53.term, cls m55.term]) ∨
    (q = 86 ∧ xs = [cls m54.term, cls m55.term]) ∨
    (q = 86 ∧ xs = [cls m25.term, cls m43.term]) ∨
    (q = 86 ∧ xs = [cls m25.term, cls m43.term]) ∨
    (q = 94 ∧ xs = [cls m53.term, cls m54.term]) ∨
    (q = 94 ∧ xs = [cls m53.term, cls m55.term]) ∨
    (q = 94 ∧ xs = [cls m54.term, cls m55.term]) ∨
    (q = 119 ∧ xs = [cls m54.term, cls m55.term]) ∨
    (q = 138 ∧ xs = [cls m53.term, cls m54.term]) ∨
    (q = 138 ∧ xs = [cls m53.term, cls m55.term]) ∨
    (q = 138 ∧ xs = [cls m54.term, cls m55.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(20, [m17.term, m34.term]), (20, [m17.term, m35.term]), (20, [m34.term, m35.term]), (35, [m53.term, m54.term]), (35, [m53.term, m55.term]), (35, [m54.term, m55.term]), (39, [m53.term, m54.term]), (39, [m53.term, m55.term]), (39, [m54.term, m55.term]), (65, [m53.term, m54.term]), (65, [m53.term, m55.term]), (65, [m54.term, m55.term]), (66, [m54.term, m55.term]), (67, [m25.term, m43.term]), (67, [m25.term, m43.term]), (86, [m53.term, m54.term]), (86, [m53.term, m55.term]), (86, [m54.term, m55.term]), (86, [m25.term, m43.term]), (86, [m25.term, m43.term]), (94, [m53.term, m54.term]), (94, [m53.term, m55.term]), (94, [m54.term, m55.term]), (119, [m54.term, m55.term]), (138, [m53.term, m54.term]), (138, [m53.term, m55.term]), (138, [m54.term, m55.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))))))))))))))))))))))))

private theorem possibilities_OnlyOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyOnce" xs q) :
    (q = 20 ∧ xs = [cls m218.term]) ∨
    (q = 21 ∧ xs = [cls m219.term]) ∨
    (q = 23 ∧ xs = [cls m221.term]) ∨
    (q = 25 ∧ xs = [cls m223.term]) ∨
    (q = 28 ∧ xs = [cls m225.term]) ∨
    (q = 31 ∧ xs = [cls m227.term]) ∨
    (q = 34 ∧ xs = [cls m228.term]) ∨
    (q = 65 ∧ xs = [cls m230.term]) ∨
    (q = 66 ∧ xs = [cls m233.term]) ∨
    (q = 67 ∧ xs = [cls m235.term]) ∨
    (q = 86 ∧ xs = [cls m237.term]) ∨
    (q = 89 ∧ xs = [cls m239.term]) ∨
    (q = 94 ∧ xs = [cls m240.term]) ∨
    (q = 95 ∧ xs = [cls m242.term]) ∨
    (q = 98 ∧ xs = [cls m244.term]) ∨
    (q = 115 ∧ xs = [cls m246.term]) ∨
    (q = 119 ∧ xs = [cls m248.term]) ∨
    (q = 121 ∧ xs = [cls m251.term]) ∨
    (q = 138 ∧ xs = [cls m253.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(20, [m218.term]), (21, [m219.term]), (23, [m221.term]), (25, [m223.term]), (28, [m225.term]), (31, [m227.term]), (34, [m228.term]), (65, [m230.term]), (66, [m233.term]), (67, [m235.term]), (86, [m237.term]), (89, [m239.term]), (94, [m240.term]), (95, [m242.term]), (98, [m244.term]), (115, [m246.term]), (119, [m248.term]), (121, [m251.term]), (138, [m253.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))))))))))))))))

private theorem possibilities_UserAcceptAnswer {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UserAcceptAnswer" xs q) :
    (q = 138 ∧ xs = [cls m160.term, cls m43.term, cls m254.term, cls m173.term, cls m45.term, cls m53.term, cls m54.term, cls m55.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(138, [m160.term, m43.term, m254.term, m173.term, m45.term, m53.term, m54.term, m55.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_UserSentQuery {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UserSentQuery" xs q) :
    (q = 2 ∧ xs = [cls m254.term, cls m255.term, cls m173.term]) ∨
    (q = 14 ∧ xs = [cls m254.term, cls m175.term, cls m173.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(2, [m254.term, m255.term, m173.term]), (14, [m254.term, m175.term, m173.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem law_Equality : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.Equality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Eq" [cls msg_x, cls msg_y] time_i) → (EqE sourceTheory.sig.equations msg_x msg_y)))))
  intro msg_x _ msg_y _ time_i
  rintro h0
  have rows_h0 := possibilities_Eq h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have verified4 : cls m214.term = cls m202.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m181.term else m44.term))
  have verified5 : cls m212.term = cls m202.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m169.term else m48.term))
  have verified6 : cls m213.term = cls m202.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m169.term else m50.term))
  have verified7 : cls m204.term = cls m202.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m86.term else m48.term))
  have verified8 : cls m205.term = cls m202.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m86.term else m50.term))
  have verified9 : cls m211.term = cls m202.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m148.term else m46.term))
  have verified10 : cls m209.term = cls m202.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m135.term else m46.term))
  have verified11 : cls m207.term = cls m202.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m122.term else m48.term))
  have verified12 : cls m208.term = cls m202.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m126.term else m50.term))
  have verified13 : cls m210.term = cls m202.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m143.term else m48.term))
  have verified14 : cls m206.term = cls m202.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m96.term else m46.term))
  have verified15 : cls m203.term = cls m202.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m70.term else m15.term))
  have verified16 : cls m201.term = cls m202.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m63.term else m44.term))
  have apart0 : cls m141.term ≠ cls m114.term :=
    distinctMessages m141.term m114.term (by decide +kernel)
  have apart1 : cls m141.term ≠ cls m22.term :=
    distinctMessages m141.term m22.term (by decide +kernel)
  have apart2 : cls m141.term ≠ cls m202.term :=
    distinctMessages m141.term m202.term (by decide +kernel)
  have apart3 : cls m141.term ≠ cls m214.term :=
    distinctMessages m141.term m214.term (by decide +kernel)
  have apart4 : cls m141.term ≠ cls m212.term :=
    distinctMessages m141.term m212.term (by decide +kernel)
  have apart5 : cls m141.term ≠ cls m213.term :=
    distinctMessages m141.term m213.term (by decide +kernel)
  have apart6 : cls m141.term ≠ cls m204.term :=
    distinctMessages m141.term m204.term (by decide +kernel)
  have apart7 : cls m141.term ≠ cls m205.term :=
    distinctMessages m141.term m205.term (by decide +kernel)
  have apart8 : cls m141.term ≠ cls m211.term :=
    distinctMessages m141.term m211.term (by decide +kernel)
  have apart9 : cls m141.term ≠ cls m209.term :=
    distinctMessages m141.term m209.term (by decide +kernel)
  have apart10 : cls m141.term ≠ cls m207.term :=
    distinctMessages m141.term m207.term (by decide +kernel)
  have apart11 : cls m141.term ≠ cls m208.term :=
    distinctMessages m141.term m208.term (by decide +kernel)
  have apart12 : cls m141.term ≠ cls m210.term :=
    distinctMessages m141.term m210.term (by decide +kernel)
  have apart13 : cls m141.term ≠ cls m206.term :=
    distinctMessages m141.term m206.term (by decide +kernel)
  have apart14 : cls m141.term ≠ cls m203.term :=
    distinctMessages m141.term m203.term (by decide +kernel)
  have apart15 : cls m141.term ≠ cls m201.term :=
    distinctMessages m141.term m201.term (by decide +kernel)
  have apart16 : cls m141.term ≠ cls m25.term :=
    distinctMessages m141.term m25.term (by decide +kernel)
  have apart17 : cls m114.term ≠ cls m22.term :=
    distinctMessages m114.term m22.term (by decide +kernel)
  have apart18 : cls m114.term ≠ cls m202.term :=
    distinctMessages m114.term m202.term (by decide +kernel)
  have apart19 : cls m114.term ≠ cls m214.term :=
    distinctMessages m114.term m214.term (by decide +kernel)
  have apart20 : cls m114.term ≠ cls m212.term :=
    distinctMessages m114.term m212.term (by decide +kernel)
  have apart21 : cls m114.term ≠ cls m213.term :=
    distinctMessages m114.term m213.term (by decide +kernel)
  have apart22 : cls m114.term ≠ cls m204.term :=
    distinctMessages m114.term m204.term (by decide +kernel)
  have apart23 : cls m114.term ≠ cls m205.term :=
    distinctMessages m114.term m205.term (by decide +kernel)
  have apart24 : cls m114.term ≠ cls m211.term :=
    distinctMessages m114.term m211.term (by decide +kernel)
  have apart25 : cls m114.term ≠ cls m209.term :=
    distinctMessages m114.term m209.term (by decide +kernel)
  have apart26 : cls m114.term ≠ cls m207.term :=
    distinctMessages m114.term m207.term (by decide +kernel)
  have apart27 : cls m114.term ≠ cls m208.term :=
    distinctMessages m114.term m208.term (by decide +kernel)
  have apart28 : cls m114.term ≠ cls m210.term :=
    distinctMessages m114.term m210.term (by decide +kernel)
  have apart29 : cls m114.term ≠ cls m206.term :=
    distinctMessages m114.term m206.term (by decide +kernel)
  have apart30 : cls m114.term ≠ cls m203.term :=
    distinctMessages m114.term m203.term (by decide +kernel)
  have apart31 : cls m114.term ≠ cls m201.term :=
    distinctMessages m114.term m201.term (by decide +kernel)
  have apart32 : cls m114.term ≠ cls m25.term :=
    distinctMessages m114.term m25.term (by decide +kernel)
  have apart33 : cls m22.term ≠ cls m202.term :=
    distinctMessages m22.term m202.term (by decide +kernel)
  have apart34 : cls m22.term ≠ cls m214.term :=
    distinctMessages m22.term m214.term (by decide +kernel)
  have apart35 : cls m22.term ≠ cls m212.term :=
    distinctMessages m22.term m212.term (by decide +kernel)
  have apart36 : cls m22.term ≠ cls m213.term :=
    distinctMessages m22.term m213.term (by decide +kernel)
  have apart37 : cls m22.term ≠ cls m204.term :=
    distinctMessages m22.term m204.term (by decide +kernel)
  have apart38 : cls m22.term ≠ cls m205.term :=
    distinctMessages m22.term m205.term (by decide +kernel)
  have apart39 : cls m22.term ≠ cls m211.term :=
    distinctMessages m22.term m211.term (by decide +kernel)
  have apart40 : cls m22.term ≠ cls m209.term :=
    distinctMessages m22.term m209.term (by decide +kernel)
  have apart41 : cls m22.term ≠ cls m207.term :=
    distinctMessages m22.term m207.term (by decide +kernel)
  have apart42 : cls m22.term ≠ cls m208.term :=
    distinctMessages m22.term m208.term (by decide +kernel)
  have apart43 : cls m22.term ≠ cls m210.term :=
    distinctMessages m22.term m210.term (by decide +kernel)
  have apart44 : cls m22.term ≠ cls m206.term :=
    distinctMessages m22.term m206.term (by decide +kernel)
  have apart45 : cls m22.term ≠ cls m203.term :=
    distinctMessages m22.term m203.term (by decide +kernel)
  have apart46 : cls m22.term ≠ cls m201.term :=
    distinctMessages m22.term m201.term (by decide +kernel)
  have apart47 : cls m22.term ≠ cls m25.term :=
    distinctMessages m22.term m25.term (by decide +kernel)
  have apart48 : cls m202.term ≠ cls m25.term :=
    distinctMessages m202.term m25.term (by decide +kernel)
  have apart61 : cls m214.term ≠ cls m25.term :=
    distinctMessages m214.term m25.term (by decide +kernel)
  have apart73 : cls m212.term ≠ cls m25.term :=
    distinctMessages m212.term m25.term (by decide +kernel)
  have apart84 : cls m213.term ≠ cls m25.term :=
    distinctMessages m213.term m25.term (by decide +kernel)
  have apart94 : cls m204.term ≠ cls m25.term :=
    distinctMessages m204.term m25.term (by decide +kernel)
  have apart103 : cls m205.term ≠ cls m25.term :=
    distinctMessages m205.term m25.term (by decide +kernel)
  have apart111 : cls m211.term ≠ cls m25.term :=
    distinctMessages m211.term m25.term (by decide +kernel)
  have apart118 : cls m209.term ≠ cls m25.term :=
    distinctMessages m209.term m25.term (by decide +kernel)
  have apart124 : cls m207.term ≠ cls m25.term :=
    distinctMessages m207.term m25.term (by decide +kernel)
  have apart129 : cls m208.term ≠ cls m25.term :=
    distinctMessages m208.term m25.term (by decide +kernel)
  have apart133 : cls m210.term ≠ cls m25.term :=
    distinctMessages m210.term m25.term (by decide +kernel)
  have apart136 : cls m206.term ≠ cls m25.term :=
    distinctMessages m206.term m25.term (by decide +kernel)
  have apart138 : cls m203.term ≠ cls m25.term :=
    distinctMessages m203.term m25.term (by decide +kernel)
  have apart139 : cls m201.term ≠ cls m25.term :=
    distinctMessages m201.term m25.term (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_Inequality : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.Inequality.deep := by
  intro θ _
  change (¬ (∃ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x ∧ (∃ (time_i : Rat), (observed "NotEq" [cls msg_x, cls msg_x] time_i))))
  rintro ⟨msg_x, _, time_i, h0⟩
  have rows_h0 := possibilities_NotEq h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have apart0 : cls m43.term ≠ cls m25.term :=
    distinctMessages m43.term m25.term (by decide +kernel)
  have apart1 : cls m43.term ≠ cls m17.term :=
    distinctMessages m43.term m17.term (by decide +kernel)
  have apart2 : cls m43.term ≠ cls m53.term :=
    distinctMessages m43.term m53.term (by decide +kernel)
  have apart3 : cls m43.term ≠ cls m34.term :=
    distinctMessages m43.term m34.term (by decide +kernel)
  have apart4 : cls m43.term ≠ cls m54.term :=
    distinctMessages m43.term m54.term (by decide +kernel)
  have apart5 : cls m43.term ≠ cls m35.term :=
    distinctMessages m43.term m35.term (by decide +kernel)
  have apart6 : cls m43.term ≠ cls m55.term :=
    distinctMessages m43.term m55.term (by decide +kernel)
  have apart7 : cls m25.term ≠ cls m17.term :=
    distinctMessages m25.term m17.term (by decide +kernel)
  have apart8 : cls m25.term ≠ cls m53.term :=
    distinctMessages m25.term m53.term (by decide +kernel)
  have apart9 : cls m25.term ≠ cls m34.term :=
    distinctMessages m25.term m34.term (by decide +kernel)
  have apart10 : cls m25.term ≠ cls m54.term :=
    distinctMessages m25.term m54.term (by decide +kernel)
  have apart11 : cls m25.term ≠ cls m35.term :=
    distinctMessages m25.term m35.term (by decide +kernel)
  have apart12 : cls m25.term ≠ cls m55.term :=
    distinctMessages m25.term m55.term (by decide +kernel)
  have apart13 : cls m17.term ≠ cls m53.term :=
    distinctMessages m17.term m53.term (by decide +kernel)
  have apart14 : cls m17.term ≠ cls m34.term :=
    distinctMessages m17.term m34.term (by decide +kernel)
  have apart15 : cls m17.term ≠ cls m54.term :=
    distinctMessages m17.term m54.term (by decide +kernel)
  have apart16 : cls m17.term ≠ cls m35.term :=
    distinctMessages m17.term m35.term (by decide +kernel)
  have apart17 : cls m17.term ≠ cls m55.term :=
    distinctMessages m17.term m55.term (by decide +kernel)
  have apart18 : cls m53.term ≠ cls m34.term :=
    distinctMessages m53.term m34.term (by decide +kernel)
  have apart19 : cls m53.term ≠ cls m54.term :=
    distinctMessages m53.term m54.term (by decide +kernel)
  have apart20 : cls m53.term ≠ cls m35.term :=
    distinctMessages m53.term m35.term (by decide +kernel)
  have apart21 : cls m53.term ≠ cls m55.term :=
    distinctMessages m53.term m55.term (by decide +kernel)
  have apart22 : cls m34.term ≠ cls m54.term :=
    distinctMessages m34.term m54.term (by decide +kernel)
  have apart23 : cls m34.term ≠ cls m35.term :=
    distinctMessages m34.term m35.term (by decide +kernel)
  have apart24 : cls m34.term ≠ cls m55.term :=
    distinctMessages m34.term m55.term (by decide +kernel)
  have apart25 : cls m54.term ≠ cls m35.term :=
    distinctMessages m54.term m35.term (by decide +kernel)
  have apart26 : cls m54.term ≠ cls m55.term :=
    distinctMessages m54.term m55.term (by decide +kernel)
  have apart27 : cls m35.term ≠ cls m55.term :=
    distinctMessages m35.term m55.term (by decide +kernel)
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
  have apart0 : cls m225.term ≠ cls m244.term :=
    distinctMessages m225.term m244.term (by decide +kernel)
  have apart1 : cls m225.term ≠ cls m230.term :=
    distinctMessages m225.term m230.term (by decide +kernel)
  have apart2 : cls m225.term ≠ cls m235.term :=
    distinctMessages m225.term m235.term (by decide +kernel)
  have apart3 : cls m225.term ≠ cls m239.term :=
    distinctMessages m225.term m239.term (by decide +kernel)
  have apart4 : cls m225.term ≠ cls m246.term :=
    distinctMessages m225.term m246.term (by decide +kernel)
  have apart5 : cls m225.term ≠ cls m221.term :=
    distinctMessages m225.term m221.term (by decide +kernel)
  have apart6 : cls m225.term ≠ cls m223.term :=
    distinctMessages m225.term m223.term (by decide +kernel)
  have apart7 : cls m225.term ≠ cls m233.term :=
    distinctMessages m225.term m233.term (by decide +kernel)
  have apart8 : cls m225.term ≠ cls m248.term :=
    distinctMessages m225.term m248.term (by decide +kernel)
  have apart9 : cls m225.term ≠ cls m237.term :=
    distinctMessages m225.term m237.term (by decide +kernel)
  have apart10 : cls m225.term ≠ cls m242.term :=
    distinctMessages m225.term m242.term (by decide +kernel)
  have apart11 : cls m225.term ≠ cls m227.term :=
    distinctMessages m225.term m227.term (by decide +kernel)
  have apart12 : cls m225.term ≠ cls m228.term :=
    distinctMessages m225.term m228.term (by decide +kernel)
  have apart13 : cls m225.term ≠ cls m253.term :=
    distinctMessages m225.term m253.term (by decide +kernel)
  have apart14 : cls m225.term ≠ cls m251.term :=
    distinctMessages m225.term m251.term (by decide +kernel)
  have apart15 : cls m225.term ≠ cls m240.term :=
    distinctMessages m225.term m240.term (by decide +kernel)
  have apart16 : cls m225.term ≠ cls m219.term :=
    distinctMessages m225.term m219.term (by decide +kernel)
  have apart17 : cls m225.term ≠ cls m218.term :=
    distinctMessages m225.term m218.term (by decide +kernel)
  have apart18 : cls m244.term ≠ cls m230.term :=
    distinctMessages m244.term m230.term (by decide +kernel)
  have apart19 : cls m244.term ≠ cls m235.term :=
    distinctMessages m244.term m235.term (by decide +kernel)
  have apart20 : cls m244.term ≠ cls m239.term :=
    distinctMessages m244.term m239.term (by decide +kernel)
  have apart21 : cls m244.term ≠ cls m246.term :=
    distinctMessages m244.term m246.term (by decide +kernel)
  have apart22 : cls m244.term ≠ cls m221.term :=
    distinctMessages m244.term m221.term (by decide +kernel)
  have apart23 : cls m244.term ≠ cls m223.term :=
    distinctMessages m244.term m223.term (by decide +kernel)
  have apart24 : cls m244.term ≠ cls m233.term :=
    distinctMessages m244.term m233.term (by decide +kernel)
  have apart25 : cls m244.term ≠ cls m248.term :=
    distinctMessages m244.term m248.term (by decide +kernel)
  have apart26 : cls m244.term ≠ cls m237.term :=
    distinctMessages m244.term m237.term (by decide +kernel)
  have apart27 : cls m244.term ≠ cls m242.term :=
    distinctMessages m244.term m242.term (by decide +kernel)
  have apart28 : cls m244.term ≠ cls m227.term :=
    distinctMessages m244.term m227.term (by decide +kernel)
  have apart29 : cls m244.term ≠ cls m228.term :=
    distinctMessages m244.term m228.term (by decide +kernel)
  have apart30 : cls m244.term ≠ cls m253.term :=
    distinctMessages m244.term m253.term (by decide +kernel)
  have apart31 : cls m244.term ≠ cls m251.term :=
    distinctMessages m244.term m251.term (by decide +kernel)
  have apart32 : cls m244.term ≠ cls m240.term :=
    distinctMessages m244.term m240.term (by decide +kernel)
  have apart33 : cls m244.term ≠ cls m219.term :=
    distinctMessages m244.term m219.term (by decide +kernel)
  have apart34 : cls m244.term ≠ cls m218.term :=
    distinctMessages m244.term m218.term (by decide +kernel)
  have apart35 : cls m230.term ≠ cls m235.term :=
    distinctMessages m230.term m235.term (by decide +kernel)
  have apart36 : cls m230.term ≠ cls m239.term :=
    distinctMessages m230.term m239.term (by decide +kernel)
  have apart37 : cls m230.term ≠ cls m246.term :=
    distinctMessages m230.term m246.term (by decide +kernel)
  have apart38 : cls m230.term ≠ cls m221.term :=
    distinctMessages m230.term m221.term (by decide +kernel)
  have apart39 : cls m230.term ≠ cls m223.term :=
    distinctMessages m230.term m223.term (by decide +kernel)
  have apart40 : cls m230.term ≠ cls m233.term :=
    distinctMessages m230.term m233.term (by decide +kernel)
  have apart41 : cls m230.term ≠ cls m248.term :=
    distinctMessages m230.term m248.term (by decide +kernel)
  have apart42 : cls m230.term ≠ cls m237.term :=
    distinctMessages m230.term m237.term (by decide +kernel)
  have apart43 : cls m230.term ≠ cls m242.term :=
    distinctMessages m230.term m242.term (by decide +kernel)
  have apart44 : cls m230.term ≠ cls m227.term :=
    distinctMessages m230.term m227.term (by decide +kernel)
  have apart45 : cls m230.term ≠ cls m228.term :=
    distinctMessages m230.term m228.term (by decide +kernel)
  have apart46 : cls m230.term ≠ cls m253.term :=
    distinctMessages m230.term m253.term (by decide +kernel)
  have apart47 : cls m230.term ≠ cls m251.term :=
    distinctMessages m230.term m251.term (by decide +kernel)
  have apart48 : cls m230.term ≠ cls m240.term :=
    distinctMessages m230.term m240.term (by decide +kernel)
  have apart49 : cls m230.term ≠ cls m219.term :=
    distinctMessages m230.term m219.term (by decide +kernel)
  have apart50 : cls m230.term ≠ cls m218.term :=
    distinctMessages m230.term m218.term (by decide +kernel)
  have apart51 : cls m235.term ≠ cls m239.term :=
    distinctMessages m235.term m239.term (by decide +kernel)
  have apart52 : cls m235.term ≠ cls m246.term :=
    distinctMessages m235.term m246.term (by decide +kernel)
  have apart53 : cls m235.term ≠ cls m221.term :=
    distinctMessages m235.term m221.term (by decide +kernel)
  have apart54 : cls m235.term ≠ cls m223.term :=
    distinctMessages m235.term m223.term (by decide +kernel)
  have apart55 : cls m235.term ≠ cls m233.term :=
    distinctMessages m235.term m233.term (by decide +kernel)
  have apart56 : cls m235.term ≠ cls m248.term :=
    distinctMessages m235.term m248.term (by decide +kernel)
  have apart57 : cls m235.term ≠ cls m237.term :=
    distinctMessages m235.term m237.term (by decide +kernel)
  have apart58 : cls m235.term ≠ cls m242.term :=
    distinctMessages m235.term m242.term (by decide +kernel)
  have apart59 : cls m235.term ≠ cls m227.term :=
    distinctMessages m235.term m227.term (by decide +kernel)
  have apart60 : cls m235.term ≠ cls m228.term :=
    distinctMessages m235.term m228.term (by decide +kernel)
  have apart61 : cls m235.term ≠ cls m253.term :=
    distinctMessages m235.term m253.term (by decide +kernel)
  have apart62 : cls m235.term ≠ cls m251.term :=
    distinctMessages m235.term m251.term (by decide +kernel)
  have apart63 : cls m235.term ≠ cls m240.term :=
    distinctMessages m235.term m240.term (by decide +kernel)
  have apart64 : cls m235.term ≠ cls m219.term :=
    distinctMessages m235.term m219.term (by decide +kernel)
  have apart65 : cls m235.term ≠ cls m218.term :=
    distinctMessages m235.term m218.term (by decide +kernel)
  have apart66 : cls m239.term ≠ cls m246.term :=
    distinctMessages m239.term m246.term (by decide +kernel)
  have apart67 : cls m239.term ≠ cls m221.term :=
    distinctMessages m239.term m221.term (by decide +kernel)
  have apart68 : cls m239.term ≠ cls m223.term :=
    distinctMessages m239.term m223.term (by decide +kernel)
  have apart69 : cls m239.term ≠ cls m233.term :=
    distinctMessages m239.term m233.term (by decide +kernel)
  have apart70 : cls m239.term ≠ cls m248.term :=
    distinctMessages m239.term m248.term (by decide +kernel)
  have apart71 : cls m239.term ≠ cls m237.term :=
    distinctMessages m239.term m237.term (by decide +kernel)
  have apart72 : cls m239.term ≠ cls m242.term :=
    distinctMessages m239.term m242.term (by decide +kernel)
  have apart73 : cls m239.term ≠ cls m227.term :=
    distinctMessages m239.term m227.term (by decide +kernel)
  have apart74 : cls m239.term ≠ cls m228.term :=
    distinctMessages m239.term m228.term (by decide +kernel)
  have apart75 : cls m239.term ≠ cls m253.term :=
    distinctMessages m239.term m253.term (by decide +kernel)
  have apart76 : cls m239.term ≠ cls m251.term :=
    distinctMessages m239.term m251.term (by decide +kernel)
  have apart77 : cls m239.term ≠ cls m240.term :=
    distinctMessages m239.term m240.term (by decide +kernel)
  have apart78 : cls m239.term ≠ cls m219.term :=
    distinctMessages m239.term m219.term (by decide +kernel)
  have apart79 : cls m239.term ≠ cls m218.term :=
    distinctMessages m239.term m218.term (by decide +kernel)
  have apart80 : cls m246.term ≠ cls m221.term :=
    distinctMessages m246.term m221.term (by decide +kernel)
  have apart81 : cls m246.term ≠ cls m223.term :=
    distinctMessages m246.term m223.term (by decide +kernel)
  have apart82 : cls m246.term ≠ cls m233.term :=
    distinctMessages m246.term m233.term (by decide +kernel)
  have apart83 : cls m246.term ≠ cls m248.term :=
    distinctMessages m246.term m248.term (by decide +kernel)
  have apart84 : cls m246.term ≠ cls m237.term :=
    distinctMessages m246.term m237.term (by decide +kernel)
  have apart85 : cls m246.term ≠ cls m242.term :=
    distinctMessages m246.term m242.term (by decide +kernel)
  have apart86 : cls m246.term ≠ cls m227.term :=
    distinctMessages m246.term m227.term (by decide +kernel)
  have apart87 : cls m246.term ≠ cls m228.term :=
    distinctMessages m246.term m228.term (by decide +kernel)
  have apart88 : cls m246.term ≠ cls m253.term :=
    distinctMessages m246.term m253.term (by decide +kernel)
  have apart89 : cls m246.term ≠ cls m251.term :=
    distinctMessages m246.term m251.term (by decide +kernel)
  have apart90 : cls m246.term ≠ cls m240.term :=
    distinctMessages m246.term m240.term (by decide +kernel)
  have apart91 : cls m246.term ≠ cls m219.term :=
    distinctMessages m246.term m219.term (by decide +kernel)
  have apart92 : cls m246.term ≠ cls m218.term :=
    distinctMessages m246.term m218.term (by decide +kernel)
  have apart93 : cls m221.term ≠ cls m223.term :=
    distinctMessages m221.term m223.term (by decide +kernel)
  have apart94 : cls m221.term ≠ cls m233.term :=
    distinctMessages m221.term m233.term (by decide +kernel)
  have apart95 : cls m221.term ≠ cls m248.term :=
    distinctMessages m221.term m248.term (by decide +kernel)
  have apart96 : cls m221.term ≠ cls m237.term :=
    distinctMessages m221.term m237.term (by decide +kernel)
  have apart97 : cls m221.term ≠ cls m242.term :=
    distinctMessages m221.term m242.term (by decide +kernel)
  have apart98 : cls m221.term ≠ cls m227.term :=
    distinctMessages m221.term m227.term (by decide +kernel)
  have apart99 : cls m221.term ≠ cls m228.term :=
    distinctMessages m221.term m228.term (by decide +kernel)
  have apart100 : cls m221.term ≠ cls m253.term :=
    distinctMessages m221.term m253.term (by decide +kernel)
  have apart101 : cls m221.term ≠ cls m251.term :=
    distinctMessages m221.term m251.term (by decide +kernel)
  have apart102 : cls m221.term ≠ cls m240.term :=
    distinctMessages m221.term m240.term (by decide +kernel)
  have apart103 : cls m221.term ≠ cls m219.term :=
    distinctMessages m221.term m219.term (by decide +kernel)
  have apart104 : cls m221.term ≠ cls m218.term :=
    distinctMessages m221.term m218.term (by decide +kernel)
  have apart105 : cls m223.term ≠ cls m233.term :=
    distinctMessages m223.term m233.term (by decide +kernel)
  have apart106 : cls m223.term ≠ cls m248.term :=
    distinctMessages m223.term m248.term (by decide +kernel)
  have apart107 : cls m223.term ≠ cls m237.term :=
    distinctMessages m223.term m237.term (by decide +kernel)
  have apart108 : cls m223.term ≠ cls m242.term :=
    distinctMessages m223.term m242.term (by decide +kernel)
  have apart109 : cls m223.term ≠ cls m227.term :=
    distinctMessages m223.term m227.term (by decide +kernel)
  have apart110 : cls m223.term ≠ cls m228.term :=
    distinctMessages m223.term m228.term (by decide +kernel)
  have apart111 : cls m223.term ≠ cls m253.term :=
    distinctMessages m223.term m253.term (by decide +kernel)
  have apart112 : cls m223.term ≠ cls m251.term :=
    distinctMessages m223.term m251.term (by decide +kernel)
  have apart113 : cls m223.term ≠ cls m240.term :=
    distinctMessages m223.term m240.term (by decide +kernel)
  have apart114 : cls m223.term ≠ cls m219.term :=
    distinctMessages m223.term m219.term (by decide +kernel)
  have apart115 : cls m223.term ≠ cls m218.term :=
    distinctMessages m223.term m218.term (by decide +kernel)
  have apart116 : cls m233.term ≠ cls m248.term :=
    distinctMessages m233.term m248.term (by decide +kernel)
  have apart117 : cls m233.term ≠ cls m237.term :=
    distinctMessages m233.term m237.term (by decide +kernel)
  have apart118 : cls m233.term ≠ cls m242.term :=
    distinctMessages m233.term m242.term (by decide +kernel)
  have apart119 : cls m233.term ≠ cls m227.term :=
    distinctMessages m233.term m227.term (by decide +kernel)
  have apart120 : cls m233.term ≠ cls m228.term :=
    distinctMessages m233.term m228.term (by decide +kernel)
  have apart121 : cls m233.term ≠ cls m253.term :=
    distinctMessages m233.term m253.term (by decide +kernel)
  have apart122 : cls m233.term ≠ cls m251.term :=
    distinctMessages m233.term m251.term (by decide +kernel)
  have apart123 : cls m233.term ≠ cls m240.term :=
    distinctMessages m233.term m240.term (by decide +kernel)
  have apart124 : cls m233.term ≠ cls m219.term :=
    distinctMessages m233.term m219.term (by decide +kernel)
  have apart125 : cls m233.term ≠ cls m218.term :=
    distinctMessages m233.term m218.term (by decide +kernel)
  have apart126 : cls m248.term ≠ cls m237.term :=
    distinctMessages m248.term m237.term (by decide +kernel)
  have apart127 : cls m248.term ≠ cls m242.term :=
    distinctMessages m248.term m242.term (by decide +kernel)
  have apart128 : cls m248.term ≠ cls m227.term :=
    distinctMessages m248.term m227.term (by decide +kernel)
  have apart129 : cls m248.term ≠ cls m228.term :=
    distinctMessages m248.term m228.term (by decide +kernel)
  have apart130 : cls m248.term ≠ cls m253.term :=
    distinctMessages m248.term m253.term (by decide +kernel)
  have apart131 : cls m248.term ≠ cls m251.term :=
    distinctMessages m248.term m251.term (by decide +kernel)
  have apart132 : cls m248.term ≠ cls m240.term :=
    distinctMessages m248.term m240.term (by decide +kernel)
  have apart133 : cls m248.term ≠ cls m219.term :=
    distinctMessages m248.term m219.term (by decide +kernel)
  have apart134 : cls m248.term ≠ cls m218.term :=
    distinctMessages m248.term m218.term (by decide +kernel)
  have apart135 : cls m237.term ≠ cls m242.term :=
    distinctMessages m237.term m242.term (by decide +kernel)
  have apart136 : cls m237.term ≠ cls m227.term :=
    distinctMessages m237.term m227.term (by decide +kernel)
  have apart137 : cls m237.term ≠ cls m228.term :=
    distinctMessages m237.term m228.term (by decide +kernel)
  have apart138 : cls m237.term ≠ cls m253.term :=
    distinctMessages m237.term m253.term (by decide +kernel)
  have apart139 : cls m237.term ≠ cls m251.term :=
    distinctMessages m237.term m251.term (by decide +kernel)
  have apart140 : cls m237.term ≠ cls m240.term :=
    distinctMessages m237.term m240.term (by decide +kernel)
  have apart141 : cls m237.term ≠ cls m219.term :=
    distinctMessages m237.term m219.term (by decide +kernel)
  have apart142 : cls m237.term ≠ cls m218.term :=
    distinctMessages m237.term m218.term (by decide +kernel)
  have apart143 : cls m242.term ≠ cls m227.term :=
    distinctMessages m242.term m227.term (by decide +kernel)
  have apart144 : cls m242.term ≠ cls m228.term :=
    distinctMessages m242.term m228.term (by decide +kernel)
  have apart145 : cls m242.term ≠ cls m253.term :=
    distinctMessages m242.term m253.term (by decide +kernel)
  have apart146 : cls m242.term ≠ cls m251.term :=
    distinctMessages m242.term m251.term (by decide +kernel)
  have apart147 : cls m242.term ≠ cls m240.term :=
    distinctMessages m242.term m240.term (by decide +kernel)
  have apart148 : cls m242.term ≠ cls m219.term :=
    distinctMessages m242.term m219.term (by decide +kernel)
  have apart149 : cls m242.term ≠ cls m218.term :=
    distinctMessages m242.term m218.term (by decide +kernel)
  have apart150 : cls m227.term ≠ cls m228.term :=
    distinctMessages m227.term m228.term (by decide +kernel)
  have apart151 : cls m227.term ≠ cls m253.term :=
    distinctMessages m227.term m253.term (by decide +kernel)
  have apart152 : cls m227.term ≠ cls m251.term :=
    distinctMessages m227.term m251.term (by decide +kernel)
  have apart153 : cls m227.term ≠ cls m240.term :=
    distinctMessages m227.term m240.term (by decide +kernel)
  have apart154 : cls m227.term ≠ cls m219.term :=
    distinctMessages m227.term m219.term (by decide +kernel)
  have apart155 : cls m227.term ≠ cls m218.term :=
    distinctMessages m227.term m218.term (by decide +kernel)
  have apart156 : cls m228.term ≠ cls m253.term :=
    distinctMessages m228.term m253.term (by decide +kernel)
  have apart157 : cls m228.term ≠ cls m251.term :=
    distinctMessages m228.term m251.term (by decide +kernel)
  have apart158 : cls m228.term ≠ cls m240.term :=
    distinctMessages m228.term m240.term (by decide +kernel)
  have apart159 : cls m228.term ≠ cls m219.term :=
    distinctMessages m228.term m219.term (by decide +kernel)
  have apart160 : cls m228.term ≠ cls m218.term :=
    distinctMessages m228.term m218.term (by decide +kernel)
  have apart161 : cls m253.term ≠ cls m251.term :=
    distinctMessages m253.term m251.term (by decide +kernel)
  have apart162 : cls m253.term ≠ cls m240.term :=
    distinctMessages m253.term m240.term (by decide +kernel)
  have apart163 : cls m253.term ≠ cls m219.term :=
    distinctMessages m253.term m219.term (by decide +kernel)
  have apart164 : cls m253.term ≠ cls m218.term :=
    distinctMessages m253.term m218.term (by decide +kernel)
  have apart165 : cls m251.term ≠ cls m240.term :=
    distinctMessages m251.term m240.term (by decide +kernel)
  have apart166 : cls m251.term ≠ cls m219.term :=
    distinctMessages m251.term m219.term (by decide +kernel)
  have apart167 : cls m251.term ≠ cls m218.term :=
    distinctMessages m251.term m218.term (by decide +kernel)
  have apart168 : cls m240.term ≠ cls m219.term :=
    distinctMessages m240.term m219.term (by decide +kernel)
  have apart169 : cls m240.term ≠ cls m218.term :=
    distinctMessages m240.term m218.term (by decide +kernel)
  have apart170 : cls m219.term ≠ cls m218.term :=
    distinctMessages m219.term m218.term (by decide +kernel)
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
  have apart0 : cls m216.term ≠ cls m217.term :=
    distinctMessages m216.term m217.term (by decide +kernel)
  have apart1 : cls m216.term ≠ cls m215.term :=
    distinctMessages m216.term m215.term (by decide +kernel)
  have apart2 : cls m217.term ≠ cls m215.term :=
    distinctMessages m217.term m215.term (by decide +kernel)
  have apart3 : cls m2.term ≠ cls m17.term :=
    distinctMessages m2.term m17.term (by decide +kernel)
  have apart4 : cls m2.term ≠ cls m53.term :=
    distinctMessages m2.term m53.term (by decide +kernel)
  have apart5 : cls m2.term ≠ cls m34.term :=
    distinctMessages m2.term m34.term (by decide +kernel)
  have apart6 : cls m2.term ≠ cls m54.term :=
    distinctMessages m2.term m54.term (by decide +kernel)
  have apart7 : cls m2.term ≠ cls m35.term :=
    distinctMessages m2.term m35.term (by decide +kernel)
  have apart8 : cls m2.term ≠ cls m55.term :=
    distinctMessages m2.term m55.term (by decide +kernel)
  have apart9 : cls m2.term ≠ cls m4.term :=
    distinctMessages m2.term m4.term (by decide +kernel)
  have apart10 : cls m17.term ≠ cls m53.term :=
    distinctMessages m17.term m53.term (by decide +kernel)
  have apart11 : cls m17.term ≠ cls m34.term :=
    distinctMessages m17.term m34.term (by decide +kernel)
  have apart12 : cls m17.term ≠ cls m54.term :=
    distinctMessages m17.term m54.term (by decide +kernel)
  have apart13 : cls m17.term ≠ cls m35.term :=
    distinctMessages m17.term m35.term (by decide +kernel)
  have apart14 : cls m17.term ≠ cls m55.term :=
    distinctMessages m17.term m55.term (by decide +kernel)
  have apart15 : cls m17.term ≠ cls m4.term :=
    distinctMessages m17.term m4.term (by decide +kernel)
  have apart16 : cls m53.term ≠ cls m34.term :=
    distinctMessages m53.term m34.term (by decide +kernel)
  have apart17 : cls m53.term ≠ cls m54.term :=
    distinctMessages m53.term m54.term (by decide +kernel)
  have apart18 : cls m53.term ≠ cls m35.term :=
    distinctMessages m53.term m35.term (by decide +kernel)
  have apart19 : cls m53.term ≠ cls m55.term :=
    distinctMessages m53.term m55.term (by decide +kernel)
  have apart20 : cls m53.term ≠ cls m4.term :=
    distinctMessages m53.term m4.term (by decide +kernel)
  have apart21 : cls m34.term ≠ cls m54.term :=
    distinctMessages m34.term m54.term (by decide +kernel)
  have apart22 : cls m34.term ≠ cls m35.term :=
    distinctMessages m34.term m35.term (by decide +kernel)
  have apart23 : cls m34.term ≠ cls m55.term :=
    distinctMessages m34.term m55.term (by decide +kernel)
  have apart24 : cls m34.term ≠ cls m4.term :=
    distinctMessages m34.term m4.term (by decide +kernel)
  have apart25 : cls m54.term ≠ cls m35.term :=
    distinctMessages m54.term m35.term (by decide +kernel)
  have apart26 : cls m54.term ≠ cls m55.term :=
    distinctMessages m54.term m55.term (by decide +kernel)
  have apart27 : cls m54.term ≠ cls m4.term :=
    distinctMessages m54.term m4.term (by decide +kernel)
  have apart28 : cls m35.term ≠ cls m55.term :=
    distinctMessages m35.term m55.term (by decide +kernel)
  have apart29 : cls m35.term ≠ cls m4.term :=
    distinctMessages m35.term m4.term (by decide +kernel)
  have apart30 : cls m55.term ≠ cls m4.term :=
    distinctMessages m55.term m4.term (by decide +kernel)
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
  have apart0 : cls m46.term ≠ cls m48.term :=
    distinctMessages m46.term m48.term (by decide +kernel)
  have apart1 : cls m46.term ≠ cls m50.term :=
    distinctMessages m46.term m50.term (by decide +kernel)
  have apart2 : cls m46.term ≠ cls m7.term :=
    distinctMessages m46.term m7.term (by decide +kernel)
  have apart3 : cls m46.term ≠ cls m9.term :=
    distinctMessages m46.term m9.term (by decide +kernel)
  have apart4 : cls m46.term ≠ cls m38.term :=
    distinctMessages m46.term m38.term (by decide +kernel)
  have apart5 : cls m46.term ≠ cls m44.term :=
    distinctMessages m46.term m44.term (by decide +kernel)
  have apart6 : cls m48.term ≠ cls m50.term :=
    distinctMessages m48.term m50.term (by decide +kernel)
  have apart7 : cls m48.term ≠ cls m7.term :=
    distinctMessages m48.term m7.term (by decide +kernel)
  have apart8 : cls m48.term ≠ cls m9.term :=
    distinctMessages m48.term m9.term (by decide +kernel)
  have apart9 : cls m48.term ≠ cls m38.term :=
    distinctMessages m48.term m38.term (by decide +kernel)
  have apart10 : cls m48.term ≠ cls m44.term :=
    distinctMessages m48.term m44.term (by decide +kernel)
  have apart11 : cls m50.term ≠ cls m7.term :=
    distinctMessages m50.term m7.term (by decide +kernel)
  have apart12 : cls m50.term ≠ cls m9.term :=
    distinctMessages m50.term m9.term (by decide +kernel)
  have apart13 : cls m50.term ≠ cls m38.term :=
    distinctMessages m50.term m38.term (by decide +kernel)
  have apart14 : cls m50.term ≠ cls m44.term :=
    distinctMessages m50.term m44.term (by decide +kernel)
  have apart15 : cls m7.term ≠ cls m9.term :=
    distinctMessages m7.term m9.term (by decide +kernel)
  have apart16 : cls m7.term ≠ cls m38.term :=
    distinctMessages m7.term m38.term (by decide +kernel)
  have apart17 : cls m7.term ≠ cls m44.term :=
    distinctMessages m7.term m44.term (by decide +kernel)
  have apart18 : cls m9.term ≠ cls m38.term :=
    distinctMessages m9.term m38.term (by decide +kernel)
  have apart19 : cls m9.term ≠ cls m44.term :=
    distinctMessages m9.term m44.term (by decide +kernel)
  have apart20 : cls m38.term ≠ cls m44.term :=
    distinctMessages m38.term m44.term (by decide +kernel)
  have apart21 : cls m2.term ≠ cls m17.term :=
    distinctMessages m2.term m17.term (by decide +kernel)
  have apart22 : cls m2.term ≠ cls m53.term :=
    distinctMessages m2.term m53.term (by decide +kernel)
  have apart23 : cls m2.term ≠ cls m34.term :=
    distinctMessages m2.term m34.term (by decide +kernel)
  have apart24 : cls m2.term ≠ cls m54.term :=
    distinctMessages m2.term m54.term (by decide +kernel)
  have apart25 : cls m2.term ≠ cls m35.term :=
    distinctMessages m2.term m35.term (by decide +kernel)
  have apart26 : cls m2.term ≠ cls m55.term :=
    distinctMessages m2.term m55.term (by decide +kernel)
  have apart27 : cls m17.term ≠ cls m53.term :=
    distinctMessages m17.term m53.term (by decide +kernel)
  have apart28 : cls m17.term ≠ cls m34.term :=
    distinctMessages m17.term m34.term (by decide +kernel)
  have apart29 : cls m17.term ≠ cls m54.term :=
    distinctMessages m17.term m54.term (by decide +kernel)
  have apart30 : cls m17.term ≠ cls m35.term :=
    distinctMessages m17.term m35.term (by decide +kernel)
  have apart31 : cls m17.term ≠ cls m55.term :=
    distinctMessages m17.term m55.term (by decide +kernel)
  have apart32 : cls m53.term ≠ cls m34.term :=
    distinctMessages m53.term m34.term (by decide +kernel)
  have apart33 : cls m53.term ≠ cls m54.term :=
    distinctMessages m53.term m54.term (by decide +kernel)
  have apart34 : cls m53.term ≠ cls m35.term :=
    distinctMessages m53.term m35.term (by decide +kernel)
  have apart35 : cls m53.term ≠ cls m55.term :=
    distinctMessages m53.term m55.term (by decide +kernel)
  have apart36 : cls m34.term ≠ cls m54.term :=
    distinctMessages m34.term m54.term (by decide +kernel)
  have apart37 : cls m34.term ≠ cls m35.term :=
    distinctMessages m34.term m35.term (by decide +kernel)
  have apart38 : cls m34.term ≠ cls m55.term :=
    distinctMessages m34.term m55.term (by decide +kernel)
  have apart39 : cls m54.term ≠ cls m35.term :=
    distinctMessages m54.term m35.term (by decide +kernel)
  have apart40 : cls m54.term ≠ cls m55.term :=
    distinctMessages m54.term m55.term (by decide +kernel)
  have apart41 : cls m35.term ≠ cls m55.term :=
    distinctMessages m35.term m55.term (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_Naming_Structure : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.Naming_Structure.deep := by
  intro θ _
  change (∀ (msg_zone : Message), InDomain sourceTheory.sig .msg msg_zone → (∀ (msg_name : Message), InDomain sourceTheory.sig .msg msg_name → (∀ (time_i : Rat), ((observed "NameInZone" [cls msg_zone, cls msg_name] time_i) → (((EqE sourceTheory.sig.equations msg_zone (.app "zone" [(.pub "Parent".toUTF8)])) ∧ (EqE sourceTheory.sig.equations msg_name (.app "name" [(.pub "NameX".toUTF8)]))) ∨ ((EqE sourceTheory.sig.equations msg_zone (.app "zone" [(.pub "ChildX".toUTF8)])) ∧ (EqE sourceTheory.sig.equations msg_name (.app "name" [(.pub "NameX".toUTF8)]))))))))
  intro msg_zone _ msg_name _ time_i
  rintro h0
  have rows_h0 := possibilities_NameInZone h0
  simp only [List.cons.injEq, and_true] at rows_h0
  try simp only [← Msg.cls_eq_iff] at *
  first
  | exact Or.inl ⟨rows_h0.2.1, rows_h0.2.2⟩
  | exact Or.inr ⟨rows_h0.2.1, rows_h0.2.2⟩
  | rcases rows_h0 with row | row <;> first | exact Or.inl ⟨row.2.1, row.2.2⟩ | exact Or.inr ⟨row.2.1, row.2.2⟩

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

theorem proof : RHINE_Protocol_NSDI23_Revision.Normal_Resolution_Child_T1 := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m4.term, m4.built, m2.term, m2.built, m44.term, m44.built, m53.term, m53.built, m54.term, m54.built, m55.term, m55.built, m254.term, m254.built, m255.term, m255.built, m173.term, m173.built, 25, 36, 115, 2, 138,
    ⟨⟨25, rfl, ⟨by decide, by decide⟩, (.tail _ (.head _))⟩, ⟨⟨36, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨115, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))⟩, ⟨⟨2, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨138, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))⟩, (by rintro ⟨_, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred)⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end RHINE_Protocol_NSDI23_Revision.Normal_Resolution_Child_T1
