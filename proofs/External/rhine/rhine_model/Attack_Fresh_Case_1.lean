import TamarinDyLean.ProtocolProofs.GroundSingle
import External.rhine.rhine_model.Trace
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace RHINE_Protocol_NSDI23_Revision.Attack_Fresh_Case_1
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
private def m7 : Value sourceTheory.sig := .fresh 28
private def m8 : Value sourceTheory.sig := .app "pk" [m7] (by decide)
private def m9 : Value sourceTheory.sig := .fresh 33
private def m10 : Value sourceTheory.sig := .app "pk" [m9] (by decide)
private def m11 : Value sourceTheory.sig := .pub "DSum"
private def m12 : Value sourceTheory.sig := .pub "Parent"
private def m13 : Value sourceTheory.sig := .app "zone" [m12] (by decide)
private def m14 : Value sourceTheory.sig := .pub "TBSCert"
private def m15 : Value sourceTheory.sig := .fresh 38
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
private def m44 : Value sourceTheory.sig := .fresh 56
private def m45 : Value sourceTheory.sig := .app "pk" [m44] (by decide)
private def m46 : Value sourceTheory.sig := .fresh 65
private def m47 : Value sourceTheory.sig := .app "pk" [m46] (by decide)
private def m48 : Value sourceTheory.sig := .fresh 70
private def m49 : Value sourceTheory.sig := .app "pk" [m48] (by decide)
private def m50 : Value sourceTheory.sig := .fresh 75
private def m51 : Value sourceTheory.sig := .app "pk" [m50] (by decide)
private def m52 : Value sourceTheory.sig := .fresh 86
private def m53 : Value sourceTheory.sig := .app "pk" [m52] (by decide)
private def m54 : Value sourceTheory.sig := .fresh 7
private def m55 : Value sourceTheory.sig := .app "pk" [m54] (by decide)
private def m56 : Value sourceTheory.sig := .fresh 12
private def m57 : Value sourceTheory.sig := .app "pk" [m56] (by decide)
private def m58 : Value sourceTheory.sig := .pub "SDReq"
private def m59 : Value sourceTheory.sig := .fresh 17
private def m60 : Value sourceTheory.sig := .app "pk" [m59] (by decide)
private def m61 : Value sourceTheory.sig := .pub "$CA.1"
private def m62 : Value sourceTheory.sig := .pub "$L1.1"
private def m63 : Value sourceTheory.sig := .pub "$L2.1"
private def m64 : Value sourceTheory.sig := .app "pair" [m62, m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "pair" [m61, m64] (by decide)
private def m66 : Value sourceTheory.sig := .app "pair" [m4, m65] (by decide)
private def m67 : Value sourceTheory.sig := .app "pair" [m60, m66] (by decide)
private def m68 : Value sourceTheory.sig := .app "pair" [m2, m67] (by decide)
private def m69 : Value sourceTheory.sig := .app "pair" [m43, m68] (by decide)
private def m70 : Value sourceTheory.sig := .app "pair" [m32, m69] (by decide)
private def m71 : Value sourceTheory.sig := .app "pair" [m58, m70] (by decide)
private def m72 : Value sourceTheory.sig := .app "sign" [m71, m59] (by decide)
private def m73 : Value sourceTheory.sig := .pub "$C"
private def m74 : Value sourceTheory.sig := .pub "$CA.2"
private def m75 : Value sourceTheory.sig := .pub "$L1.2"
private def m76 : Value sourceTheory.sig := .pub "$L2.2"
private def m77 : Value sourceTheory.sig := .app "pair" [m75, m76] (by decide)
private def m78 : Value sourceTheory.sig := .app "pair" [m74, m77] (by decide)
private def m79 : Value sourceTheory.sig := .app "pair" [m4, m78] (by decide)
private def m80 : Value sourceTheory.sig := .app "pair" [m45, m79] (by decide)
private def m81 : Value sourceTheory.sig := .app "pair" [m73, m80] (by decide)
private def m82 : Value sourceTheory.sig := .app "pair" [m43, m81] (by decide)
private def m83 : Value sourceTheory.sig := .app "pair" [m32, m82] (by decide)
private def m84 : Value sourceTheory.sig := .app "pair" [m58, m83] (by decide)
private def m85 : Value sourceTheory.sig := .app "sign" [m84, m44] (by decide)
private def m86 : Value sourceTheory.sig := .app "pair" [m84, m85] (by decide)
private def m87 : Value sourceTheory.sig := .app "pair" [m4, m86] (by decide)
private def m88 : Value sourceTheory.sig := .app "pair" [m73, m87] (by decide)
private def m89 : Value sourceTheory.sig := .app "pair" [m71, m72] (by decide)
private def m90 : Value sourceTheory.sig := .app "pair" [m4, m89] (by decide)
private def m91 : Value sourceTheory.sig := .app "pair" [m2, m90] (by decide)
private def m92 : Value sourceTheory.sig := .pub "SDApproval"
private def m93 : Value sourceTheory.sig := .app "h" [m89] (by decide)
private def m94 : Value sourceTheory.sig := .app "pair" [m92, m93] (by decide)
private def m95 : Value sourceTheory.sig := .app "h" [m86] (by decide)
private def m96 : Value sourceTheory.sig := .app "pair" [m92, m95] (by decide)
private def m97 : Value sourceTheory.sig := .app "sign" [m96, m15] (by decide)
private def m98 : Value sourceTheory.sig := .app "pair" [m97, m41] (by decide)
private def m99 : Value sourceTheory.sig := .app "pair" [m73, m98] (by decide)
private def m100 : Value sourceTheory.sig := .app "pair" [m4, m99] (by decide)
private def m101 : Value sourceTheory.sig := .pub "$L1_P"
private def m102 : Value sourceTheory.sig := .pub "$L2_P"
private def m103 : Value sourceTheory.sig := .app "pair" [m101, m102] (by decide)
private def m104 : Value sourceTheory.sig := .app "pair" [m21, m103] (by decide)
private def m105 : Value sourceTheory.sig := .pub "?rcP_sig"
private def m106 : Value sourceTheory.sig := .app "pair" [m104, m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "sign" [m94, m15] (by decide)
private def m108 : Value sourceTheory.sig := .app "pair" [m33, m106] (by decide)
private def m109 : Value sourceTheory.sig := .app "pair" [m107, m108] (by decide)
private def m110 : Value sourceTheory.sig := .app "pair" [m89, m109] (by decide)
private def m111 : Value sourceTheory.sig := .app "pair" [m61, m110] (by decide)
private def m112 : Value sourceTheory.sig := .app "pair" [m2, m111] (by decide)
private def m113 : Value sourceTheory.sig := .app "pair" [m30, m32] (by decide)
private def m114 : Value sourceTheory.sig := .app "sign" [m113, m54] (by decide)
private def m115 : Value sourceTheory.sig := .app "sign" [m113, m56] (by decide)
private def m116 : Value sourceTheory.sig := .app "pair" [m60, m61] (by decide)
private def m117 : Value sourceTheory.sig := .app "pair" [m2, m116] (by decide)
private def m118 : Value sourceTheory.sig := .app "pair" [m43, m117] (by decide)
private def m119 : Value sourceTheory.sig := .app "pair" [m14, m118] (by decide)
private def m120 : Value sourceTheory.sig := .app "pair" [m107, m119] (by decide)
private def m121 : Value sourceTheory.sig := .pub "PreLog"
private def m122 : Value sourceTheory.sig := .app "pair" [m89, m120] (by decide)
private def m123 : Value sourceTheory.sig := .app "pair" [m121, m122] (by decide)
private def m124 : Value sourceTheory.sig := .app "sign" [m123, m52] (by decide)
private def m125 : Value sourceTheory.sig := .app "pair" [m123, m124] (by decide)
private def m126 : Value sourceTheory.sig := .app "pair" [m63, m125] (by decide)
private def m127 : Value sourceTheory.sig := .app "pair" [m62, m126] (by decide)
private def m128 : Value sourceTheory.sig := .app "pair" [m61, m127] (by decide)
private def m129 : Value sourceTheory.sig := .pub "$L1_P.1"
private def m130 : Value sourceTheory.sig := .pub "$L2_P.1"
private def m131 : Value sourceTheory.sig := .app "pair" [m129, m130] (by decide)
private def m132 : Value sourceTheory.sig := .app "pair" [m21, m131] (by decide)
private def m133 : Value sourceTheory.sig := .pub "?rcP_sig.1"
private def m134 : Value sourceTheory.sig := .app "pair" [m132, m133] (by decide)
private def m135 : Value sourceTheory.sig := .app "pair" [m33, m134] (by decide)
private def m136 : Value sourceTheory.sig := .app "pair" [m125, m135] (by decide)
private def m137 : Value sourceTheory.sig := .app "pair" [m63, m136] (by decide)
private def m138 : Value sourceTheory.sig := .app "pair" [m62, m137] (by decide)
private def m139 : Value sourceTheory.sig := .app "pair" [m61, m138] (by decide)
private def m140 : Value sourceTheory.sig := .pub "LogAttest"
private def m141 : Value sourceTheory.sig := .app "h" [m119] (by decide)
private def m142 : Value sourceTheory.sig := .app "pair" [m43, m141] (by decide)
private def m143 : Value sourceTheory.sig := .app "pair" [m63, m142] (by decide)
private def m144 : Value sourceTheory.sig := .app "pair" [m62, m143] (by decide)
private def m145 : Value sourceTheory.sig := .app "pair" [m61, m144] (by decide)
private def m146 : Value sourceTheory.sig := .app "pair" [m32, m145] (by decide)
private def m147 : Value sourceTheory.sig := .app "pair" [m62, m146] (by decide)
private def m148 : Value sourceTheory.sig := .app "h" [m147] (by decide)
private def m149 : Value sourceTheory.sig := .app "pair" [m140, m148] (by decide)
private def m150 : Value sourceTheory.sig := .app "sign" [m149, m54] (by decide)
private def m151 : Value sourceTheory.sig := .app "pair" [m63, m146] (by decide)
private def m152 : Value sourceTheory.sig := .app "h" [m151] (by decide)
private def m153 : Value sourceTheory.sig := .app "pair" [m140, m152] (by decide)
private def m154 : Value sourceTheory.sig := .app "sign" [m153, m56] (by decide)
private def m155 : Value sourceTheory.sig := .app "pair" [m150, m154] (by decide)
private def m156 : Value sourceTheory.sig := .app "pair" [m61, m155] (by decide)
private def m157 : Value sourceTheory.sig := .app "pair" [m63, m156] (by decide)
private def m158 : Value sourceTheory.sig := .app "pair" [m62, m157] (by decide)
private def m159 : Value sourceTheory.sig := .pub "DTAdd"
private def m160 : Value sourceTheory.sig := .app "pair" [m146, m155] (by decide)
private def m161 : Value sourceTheory.sig := .app "pair" [m62, m160] (by decide)
private def m162 : Value sourceTheory.sig := .app "pair" [m159, m161] (by decide)
private def m163 : Value sourceTheory.sig := .app "sign" [m162, m52] (by decide)
private def m164 : Value sourceTheory.sig := .app "pair" [m162, m163] (by decide)
private def m165 : Value sourceTheory.sig := .app "pair" [m62, m164] (by decide)
private def m166 : Value sourceTheory.sig := .app "pair" [m61, m165] (by decide)
private def m167 : Value sourceTheory.sig := .pub "LogCfm"
private def m168 : Value sourceTheory.sig := .app "h" [m146] (by decide)
private def m169 : Value sourceTheory.sig := .app "pair" [m62, m168] (by decide)
private def m170 : Value sourceTheory.sig := .app "pair" [m167, m169] (by decide)
private def m171 : Value sourceTheory.sig := .app "sign" [m170, m54] (by decide)
private def m172 : Value sourceTheory.sig := .app "pair" [m170, m171] (by decide)
private def m173 : Value sourceTheory.sig := .app "pair" [m61, m172] (by decide)
private def m174 : Value sourceTheory.sig := .app "pair" [m62, m173] (by decide)
private def m175 : Value sourceTheory.sig := .app "pair" [m119, m64] (by decide)
private def m176 : Value sourceTheory.sig := .app "sign" [m175, m52] (by decide)
private def m177 : Value sourceTheory.sig := .app "pair" [m175, m176] (by decide)
private def m178 : Value sourceTheory.sig := .app "pair" [m33, m177] (by decide)
private def m179 : Value sourceTheory.sig := .app "pair" [m2, m178] (by decide)
private def m180 : Value sourceTheory.sig := .app "pair" [m61, m179] (by decide)
private def m181 : Value sourceTheory.sig := .app "pair" [m154, m172] (by decide)
private def m182 : Value sourceTheory.sig := .app "pair" [m150, m181] (by decide)
private def m183 : Value sourceTheory.sig := .app "pair" [m178, m182] (by decide)
private def m184 : Value sourceTheory.sig := .app "pair" [m2, m183] (by decide)
private def m185 : Value sourceTheory.sig := .app "pair" [m61, m184] (by decide)
private def m186 : Value sourceTheory.sig := .app "verify" [m85, m84, m45] (by decide)
private def m187 : Value sourceTheory.sig := .app "true" [] (by decide)
private def m188 : Value sourceTheory.sig := .app "verify" [m107, m94, m16] (by decide)
private def m189 : Value sourceTheory.sig := .app "verify" [m72, m71, m60] (by decide)
private def m190 : Value sourceTheory.sig := .app "verify" [m114, m113, m55] (by decide)
private def m191 : Value sourceTheory.sig := .app "verify" [m115, m113, m57] (by decide)
private def m192 : Value sourceTheory.sig := .app "verify" [m124, m123, m53] (by decide)
private def m193 : Value sourceTheory.sig := .app "verify" [m150, m149, m55] (by decide)
private def m194 : Value sourceTheory.sig := .app "verify" [m154, m153, m57] (by decide)
private def m195 : Value sourceTheory.sig := .app "verify" [m163, m162, m53] (by decide)
private def m196 : Value sourceTheory.sig := .app "verify" [m171, m170, m55] (by decide)
private def m197 : Value sourceTheory.sig := .app "verify" [m176, m175, m53] (by decide)
private def m198 : Value sourceTheory.sig := .pub "Role_Zone"
private def m199 : Value sourceTheory.sig := .pub "Role_CA"
private def m200 : Value sourceTheory.sig := .pub "Role_Logger"
private def m201 : Value sourceTheory.sig := .fresh 21
private def m202 : Value sourceTheory.sig := .pub "Child_Init"
private def m203 : Value sourceTheory.sig := .app "pair" [m202, m59] (by decide)
private def m204 : Value sourceTheory.sig := .pub "Parent_Init"
private def m205 : Value sourceTheory.sig := .pub "DT_Global_Init_Log"
private def m206 : Value sourceTheory.sig := .pub "Logger_Init"
private def m207 : Value sourceTheory.sig := .app "pair" [m206, m54] (by decide)
private def m208 : Value sourceTheory.sig := .app "pair" [m206, m56] (by decide)
private def m209 : Value sourceTheory.sig := .app "pair" [m202, m44] (by decide)
private def m210 : Value sourceTheory.sig := .pub "Child_Key_Registered"
private def m211 : Value sourceTheory.sig := .app "pair" [m210, m43] (by decide)
private def m212 : Value sourceTheory.sig := .pub "CA_Init"
private def m213 : Value sourceTheory.sig := .app "pair" [m212, m52] (by decide)
private def m214 : Value sourceTheory.sig := .pub "CA_Preissuance_1"
private def m215 : Value sourceTheory.sig := .app "pair" [m214, m32] (by decide)
private def m216 : Value sourceTheory.sig := .pub "DSP_Retrieval"
private def m217 : Value sourceTheory.sig := .fresh 105
private def m218 : Value sourceTheory.sig := .app "pair" [m216, m217] (by decide)
private def m219 : Value sourceTheory.sig := .pub "CA_Preissuance_2"
private def m220 : Value sourceTheory.sig := .app "pair" [m219, m32] (by decide)
private def m221 : Value sourceTheory.sig := .pub "Logger_Attest"
private def m222 : Value sourceTheory.sig := .app "pair" [m221, m32] (by decide)
private def m223 : Value sourceTheory.sig := .pub "CA_Request_Logging"
private def m224 : Value sourceTheory.sig := .app "pair" [m223, m32] (by decide)
private def m225 : Value sourceTheory.sig := .pub "DT_Aggregate_T0"
private def m226 : Value sourceTheory.sig := .pub "Logger_Confirm"
private def m227 : Value sourceTheory.sig := .app "pair" [m226, m32] (by decide)
private def m228 : Value sourceTheory.sig := .pub "CA_Issuance"
private def m229 : Value sourceTheory.sig := .app "pair" [m228, m32] (by decide)
private def m230 : Value sourceTheory.sig := .pub "Child_Accept"
private def m231 : Value sourceTheory.sig := .app "pair" [m230, m32] (by decide)
private def m232 : Value sourceTheory.sig := .pub "NameX"
private def m233 : Value sourceTheory.sig := .app "name" [m232] (by decide)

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
    fresh sourceTheory 12,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 12)],
        publicNames := [("A", "$L2.1")] },
    fresh sourceTheory 17,
    -- Child_Init
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("zskC", 17)],
        publicNames := [("C", "$C.1")] },
    fresh sourceTheory 21,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 21)],
        publicNames := [("A", "$P")] },
    -- Compromise
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 21)],
        publicNames := [("A", "$P")] },
    fresh sourceTheory 28,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 28)],
        publicNames := [("A", "$L1")] },
    fresh sourceTheory 33,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 33)],
        publicNames := [("A", "$L2")] },
    fresh sourceTheory 38,
    -- Parent_Init
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("skCA", 2), ("zskP", 38)],
        messages := [("pkL1", m8), ("pkL2", m10)],
        publicNames := [("CA", "$CA"), ("L1", "$L1"), ("L2", "$L2"), ("P", "$P")] },
    -- DT_Global_Init_Log
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
        messages := [("dsum_P", m30)] },
    -- Logger_Init
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("skL", 7)],
        publicNames := [("L", "$L1.1")] },
    -- Logger_Init
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("skL", 12)],
        publicNames := [("L", "$L2.1")] },
    -- Compromise_Zone_P
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        fresh := [("zskP", 38)],
        publicNames := [("P", "$P")] },
    fresh sourceTheory 56,
    -- Child_Init
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("zskC", 56)],
        publicNames := [("C", "$C")] },
    -- Child_Init_Select_T0_X
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("zskC", 56)],
        publicNames := [("C", "$C")] },
    -- Parent_ChildRegister
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("zskP", 38)],
        messages := [("epoch", m32), ("rcP", m41), ("zone", m43), ("zpkC", m45)],
        publicNames := [("C", "$C"), ("P", "$P")] },
    fresh sourceTheory 65,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 65)],
        publicNames := [("A", "$CA.2")] },
    fresh sourceTheory 70,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 70)],
        publicNames := [("A", "$L1.2")] },
    fresh sourceTheory 75,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 75)],
        publicNames := [("A", "$L2.2")] },
    -- Child_Submit_SDR
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("zskC", 56)],
        messages := [("epoch", m32), ("pkCA", m47), ("pkL1", m49), ("pkL2", m51), ("zone", m43), ("zpkP", m16)],
        publicNames := [("C", "$C"), ("CA", "$CA.2"), ("L1", "$L1.2"), ("L2", "$L2.2"), ("P", "$P")] },
    -- Child_Init_Select_T0_X
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("zskC", 17)],
        publicNames := [("C", "$C.1")] },
    fresh sourceTheory 86,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 86)],
        publicNames := [("A", "$CA.1")] },
    -- CA_Init
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("skCA", 86)],
        publicNames := [("CA", "$CA.1")] },
    -- Child_Submit_SDR
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("zskC", 17)],
        messages := [("epoch", m32), ("pkCA", m53), ("pkL1", m55), ("pkL2", m57), ("zone", m43), ("zpkP", m16)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    -- Child_Send_Approved_SDR
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("zskC", 17)],
        messages := [("apv", m0), ("epoch", m32), ("rcP", m1), ("sdr_sig", m72), ("zone", m43), ("zpkC", m60), ("zpkP", m16)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    publicName sourceTheory "$C",
    publicName sourceTheory "SDReq",
    publicName sourceTheory "T0",
    construct sourceTheory "epoch" [m31] (by decide +kernel),
    publicName sourceTheory "ChildX",
    construct sourceTheory "zone" [m42] (by decide +kernel),
    observe sourceTheory m88,
    construct sourceTheory "snd" [m88] (by decide +kernel),
    construct sourceTheory "snd" [m87] (by decide +kernel),
    construct sourceTheory "fst" [m86] (by decide +kernel),
    construct sourceTheory "snd" [m84] (by decide +kernel),
    construct sourceTheory "snd" [m83] (by decide +kernel),
    construct sourceTheory "snd" [m82] (by decide +kernel),
    construct sourceTheory "snd" [m81] (by decide +kernel),
    construct sourceTheory "fst" [m80] (by decide +kernel),
    publicName sourceTheory "$CA.2",
    publicName sourceTheory "$L1.2",
    publicName sourceTheory "$L2.2",
    construct sourceTheory "pair" [m75, m76] (by decide +kernel),
    construct sourceTheory "pair" [m74, m77] (by decide +kernel),
    construct sourceTheory "pair" [m4, m78] (by decide +kernel),
    construct sourceTheory "snd" [m86] (by decide +kernel),
    send sourceTheory m88,
    -- Parent_Approve_SDR
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("zskP", 38)],
        messages := [("epoch", m32), ("rcP", m41), ("sdr_sig", m85), ("zone", m43), ("zpkC", m45)],
        publicNames := [("C", "$C"), ("CA", "$CA.2"), ("L1", "$L1.2"), ("L2", "$L2.2"), ("P", "$P")] },
    publicName sourceTheory "$CA.1",
    observe sourceTheory m91,
    construct sourceTheory "snd" [m91] (by decide +kernel),
    construct sourceTheory "snd" [m90] (by decide +kernel),
    construct sourceTheory "fst" [m89] (by decide +kernel),
    construct sourceTheory "snd" [m71] (by decide +kernel),
    construct sourceTheory "snd" [m70] (by decide +kernel),
    construct sourceTheory "snd" [m69] (by decide +kernel),
    construct sourceTheory "snd" [m68] (by decide +kernel),
    construct sourceTheory "fst" [m67] (by decide +kernel),
    publicName sourceTheory "$L1.1",
    publicName sourceTheory "$L2.1",
    construct sourceTheory "pair" [m62, m63] (by decide +kernel),
    construct sourceTheory "pair" [m61, m64] (by decide +kernel),
    construct sourceTheory "pair" [m4, m65] (by decide +kernel),
    construct sourceTheory "snd" [m89] (by decide +kernel),
    publicName sourceTheory "SDApproval",
    construct sourceTheory "h" [m89] (by decide +kernel),
    construct sourceTheory "pair" [m92, m93] (by decide +kernel),
    observe sourceTheory m15,
    construct sourceTheory "sign" [m94, m15] (by decide +kernel),
    publicName sourceTheory "RCert",
    publicName sourceTheory "TBSCert",
    publicName sourceTheory "Parent",
    construct sourceTheory "zone" [m12] (by decide +kernel),
    observe sourceTheory m100,
    construct sourceTheory "snd" [m100] (by decide +kernel),
    construct sourceTheory "snd" [m99] (by decide +kernel),
    construct sourceTheory "snd" [m98] (by decide +kernel),
    construct sourceTheory "snd" [m41] (by decide +kernel),
    construct sourceTheory "fst" [m40] (by decide +kernel),
    construct sourceTheory "fst" [m37] (by decide +kernel),
    construct sourceTheory "snd" [m21] (by decide +kernel),
    construct sourceTheory "snd" [m20] (by decide +kernel),
    construct sourceTheory "snd" [m19] (by decide +kernel),
    construct sourceTheory "fst" [m18] (by decide +kernel),
    publicName sourceTheory "$CA",
    publicName sourceTheory "$L1_P",
    publicName sourceTheory "$L2_P",
    construct sourceTheory "pair" [m101, m102] (by decide +kernel),
    construct sourceTheory "pair" [m21, m103] (by decide +kernel),
    publicName sourceTheory "?rcP_sig",
    construct sourceTheory "pair" [m104, m105] (by decide +kernel),
    construct sourceTheory "pair" [m33, m106] (by decide +kernel),
    construct sourceTheory "pair" [m107, m108] (by decide +kernel),
    construct sourceTheory "pair" [m89, m109] (by decide +kernel),
    construct sourceTheory "pair" [m61, m110] (by decide +kernel),
    construct sourceTheory "pair" [m2, m111] (by decide +kernel),
    send sourceTheory m112,
    fresh sourceTheory 105,
    -- CA_Preissuance_1
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("dsrid", 105), ("skCA", 86)],
        messages := [("apv", m107), ("epoch", m32), ("rcP", m108), ("sdr_sig", m72), ("zone", m43), ("zpkC", m60), ("zpkP", m16)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    -- DSP_Retrieval
    GroundBindings.protocolStep sourceTheory 33 (by decide) {
        fresh := [("dsrid", 105), ("skL1", 7), ("skL2", 12)],
        messages := [("dlgts", m27), ("epoch", m32), ("htbs", m22), ("rest", m24), ("zone", m13)],
        publicNames := [("Client", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1")] },
    -- CA_Preissuance_2
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
        fresh := [("dsrid", 105), ("skCA", 86)],
        messages := [("apv", m107), ("dlgt1", m25), ("dlgt2", m25), ("dsp_sig1", m114), ("dsp_sig2", m115), ("epoch", m32), ("htbsP", m22), ("pkL1", m55), ("pkL2", m57), ("rcP_sig", m105), ("sdr_sig", m72), ("tbsP", m21), ("zone", m43), ("zpkC", m60)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L1_P", "$L1_P"), ("L2", "$L2.1"), ("L2_P", "$L2_P"), ("P", "$P")] },
    publicName sourceTheory "PreLog",
    construct sourceTheory "pair" [m60, m61] (by decide +kernel),
    construct sourceTheory "pair" [m2, m116] (by decide +kernel),
    construct sourceTheory "pair" [m43, m117] (by decide +kernel),
    construct sourceTheory "pair" [m14, m118] (by decide +kernel),
    construct sourceTheory "pair" [m107, m119] (by decide +kernel),
    construct sourceTheory "pair" [m89, m120] (by decide +kernel),
    construct sourceTheory "pair" [m121, m122] (by decide +kernel),
    observe sourceTheory m128,
    construct sourceTheory "snd" [m128] (by decide +kernel),
    construct sourceTheory "snd" [m127] (by decide +kernel),
    construct sourceTheory "snd" [m126] (by decide +kernel),
    construct sourceTheory "snd" [m125] (by decide +kernel),
    publicName sourceTheory "$L1_P.1",
    publicName sourceTheory "$L2_P.1",
    construct sourceTheory "pair" [m129, m130] (by decide +kernel),
    construct sourceTheory "pair" [m21, m131] (by decide +kernel),
    publicName sourceTheory "?rcP_sig.1",
    construct sourceTheory "pair" [m132, m133] (by decide +kernel),
    construct sourceTheory "pair" [m33, m134] (by decide +kernel),
    construct sourceTheory "pair" [m125, m135] (by decide +kernel),
    construct sourceTheory "pair" [m63, m136] (by decide +kernel),
    construct sourceTheory "pair" [m62, m137] (by decide +kernel),
    construct sourceTheory "pair" [m61, m138] (by decide +kernel),
    send sourceTheory m139,
    -- Logger_Attest
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("skL1", 7), ("skL2", 12)],
        messages := [("apv", m107), ("dlgt1", m25), ("dlgt2", m25), ("epoch", m32), ("hrcp", m22), ("pkCA", m53), ("prl_sig", m124), ("rcP_sig", m133), ("rest", m24), ("sdr_sig", m72), ("tbsP", m21), ("zone", m43), ("zpkC", m60), ("zpkP", m16)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L1_P", "$L1_P.1"), ("L2", "$L2.1"), ("L2_P", "$L2_P.1"), ("P", "$P")] },
    observe sourceTheory m158,
    construct sourceTheory "snd" [m158] (by decide +kernel),
    construct sourceTheory "snd" [m157] (by decide +kernel),
    construct sourceTheory "snd" [m156] (by decide +kernel),
    construct sourceTheory "fst" [m155] (by decide +kernel),
    construct sourceTheory "snd" [m155] (by decide +kernel),
    send sourceTheory m158,
    -- CA_Request_Logging
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("skCA", 86)],
        messages := [("att1", m150), ("att2", m154), ("epoch", m32), ("pkL1", m55), ("pkL2", m57), ("sdr_sig", m72), ("tbsrc", m119), ("zone", m43), ("zpkC", m60)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    publicName sourceTheory "DTAdd",
    observe sourceTheory m166,
    construct sourceTheory "snd" [m166] (by decide +kernel),
    construct sourceTheory "snd" [m165] (by decide +kernel),
    construct sourceTheory "fst" [m164] (by decide +kernel),
    construct sourceTheory "snd" [m162] (by decide +kernel),
    construct sourceTheory "snd" [m161] (by decide +kernel),
    construct sourceTheory "fst" [m160] (by decide +kernel),
    construct sourceTheory "snd" [m146] (by decide +kernel),
    construct sourceTheory "snd" [m145] (by decide +kernel),
    construct sourceTheory "snd" [m144] (by decide +kernel),
    construct sourceTheory "snd" [m143] (by decide +kernel),
    construct sourceTheory "snd" [m142] (by decide +kernel),
    construct sourceTheory "snd" [m164] (by decide +kernel),
    send sourceTheory m165,
    send sourceTheory m166,
    -- DT_Aggregate_T0_New
    GroundBindings.protocolStep sourceTheory 34 (by decide) {
        messages := [("att1", m150), ("att2", m154), ("htbs", m141), ("htbsP", m22), ("lreq_sig", m163), ("pkCA", m53), ("pkL1", m55), ("pkL2", m57), ("zone", m43)],
        publicNames := [("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1")] },
    -- Logger_Confirm
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
        fresh := [("skL1", 7)],
        messages := [("att1", m150), ("att2", m154), ("epoch", m32), ("htbs", m141), ("lreq_sig", m163), ("pkCA", m53), ("pkL1", m55), ("pkL2", m57), ("zone", m43)],
        publicNames := [("C", "$C.2"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P.2")] },
    publicName sourceTheory "LogCfm",
    observe sourceTheory m174,
    construct sourceTheory "snd" [m174] (by decide +kernel),
    construct sourceTheory "snd" [m173] (by decide +kernel),
    construct sourceTheory "fst" [m172] (by decide +kernel),
    construct sourceTheory "snd" [m170] (by decide +kernel),
    construct sourceTheory "snd" [m169] (by decide +kernel),
    construct sourceTheory "snd" [m172] (by decide +kernel),
    send sourceTheory m174,
    -- CA_Issuance
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
        fresh := [("skCA", 86)],
        messages := [("att1", m150), ("att2", m154), ("epoch", m32), ("hnds", m168), ("htbs", m141), ("lcfm_sig", m171), ("lreq", m164), ("pkL1", m55), ("zone", m43), ("zpkC", m60)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P.1")] },
    construct sourceTheory "pair" [m119, m64] (by decide +kernel),
    observe sourceTheory m180,
    construct sourceTheory "snd" [m180] (by decide +kernel),
    construct sourceTheory "snd" [m179] (by decide +kernel),
    construct sourceTheory "snd" [m178] (by decide +kernel),
    construct sourceTheory "snd" [m177] (by decide +kernel),
    construct sourceTheory "pair" [m154, m172] (by decide +kernel),
    construct sourceTheory "pair" [m150, m181] (by decide +kernel),
    construct sourceTheory "pair" [m178, m182] (by decide +kernel),
    construct sourceTheory "pair" [m2, m183] (by decide +kernel),
    construct sourceTheory "pair" [m61, m184] (by decide +kernel),
    send sourceTheory m185,
    -- Child_Accept
    GroundBindings.protocolStep sourceTheory 21 (by decide) {
        fresh := [("zskC", 17)],
        messages := [("att1", m150), ("att2", m154), ("epoch", m32), ("hnds", m168), ("lcfm_sig", m171), ("logged_htbs", m141), ("pkCA", m53), ("pkL1", m55), ("pkL2", m57), ("rcert_sig", m176), ("sdr_sig", m72), ("zone", m43), ("zpkC", m60)],
        publicNames := [("C", "$C.1"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_ChildKeyRegistered {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ChildKeyRegistered" xs q) :
    (q = 33 ∧ xs = [cls m32.term, cls m43.term, cls m4.term, cls m73.term, cls m45.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(33, [m32.term, m43.term, m4.term, m73.term, m45.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ChildZoneDelegated {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ChildZoneDelegated" xs q) :
    (q = 198 ∧ xs = [cls m32.term, cls m43.term, cls m4.term, cls m2.term, cls m59.term, cls m61.term, cls m62.term, cls m63.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(198, [m32.term, m43.term, m4.term, m2.term, m59.term, m61.term, m62.term, m63.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Compromised {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Compromised" xs q) :
    (q = 19 ∧ xs = [cls m4.term]) ∨
    (q = 29 ∧ xs = [cls m4.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(19, [m4.term]), (29, [m4.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_Eq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Eq" xs q) :
    (q = 70 ∧ xs = [cls m186.term, cls m187.term]) ∨
    (q = 121 ∧ xs = [cls m188.term, cls m187.term]) ∨
    (q = 121 ∧ xs = [cls m189.term, cls m187.term]) ∨
    (q = 123 ∧ xs = [cls m190.term, cls m187.term]) ∨
    (q = 123 ∧ xs = [cls m191.term, cls m187.term]) ∨
    (q = 123 ∧ xs = [cls m22.term, cls m22.term]) ∨
    (q = 149 ∧ xs = [cls m192.term, cls m187.term]) ∨
    (q = 149 ∧ xs = [cls m188.term, cls m187.term]) ∨
    (q = 149 ∧ xs = [cls m189.term, cls m187.term]) ∨
    (q = 149 ∧ xs = [cls m22.term, cls m22.term]) ∨
    (q = 157 ∧ xs = [cls m193.term, cls m187.term]) ∨
    (q = 157 ∧ xs = [cls m194.term, cls m187.term]) ∨
    (q = 174 ∧ xs = [cls m195.term, cls m187.term]) ∨
    (q = 174 ∧ xs = [cls m193.term, cls m187.term]) ∨
    (q = 174 ∧ xs = [cls m194.term, cls m187.term]) ∨
    (q = 175 ∧ xs = [cls m195.term, cls m187.term]) ∨
    (q = 175 ∧ xs = [cls m193.term, cls m187.term]) ∨
    (q = 175 ∧ xs = [cls m194.term, cls m187.term]) ∨
    (q = 185 ∧ xs = [cls m196.term, cls m187.term]) ∨
    (q = 185 ∧ xs = [cls m168.term, cls m168.term]) ∨
    (q = 198 ∧ xs = [cls m197.term, cls m187.term]) ∨
    (q = 198 ∧ xs = [cls m193.term, cls m187.term]) ∨
    (q = 198 ∧ xs = [cls m194.term, cls m187.term]) ∨
    (q = 198 ∧ xs = [cls m196.term, cls m187.term]) ∨
    (q = 198 ∧ xs = [cls m168.term, cls m168.term]) ∨
    (q = 198 ∧ xs = [cls m141.term, cls m141.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(70, [m186.term, m187.term]), (121, [m188.term, m187.term]), (121, [m189.term, m187.term]), (123, [m190.term, m187.term]), (123, [m191.term, m187.term]), (123, [m22.term, m22.term]), (149, [m192.term, m187.term]), (149, [m188.term, m187.term]), (149, [m189.term, m187.term]), (149, [m22.term, m22.term]), (157, [m193.term, m187.term]), (157, [m194.term, m187.term]), (174, [m195.term, m187.term]), (174, [m193.term, m187.term]), (174, [m194.term, m187.term]), (175, [m195.term, m187.term]), (175, [m193.term, m187.term]), (175, [m194.term, m187.term]), (185, [m196.term, m187.term]), (185, [m168.term, m168.term]), (198, [m197.term, m187.term]), (198, [m193.term, m187.term]), (198, [m194.term, m187.term]), (198, [m196.term, m187.term]), (198, [m168.term, m168.term]), (198, [m141.term, m141.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))))))))))))))))))))))

private theorem possibilities_IsType {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "IsType" xs q) :
    (q = 16 ∧ xs = [cls m198.term, cls m2.term]) ∨
    (q = 25 ∧ xs = [cls m198.term, cls m4.term]) ∨
    (q = 25 ∧ xs = [cls m199.term, cls m17.term]) ∨
    (q = 25 ∧ xs = [cls m200.term, cls m34.term]) ∨
    (q = 25 ∧ xs = [cls m200.term, cls m35.term]) ∨
    (q = 27 ∧ xs = [cls m200.term, cls m62.term]) ∨
    (q = 28 ∧ xs = [cls m200.term, cls m63.term]) ∨
    (q = 31 ∧ xs = [cls m198.term, cls m73.term]) ∨
    (q = 40 ∧ xs = [cls m199.term, cls m74.term]) ∨
    (q = 40 ∧ xs = [cls m200.term, cls m75.term]) ∨
    (q = 40 ∧ xs = [cls m200.term, cls m76.term]) ∨
    (q = 44 ∧ xs = [cls m199.term, cls m61.term]) ∨
    (q = 45 ∧ xs = [cls m199.term, cls m61.term]) ∨
    (q = 45 ∧ xs = [cls m200.term, cls m62.term]) ∨
    (q = 45 ∧ xs = [cls m200.term, cls m63.term]) ∨
    (q = 70 ∧ xs = [cls m199.term, cls m74.term]) ∨
    (q = 70 ∧ xs = [cls m200.term, cls m75.term]) ∨
    (q = 70 ∧ xs = [cls m200.term, cls m76.term]) ∨
    (q = 121 ∧ xs = [cls m198.term, cls m2.term]) ∨
    (q = 121 ∧ xs = [cls m198.term, cls m4.term]) ∨
    (q = 121 ∧ xs = [cls m199.term, cls m61.term]) ∨
    (q = 121 ∧ xs = [cls m200.term, cls m62.term]) ∨
    (q = 121 ∧ xs = [cls m200.term, cls m63.term]) ∨
    (q = 122 ∧ xs = [cls m200.term, cls m62.term]) ∨
    (q = 122 ∧ xs = [cls m200.term, cls m63.term]) ∨
    (q = 149 ∧ xs = [cls m198.term, cls m2.term]) ∨
    (q = 149 ∧ xs = [cls m198.term, cls m4.term]) ∨
    (q = 149 ∧ xs = [cls m199.term, cls m61.term]) ∨
    (q = 149 ∧ xs = [cls m200.term, cls m62.term]) ∨
    (q = 149 ∧ xs = [cls m200.term, cls m63.term]) ∨
    (q = 174 ∧ xs = [cls m199.term, cls m61.term]) ∨
    (q = 174 ∧ xs = [cls m200.term, cls m62.term]) ∨
    (q = 174 ∧ xs = [cls m200.term, cls m63.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(16, [m198.term, m2.term]), (25, [m198.term, m4.term]), (25, [m199.term, m17.term]), (25, [m200.term, m34.term]), (25, [m200.term, m35.term]), (27, [m200.term, m62.term]), (28, [m200.term, m63.term]), (31, [m198.term, m73.term]), (40, [m199.term, m74.term]), (40, [m200.term, m75.term]), (40, [m200.term, m76.term]), (44, [m199.term, m61.term]), (45, [m199.term, m61.term]), (45, [m200.term, m62.term]), (45, [m200.term, m63.term]), (70, [m199.term, m74.term]), (70, [m200.term, m75.term]), (70, [m200.term, m76.term]), (121, [m198.term, m2.term]), (121, [m198.term, m4.term]), (121, [m199.term, m61.term]), (121, [m200.term, m62.term]), (121, [m200.term, m63.term]), (122, [m200.term, m62.term]), (122, [m200.term, m63.term]), (149, [m198.term, m2.term]), (149, [m198.term, m4.term]), (149, [m199.term, m61.term]), (149, [m200.term, m62.term]), (149, [m200.term, m63.term]), (174, [m199.term, m61.term]), (174, [m200.term, m62.term]), (174, [m200.term, m63.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))))))))))))))))))))))))))))))

private theorem possibilities_KeyGen {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "KeyGen" xs q) :
    (q = 10 ∧ xs = [cls m17.term, cls m38.term]) ∨
    (q = 12 ∧ xs = [cls m62.term, cls m54.term]) ∨
    (q = 14 ∧ xs = [cls m63.term, cls m56.term]) ∨
    (q = 16 ∧ xs = [cls m2.term, cls m59.term]) ∨
    (q = 18 ∧ xs = [cls m4.term, cls m201.term]) ∨
    (q = 21 ∧ xs = [cls m34.term, cls m7.term]) ∨
    (q = 23 ∧ xs = [cls m35.term, cls m9.term]) ∨
    (q = 31 ∧ xs = [cls m73.term, cls m44.term]) ∨
    (q = 35 ∧ xs = [cls m74.term, cls m46.term]) ∨
    (q = 37 ∧ xs = [cls m75.term, cls m48.term]) ∨
    (q = 39 ∧ xs = [cls m76.term, cls m50.term]) ∨
    (q = 43 ∧ xs = [cls m61.term, cls m52.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(10, [m17.term, m38.term]), (12, [m62.term, m54.term]), (14, [m63.term, m56.term]), (16, [m2.term, m59.term]), (18, [m4.term, m201.term]), (21, [m34.term, m7.term]), (23, [m35.term, m9.term]), (31, [m73.term, m44.term]), (35, [m74.term, m46.term]), (37, [m75.term, m48.term]), (39, [m76.term, m50.term]), (43, [m61.term, m52.term])] at hr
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

private theorem possibilities_NotEq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "NotEq" xs q) :
    (q = 25 ∧ xs = [cls m17.term, cls m34.term]) ∨
    (q = 25 ∧ xs = [cls m17.term, cls m35.term]) ∨
    (q = 25 ∧ xs = [cls m34.term, cls m35.term]) ∨
    (q = 40 ∧ xs = [cls m74.term, cls m75.term]) ∨
    (q = 40 ∧ xs = [cls m74.term, cls m76.term]) ∨
    (q = 40 ∧ xs = [cls m75.term, cls m76.term]) ∨
    (q = 45 ∧ xs = [cls m61.term, cls m62.term]) ∨
    (q = 45 ∧ xs = [cls m61.term, cls m63.term]) ∨
    (q = 45 ∧ xs = [cls m62.term, cls m63.term]) ∨
    (q = 70 ∧ xs = [cls m74.term, cls m75.term]) ∨
    (q = 70 ∧ xs = [cls m74.term, cls m76.term]) ∨
    (q = 70 ∧ xs = [cls m75.term, cls m76.term]) ∨
    (q = 121 ∧ xs = [cls m61.term, cls m62.term]) ∨
    (q = 121 ∧ xs = [cls m61.term, cls m63.term]) ∨
    (q = 121 ∧ xs = [cls m62.term, cls m63.term]) ∨
    (q = 122 ∧ xs = [cls m62.term, cls m63.term]) ∨
    (q = 123 ∧ xs = [cls m25.term, cls m43.term]) ∨
    (q = 123 ∧ xs = [cls m25.term, cls m43.term]) ∨
    (q = 149 ∧ xs = [cls m61.term, cls m62.term]) ∨
    (q = 149 ∧ xs = [cls m61.term, cls m63.term]) ∨
    (q = 149 ∧ xs = [cls m62.term, cls m63.term]) ∨
    (q = 149 ∧ xs = [cls m25.term, cls m43.term]) ∨
    (q = 149 ∧ xs = [cls m25.term, cls m43.term]) ∨
    (q = 174 ∧ xs = [cls m61.term, cls m62.term]) ∨
    (q = 174 ∧ xs = [cls m61.term, cls m63.term]) ∨
    (q = 174 ∧ xs = [cls m62.term, cls m63.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(25, [m17.term, m34.term]), (25, [m17.term, m35.term]), (25, [m34.term, m35.term]), (40, [m74.term, m75.term]), (40, [m74.term, m76.term]), (40, [m75.term, m76.term]), (45, [m61.term, m62.term]), (45, [m61.term, m63.term]), (45, [m62.term, m63.term]), (70, [m74.term, m75.term]), (70, [m74.term, m76.term]), (70, [m75.term, m76.term]), (121, [m61.term, m62.term]), (121, [m61.term, m63.term]), (121, [m62.term, m63.term]), (122, [m62.term, m63.term]), (123, [m25.term, m43.term]), (123, [m25.term, m43.term]), (149, [m61.term, m62.term]), (149, [m61.term, m63.term]), (149, [m62.term, m63.term]), (149, [m25.term, m43.term]), (149, [m25.term, m43.term]), (174, [m61.term, m62.term]), (174, [m61.term, m63.term]), (174, [m62.term, m63.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))))))))))))))))))))))

private theorem possibilities_OnlyOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyOnce" xs q) :
    (q = 16 ∧ xs = [cls m203.term]) ∨
    (q = 25 ∧ xs = [cls m204.term]) ∨
    (q = 26 ∧ xs = [cls m205.term]) ∨
    (q = 27 ∧ xs = [cls m207.term]) ∨
    (q = 28 ∧ xs = [cls m208.term]) ∨
    (q = 31 ∧ xs = [cls m209.term]) ∨
    (q = 33 ∧ xs = [cls m211.term]) ∨
    (q = 44 ∧ xs = [cls m213.term]) ∨
    (q = 121 ∧ xs = [cls m215.term]) ∨
    (q = 122 ∧ xs = [cls m218.term]) ∨
    (q = 123 ∧ xs = [cls m220.term]) ∨
    (q = 149 ∧ xs = [cls m222.term]) ∨
    (q = 157 ∧ xs = [cls m224.term]) ∨
    (q = 174 ∧ xs = [cls m225.term]) ∨
    (q = 175 ∧ xs = [cls m227.term]) ∨
    (q = 185 ∧ xs = [cls m229.term]) ∨
    (q = 198 ∧ xs = [cls m231.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(16, [m203.term]), (25, [m204.term]), (26, [m205.term]), (27, [m207.term]), (28, [m208.term]), (31, [m209.term]), (33, [m211.term]), (44, [m213.term]), (121, [m215.term]), (122, [m218.term]), (123, [m220.term]), (149, [m222.term]), (157, [m224.term]), (174, [m225.term]), (175, [m227.term]), (185, [m229.term]), (198, [m231.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))))))))))))))

private theorem rowsA_Compromised {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Compromised" [a0] q) :
    (q = 19 ∧ a0 = cls m4.term) ∨
    (q = 29 ∧ a0 = cls m4.term) := by
  rcases possibilities_Compromised h with ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; exact Or.inl ⟨hq, e0⟩
  · injection hx with e0 hx; exact Or.inr (⟨hq, e0⟩)

private theorem rowsA_Eq {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Eq" [a0, a1] q) :
    (q = 70 ∧ a0 = cls m186.term ∧ a1 = cls m187.term) ∨
    (q = 121 ∧ a0 = cls m188.term ∧ a1 = cls m187.term) ∨
    (q = 121 ∧ a0 = cls m189.term ∧ a1 = cls m187.term) ∨
    (q = 123 ∧ a0 = cls m190.term ∧ a1 = cls m187.term) ∨
    (q = 123 ∧ a0 = cls m191.term ∧ a1 = cls m187.term) ∨
    (q = 123 ∧ a0 = cls m22.term ∧ a1 = cls m22.term) ∨
    (q = 149 ∧ a0 = cls m192.term ∧ a1 = cls m187.term) ∨
    (q = 149 ∧ a0 = cls m188.term ∧ a1 = cls m187.term) ∨
    (q = 149 ∧ a0 = cls m189.term ∧ a1 = cls m187.term) ∨
    (q = 149 ∧ a0 = cls m22.term ∧ a1 = cls m22.term) ∨
    (q = 157 ∧ a0 = cls m193.term ∧ a1 = cls m187.term) ∨
    (q = 157 ∧ a0 = cls m194.term ∧ a1 = cls m187.term) ∨
    (q = 174 ∧ a0 = cls m195.term ∧ a1 = cls m187.term) ∨
    (q = 174 ∧ a0 = cls m193.term ∧ a1 = cls m187.term) ∨
    (q = 174 ∧ a0 = cls m194.term ∧ a1 = cls m187.term) ∨
    (q = 175 ∧ a0 = cls m195.term ∧ a1 = cls m187.term) ∨
    (q = 175 ∧ a0 = cls m193.term ∧ a1 = cls m187.term) ∨
    (q = 175 ∧ a0 = cls m194.term ∧ a1 = cls m187.term) ∨
    (q = 185 ∧ a0 = cls m196.term ∧ a1 = cls m187.term) ∨
    (q = 185 ∧ a0 = cls m168.term ∧ a1 = cls m168.term) ∨
    (q = 198 ∧ a0 = cls m197.term ∧ a1 = cls m187.term) ∨
    (q = 198 ∧ a0 = cls m193.term ∧ a1 = cls m187.term) ∨
    (q = 198 ∧ a0 = cls m194.term ∧ a1 = cls m187.term) ∨
    (q = 198 ∧ a0 = cls m196.term ∧ a1 = cls m187.term) ∨
    (q = 198 ∧ a0 = cls m168.term ∧ a1 = cls m168.term) ∨
    (q = 198 ∧ a0 = cls m141.term ∧ a1 = cls m141.term) := by
  rcases possibilities_Eq h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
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
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0, e1⟩)))))))))))))))))))))))))

private theorem rowsA_IsType {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "IsType" [a0, a1] q) :
    (q = 16 ∧ a0 = cls m198.term ∧ a1 = cls m2.term) ∨
    (q = 25 ∧ a0 = cls m198.term ∧ a1 = cls m4.term) ∨
    (q = 25 ∧ a0 = cls m199.term ∧ a1 = cls m17.term) ∨
    (q = 25 ∧ a0 = cls m200.term ∧ a1 = cls m34.term) ∨
    (q = 25 ∧ a0 = cls m200.term ∧ a1 = cls m35.term) ∨
    (q = 27 ∧ a0 = cls m200.term ∧ a1 = cls m62.term) ∨
    (q = 28 ∧ a0 = cls m200.term ∧ a1 = cls m63.term) ∨
    (q = 31 ∧ a0 = cls m198.term ∧ a1 = cls m73.term) ∨
    (q = 40 ∧ a0 = cls m199.term ∧ a1 = cls m74.term) ∨
    (q = 40 ∧ a0 = cls m200.term ∧ a1 = cls m75.term) ∨
    (q = 40 ∧ a0 = cls m200.term ∧ a1 = cls m76.term) ∨
    (q = 44 ∧ a0 = cls m199.term ∧ a1 = cls m61.term) ∨
    (q = 45 ∧ a0 = cls m199.term ∧ a1 = cls m61.term) ∨
    (q = 45 ∧ a0 = cls m200.term ∧ a1 = cls m62.term) ∨
    (q = 45 ∧ a0 = cls m200.term ∧ a1 = cls m63.term) ∨
    (q = 70 ∧ a0 = cls m199.term ∧ a1 = cls m74.term) ∨
    (q = 70 ∧ a0 = cls m200.term ∧ a1 = cls m75.term) ∨
    (q = 70 ∧ a0 = cls m200.term ∧ a1 = cls m76.term) ∨
    (q = 121 ∧ a0 = cls m198.term ∧ a1 = cls m2.term) ∨
    (q = 121 ∧ a0 = cls m198.term ∧ a1 = cls m4.term) ∨
    (q = 121 ∧ a0 = cls m199.term ∧ a1 = cls m61.term) ∨
    (q = 121 ∧ a0 = cls m200.term ∧ a1 = cls m62.term) ∨
    (q = 121 ∧ a0 = cls m200.term ∧ a1 = cls m63.term) ∨
    (q = 122 ∧ a0 = cls m200.term ∧ a1 = cls m62.term) ∨
    (q = 122 ∧ a0 = cls m200.term ∧ a1 = cls m63.term) ∨
    (q = 149 ∧ a0 = cls m198.term ∧ a1 = cls m2.term) ∨
    (q = 149 ∧ a0 = cls m198.term ∧ a1 = cls m4.term) ∨
    (q = 149 ∧ a0 = cls m199.term ∧ a1 = cls m61.term) ∨
    (q = 149 ∧ a0 = cls m200.term ∧ a1 = cls m62.term) ∨
    (q = 149 ∧ a0 = cls m200.term ∧ a1 = cls m63.term) ∨
    (q = 174 ∧ a0 = cls m199.term ∧ a1 = cls m61.term) ∨
    (q = 174 ∧ a0 = cls m200.term ∧ a1 = cls m62.term) ∨
    (q = 174 ∧ a0 = cls m200.term ∧ a1 = cls m63.term) := by
  rcases possibilities_IsType h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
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
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))))))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))))))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))))))))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))))))))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))))))))))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))))))))))))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0, e1⟩))))))))))))))))))))))))))))))))

private theorem rowsA_KeyGen {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "KeyGen" [a0, a1] q) :
    (q = 10 ∧ a0 = cls m17.term ∧ a1 = cls m38.term) ∨
    (q = 12 ∧ a0 = cls m62.term ∧ a1 = cls m54.term) ∨
    (q = 14 ∧ a0 = cls m63.term ∧ a1 = cls m56.term) ∨
    (q = 16 ∧ a0 = cls m2.term ∧ a1 = cls m59.term) ∨
    (q = 18 ∧ a0 = cls m4.term ∧ a1 = cls m201.term) ∨
    (q = 21 ∧ a0 = cls m34.term ∧ a1 = cls m7.term) ∨
    (q = 23 ∧ a0 = cls m35.term ∧ a1 = cls m9.term) ∨
    (q = 31 ∧ a0 = cls m73.term ∧ a1 = cls m44.term) ∨
    (q = 35 ∧ a0 = cls m74.term ∧ a1 = cls m46.term) ∨
    (q = 37 ∧ a0 = cls m75.term ∧ a1 = cls m48.term) ∨
    (q = 39 ∧ a0 = cls m76.term ∧ a1 = cls m50.term) ∨
    (q = 43 ∧ a0 = cls m61.term ∧ a1 = cls m52.term) := by
  rcases possibilities_KeyGen h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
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
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0, e1⟩)))))))))))

private theorem rowsA_NotEq {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "NotEq" [a0, a1] q) :
    (q = 25 ∧ a0 = cls m17.term ∧ a1 = cls m34.term) ∨
    (q = 25 ∧ a0 = cls m17.term ∧ a1 = cls m35.term) ∨
    (q = 25 ∧ a0 = cls m34.term ∧ a1 = cls m35.term) ∨
    (q = 40 ∧ a0 = cls m74.term ∧ a1 = cls m75.term) ∨
    (q = 40 ∧ a0 = cls m74.term ∧ a1 = cls m76.term) ∨
    (q = 40 ∧ a0 = cls m75.term ∧ a1 = cls m76.term) ∨
    (q = 45 ∧ a0 = cls m61.term ∧ a1 = cls m62.term) ∨
    (q = 45 ∧ a0 = cls m61.term ∧ a1 = cls m63.term) ∨
    (q = 45 ∧ a0 = cls m62.term ∧ a1 = cls m63.term) ∨
    (q = 70 ∧ a0 = cls m74.term ∧ a1 = cls m75.term) ∨
    (q = 70 ∧ a0 = cls m74.term ∧ a1 = cls m76.term) ∨
    (q = 70 ∧ a0 = cls m75.term ∧ a1 = cls m76.term) ∨
    (q = 121 ∧ a0 = cls m61.term ∧ a1 = cls m62.term) ∨
    (q = 121 ∧ a0 = cls m61.term ∧ a1 = cls m63.term) ∨
    (q = 121 ∧ a0 = cls m62.term ∧ a1 = cls m63.term) ∨
    (q = 122 ∧ a0 = cls m62.term ∧ a1 = cls m63.term) ∨
    (q = 123 ∧ a0 = cls m25.term ∧ a1 = cls m43.term) ∨
    (q = 123 ∧ a0 = cls m25.term ∧ a1 = cls m43.term) ∨
    (q = 149 ∧ a0 = cls m61.term ∧ a1 = cls m62.term) ∨
    (q = 149 ∧ a0 = cls m61.term ∧ a1 = cls m63.term) ∨
    (q = 149 ∧ a0 = cls m62.term ∧ a1 = cls m63.term) ∨
    (q = 149 ∧ a0 = cls m25.term ∧ a1 = cls m43.term) ∨
    (q = 149 ∧ a0 = cls m25.term ∧ a1 = cls m43.term) ∨
    (q = 174 ∧ a0 = cls m61.term ∧ a1 = cls m62.term) ∨
    (q = 174 ∧ a0 = cls m61.term ∧ a1 = cls m63.term) ∨
    (q = 174 ∧ a0 = cls m62.term ∧ a1 = cls m63.term) := by
  rcases possibilities_NotEq h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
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
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))))))))))))))))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0, e1⟩)))))))))))))))))))))))))

private theorem rowsA_OnlyOnce {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "OnlyOnce" [a0] q) :
    (q = 16 ∧ a0 = cls m203.term) ∨
    (q = 25 ∧ a0 = cls m204.term) ∨
    (q = 26 ∧ a0 = cls m205.term) ∨
    (q = 27 ∧ a0 = cls m207.term) ∨
    (q = 28 ∧ a0 = cls m208.term) ∨
    (q = 31 ∧ a0 = cls m209.term) ∨
    (q = 33 ∧ a0 = cls m211.term) ∨
    (q = 44 ∧ a0 = cls m213.term) ∨
    (q = 121 ∧ a0 = cls m215.term) ∨
    (q = 122 ∧ a0 = cls m218.term) ∨
    (q = 123 ∧ a0 = cls m220.term) ∨
    (q = 149 ∧ a0 = cls m222.term) ∨
    (q = 157 ∧ a0 = cls m224.term) ∨
    (q = 174 ∧ a0 = cls m225.term) ∨
    (q = 175 ∧ a0 = cls m227.term) ∨
    (q = 185 ∧ a0 = cls m229.term) ∨
    (q = 198 ∧ a0 = cls m231.term) := by
  rcases possibilities_OnlyOnce h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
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
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))))))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0⟩))))))))))))))))

private theorem law_Equality : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.Equality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Eq" [cls msg_x, cls msg_y] time_i) → (EqE sourceTheory.sig.equations msg_x msg_y)))))
  intro x_0 _ x_1 _ t_2
  rintro h_3
  rcases rowsA_Eq h_3 with ⟨rfl, e_4, e_5⟩ | ⟨rfl, e_6, e_7⟩ | ⟨rfl, e_8, e_9⟩ | ⟨rfl, e_10, e_11⟩ | ⟨rfl, e_12, e_13⟩ | ⟨rfl, e_14, e_15⟩ | ⟨rfl, e_16, e_17⟩ | ⟨rfl, e_18, e_19⟩ | ⟨rfl, e_20, e_21⟩ | ⟨rfl, e_22, e_23⟩ | ⟨rfl, e_24, e_25⟩ | ⟨rfl, e_26, e_27⟩ | ⟨rfl, e_28, e_29⟩ | ⟨rfl, e_30, e_31⟩ | ⟨rfl, e_32, e_33⟩ | ⟨rfl, e_34, e_35⟩ | ⟨rfl, e_36, e_37⟩ | ⟨rfl, e_38, e_39⟩ | ⟨rfl, e_40, e_41⟩ | ⟨rfl, e_42, e_43⟩ | ⟨rfl, e_44, e_45⟩ | ⟨rfl, e_46, e_47⟩ | ⟨rfl, e_48, e_49⟩ | ⟨rfl, e_50, e_51⟩ | ⟨rfl, e_52, e_53⟩ | ⟨rfl, e_54, e_55⟩
  · exact Msg.cls_eq_iff.mp ((e_4.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m186.term = rep.repr m187.term)).trans (rep.sound _)))).trans e_5.symm)
  · exact Msg.cls_eq_iff.mp ((e_6.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m188.term = rep.repr m187.term)).trans (rep.sound _)))).trans e_7.symm)
  · exact Msg.cls_eq_iff.mp ((e_8.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m189.term = rep.repr m187.term)).trans (rep.sound _)))).trans e_9.symm)
  · exact Msg.cls_eq_iff.mp ((e_10.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m190.term = rep.repr m187.term)).trans (rep.sound _)))).trans e_11.symm)
  · exact Msg.cls_eq_iff.mp ((e_12.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m191.term = rep.repr m187.term)).trans (rep.sound _)))).trans e_13.symm)
  · exact Msg.cls_eq_iff.mp (e_14.trans e_15.symm)
  · exact Msg.cls_eq_iff.mp ((e_16.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m192.term = rep.repr m187.term)).trans (rep.sound _)))).trans e_17.symm)
  · exact Msg.cls_eq_iff.mp ((e_18.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m188.term = rep.repr m187.term)).trans (rep.sound _)))).trans e_19.symm)
  · exact Msg.cls_eq_iff.mp ((e_20.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m189.term = rep.repr m187.term)).trans (rep.sound _)))).trans e_21.symm)
  · exact Msg.cls_eq_iff.mp (e_22.trans e_23.symm)
  · exact Msg.cls_eq_iff.mp ((e_24.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m193.term = rep.repr m187.term)).trans (rep.sound _)))).trans e_25.symm)
  · exact Msg.cls_eq_iff.mp ((e_26.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m194.term = rep.repr m187.term)).trans (rep.sound _)))).trans e_27.symm)
  · exact Msg.cls_eq_iff.mp ((e_28.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m195.term = rep.repr m187.term)).trans (rep.sound _)))).trans e_29.symm)
  · exact Msg.cls_eq_iff.mp ((e_30.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m193.term = rep.repr m187.term)).trans (rep.sound _)))).trans e_31.symm)
  · exact Msg.cls_eq_iff.mp ((e_32.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m194.term = rep.repr m187.term)).trans (rep.sound _)))).trans e_33.symm)
  · exact Msg.cls_eq_iff.mp ((e_34.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m195.term = rep.repr m187.term)).trans (rep.sound _)))).trans e_35.symm)
  · exact Msg.cls_eq_iff.mp ((e_36.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m193.term = rep.repr m187.term)).trans (rep.sound _)))).trans e_37.symm)
  · exact Msg.cls_eq_iff.mp ((e_38.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m194.term = rep.repr m187.term)).trans (rep.sound _)))).trans e_39.symm)
  · exact Msg.cls_eq_iff.mp ((e_40.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m196.term = rep.repr m187.term)).trans (rep.sound _)))).trans e_41.symm)
  · exact Msg.cls_eq_iff.mp (e_42.trans e_43.symm)
  · exact Msg.cls_eq_iff.mp ((e_44.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m197.term = rep.repr m187.term)).trans (rep.sound _)))).trans e_45.symm)
  · exact Msg.cls_eq_iff.mp ((e_46.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m193.term = rep.repr m187.term)).trans (rep.sound _)))).trans e_47.symm)
  · exact Msg.cls_eq_iff.mp ((e_48.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m194.term = rep.repr m187.term)).trans (rep.sound _)))).trans e_49.symm)
  · exact Msg.cls_eq_iff.mp ((e_50.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m196.term = rep.repr m187.term)).trans (rep.sound _)))).trans e_51.symm)
  · exact Msg.cls_eq_iff.mp (e_52.trans e_53.symm)
  · exact Msg.cls_eq_iff.mp (e_54.trans e_55.symm)

private theorem law_Inequality : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.Inequality.deep := by
  intro θ _
  change (¬ (∃ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x ∧ (∃ (time_i : Rat), (observed "NotEq" [cls msg_x, cls msg_x] time_i))))
  rintro ⟨x_57, _, t_58, h_59⟩
  rcases rowsA_NotEq h_59 with ⟨rfl, e_60, e_61⟩ | ⟨rfl, e_62, e_63⟩ | ⟨rfl, e_64, e_65⟩ | ⟨rfl, e_66, e_67⟩ | ⟨rfl, e_68, e_69⟩ | ⟨rfl, e_70, e_71⟩ | ⟨rfl, e_72, e_73⟩ | ⟨rfl, e_74, e_75⟩ | ⟨rfl, e_76, e_77⟩ | ⟨rfl, e_78, e_79⟩ | ⟨rfl, e_80, e_81⟩ | ⟨rfl, e_82, e_83⟩ | ⟨rfl, e_84, e_85⟩ | ⟨rfl, e_86, e_87⟩ | ⟨rfl, e_88, e_89⟩ | ⟨rfl, e_90, e_91⟩ | ⟨rfl, e_92, e_93⟩ | ⟨rfl, e_94, e_95⟩ | ⟨rfl, e_96, e_97⟩ | ⟨rfl, e_98, e_99⟩ | ⟨rfl, e_100, e_101⟩ | ⟨rfl, e_102, e_103⟩ | ⟨rfl, e_104, e_105⟩ | ⟨rfl, e_106, e_107⟩ | ⟨rfl, e_108, e_109⟩ | ⟨rfl, e_110, e_111⟩
  · exact absurd (e_60.symm.trans e_61) (distinctMessages m17.term m34.term (by decide +kernel))
  · exact absurd (e_62.symm.trans e_63) (distinctMessages m17.term m35.term (by decide +kernel))
  · exact absurd (e_64.symm.trans e_65) (distinctMessages m34.term m35.term (by decide +kernel))
  · exact absurd (e_66.symm.trans e_67) (distinctMessages m74.term m75.term (by decide +kernel))
  · exact absurd (e_68.symm.trans e_69) (distinctMessages m74.term m76.term (by decide +kernel))
  · exact absurd (e_70.symm.trans e_71) (distinctMessages m75.term m76.term (by decide +kernel))
  · exact absurd (e_72.symm.trans e_73) (distinctMessages m61.term m62.term (by decide +kernel))
  · exact absurd (e_74.symm.trans e_75) (distinctMessages m61.term m63.term (by decide +kernel))
  · exact absurd (e_76.symm.trans e_77) (distinctMessages m62.term m63.term (by decide +kernel))
  · exact absurd (e_78.symm.trans e_79) (distinctMessages m74.term m75.term (by decide +kernel))
  · exact absurd (e_80.symm.trans e_81) (distinctMessages m74.term m76.term (by decide +kernel))
  · exact absurd (e_82.symm.trans e_83) (distinctMessages m75.term m76.term (by decide +kernel))
  · exact absurd (e_84.symm.trans e_85) (distinctMessages m61.term m62.term (by decide +kernel))
  · exact absurd (e_86.symm.trans e_87) (distinctMessages m61.term m63.term (by decide +kernel))
  · exact absurd (e_88.symm.trans e_89) (distinctMessages m62.term m63.term (by decide +kernel))
  · exact absurd (e_90.symm.trans e_91) (distinctMessages m62.term m63.term (by decide +kernel))
  · exact absurd (e_92.symm.trans e_93) (distinctMessages m25.term m43.term (by decide +kernel))
  · exact absurd (e_94.symm.trans e_95) (distinctMessages m25.term m43.term (by decide +kernel))
  · exact absurd (e_96.symm.trans e_97) (distinctMessages m61.term m62.term (by decide +kernel))
  · exact absurd (e_98.symm.trans e_99) (distinctMessages m61.term m63.term (by decide +kernel))
  · exact absurd (e_100.symm.trans e_101) (distinctMessages m62.term m63.term (by decide +kernel))
  · exact absurd (e_102.symm.trans e_103) (distinctMessages m25.term m43.term (by decide +kernel))
  · exact absurd (e_104.symm.trans e_105) (distinctMessages m25.term m43.term (by decide +kernel))
  · exact absurd (e_106.symm.trans e_107) (distinctMessages m61.term m62.term (by decide +kernel))
  · exact absurd (e_108.symm.trans e_109) (distinctMessages m61.term m63.term (by decide +kernel))
  · exact absurd (e_110.symm.trans e_111) (distinctMessages m62.term m63.term (by decide +kernel))

private theorem law_OnlyOnce : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.OnlyOnce.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyOnce" [cls msg_x] time_i) ∧ (observed "OnlyOnce" [cls msg_x] time_j)) → (time_i = time_j)))))
  intro x_112 _ t_113 t_114
  rintro ⟨h_115, h_116⟩
  rcases rowsA_OnlyOnce h_115 with ⟨rfl, e_117⟩ | ⟨rfl, e_135⟩ | ⟨rfl, e_153⟩ | ⟨rfl, e_171⟩ | ⟨rfl, e_189⟩ | ⟨rfl, e_207⟩ | ⟨rfl, e_225⟩ | ⟨rfl, e_243⟩ | ⟨rfl, e_261⟩ | ⟨rfl, e_279⟩ | ⟨rfl, e_297⟩ | ⟨rfl, e_315⟩ | ⟨rfl, e_333⟩ | ⟨rfl, e_351⟩ | ⟨rfl, e_369⟩ | ⟨rfl, e_387⟩ | ⟨rfl, e_405⟩
  · rcases rowsA_OnlyOnce h_116 with ⟨rfl, e_118⟩ | ⟨rfl, e_119⟩ | ⟨rfl, e_120⟩ | ⟨rfl, e_121⟩ | ⟨rfl, e_122⟩ | ⟨rfl, e_123⟩ | ⟨rfl, e_124⟩ | ⟨rfl, e_125⟩ | ⟨rfl, e_126⟩ | ⟨rfl, e_127⟩ | ⟨rfl, e_128⟩ | ⟨rfl, e_129⟩ | ⟨rfl, e_130⟩ | ⟨rfl, e_131⟩ | ⟨rfl, e_132⟩ | ⟨rfl, e_133⟩ | ⟨rfl, e_134⟩
    · decide
    · exact absurd (e_117.symm.trans e_119) (distinctMessages m203.term m204.term (by decide +kernel))
    · exact absurd (e_117.symm.trans e_120) (distinctMessages m203.term m205.term (by decide +kernel))
    · exact absurd (e_117.symm.trans e_121) (distinctMessages m203.term m207.term (by decide +kernel))
    · exact absurd (e_117.symm.trans e_122) (distinctMessages m203.term m208.term (by decide +kernel))
    · exact absurd (e_117.symm.trans e_123) (distinctMessages m203.term m209.term (by decide +kernel))
    · exact absurd (e_117.symm.trans e_124) (distinctMessages m203.term m211.term (by decide +kernel))
    · exact absurd (e_117.symm.trans e_125) (distinctMessages m203.term m213.term (by decide +kernel))
    · exact absurd (e_117.symm.trans e_126) (distinctMessages m203.term m215.term (by decide +kernel))
    · exact absurd (e_117.symm.trans e_127) (distinctMessages m203.term m218.term (by decide +kernel))
    · exact absurd (e_117.symm.trans e_128) (distinctMessages m203.term m220.term (by decide +kernel))
    · exact absurd (e_117.symm.trans e_129) (distinctMessages m203.term m222.term (by decide +kernel))
    · exact absurd (e_117.symm.trans e_130) (distinctMessages m203.term m224.term (by decide +kernel))
    · exact absurd (e_117.symm.trans e_131) (distinctMessages m203.term m225.term (by decide +kernel))
    · exact absurd (e_117.symm.trans e_132) (distinctMessages m203.term m227.term (by decide +kernel))
    · exact absurd (e_117.symm.trans e_133) (distinctMessages m203.term m229.term (by decide +kernel))
    · exact absurd (e_117.symm.trans e_134) (distinctMessages m203.term m231.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_116 with ⟨rfl, e_136⟩ | ⟨rfl, e_137⟩ | ⟨rfl, e_138⟩ | ⟨rfl, e_139⟩ | ⟨rfl, e_140⟩ | ⟨rfl, e_141⟩ | ⟨rfl, e_142⟩ | ⟨rfl, e_143⟩ | ⟨rfl, e_144⟩ | ⟨rfl, e_145⟩ | ⟨rfl, e_146⟩ | ⟨rfl, e_147⟩ | ⟨rfl, e_148⟩ | ⟨rfl, e_149⟩ | ⟨rfl, e_150⟩ | ⟨rfl, e_151⟩ | ⟨rfl, e_152⟩
    · exact absurd (e_135.symm.trans e_136) (distinctMessages m204.term m203.term (by decide +kernel))
    · decide
    · exact absurd (e_135.symm.trans e_138) (distinctMessages m204.term m205.term (by decide +kernel))
    · exact absurd (e_135.symm.trans e_139) (distinctMessages m204.term m207.term (by decide +kernel))
    · exact absurd (e_135.symm.trans e_140) (distinctMessages m204.term m208.term (by decide +kernel))
    · exact absurd (e_135.symm.trans e_141) (distinctMessages m204.term m209.term (by decide +kernel))
    · exact absurd (e_135.symm.trans e_142) (distinctMessages m204.term m211.term (by decide +kernel))
    · exact absurd (e_135.symm.trans e_143) (distinctMessages m204.term m213.term (by decide +kernel))
    · exact absurd (e_135.symm.trans e_144) (distinctMessages m204.term m215.term (by decide +kernel))
    · exact absurd (e_135.symm.trans e_145) (distinctMessages m204.term m218.term (by decide +kernel))
    · exact absurd (e_135.symm.trans e_146) (distinctMessages m204.term m220.term (by decide +kernel))
    · exact absurd (e_135.symm.trans e_147) (distinctMessages m204.term m222.term (by decide +kernel))
    · exact absurd (e_135.symm.trans e_148) (distinctMessages m204.term m224.term (by decide +kernel))
    · exact absurd (e_135.symm.trans e_149) (distinctMessages m204.term m225.term (by decide +kernel))
    · exact absurd (e_135.symm.trans e_150) (distinctMessages m204.term m227.term (by decide +kernel))
    · exact absurd (e_135.symm.trans e_151) (distinctMessages m204.term m229.term (by decide +kernel))
    · exact absurd (e_135.symm.trans e_152) (distinctMessages m204.term m231.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_116 with ⟨rfl, e_154⟩ | ⟨rfl, e_155⟩ | ⟨rfl, e_156⟩ | ⟨rfl, e_157⟩ | ⟨rfl, e_158⟩ | ⟨rfl, e_159⟩ | ⟨rfl, e_160⟩ | ⟨rfl, e_161⟩ | ⟨rfl, e_162⟩ | ⟨rfl, e_163⟩ | ⟨rfl, e_164⟩ | ⟨rfl, e_165⟩ | ⟨rfl, e_166⟩ | ⟨rfl, e_167⟩ | ⟨rfl, e_168⟩ | ⟨rfl, e_169⟩ | ⟨rfl, e_170⟩
    · exact absurd (e_153.symm.trans e_154) (distinctMessages m205.term m203.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_155) (distinctMessages m205.term m204.term (by decide +kernel))
    · decide
    · exact absurd (e_153.symm.trans e_157) (distinctMessages m205.term m207.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_158) (distinctMessages m205.term m208.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_159) (distinctMessages m205.term m209.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_160) (distinctMessages m205.term m211.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_161) (distinctMessages m205.term m213.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_162) (distinctMessages m205.term m215.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_163) (distinctMessages m205.term m218.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_164) (distinctMessages m205.term m220.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_165) (distinctMessages m205.term m222.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_166) (distinctMessages m205.term m224.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_167) (distinctMessages m205.term m225.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_168) (distinctMessages m205.term m227.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_169) (distinctMessages m205.term m229.term (by decide +kernel))
    · exact absurd (e_153.symm.trans e_170) (distinctMessages m205.term m231.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_116 with ⟨rfl, e_172⟩ | ⟨rfl, e_173⟩ | ⟨rfl, e_174⟩ | ⟨rfl, e_175⟩ | ⟨rfl, e_176⟩ | ⟨rfl, e_177⟩ | ⟨rfl, e_178⟩ | ⟨rfl, e_179⟩ | ⟨rfl, e_180⟩ | ⟨rfl, e_181⟩ | ⟨rfl, e_182⟩ | ⟨rfl, e_183⟩ | ⟨rfl, e_184⟩ | ⟨rfl, e_185⟩ | ⟨rfl, e_186⟩ | ⟨rfl, e_187⟩ | ⟨rfl, e_188⟩
    · exact absurd (e_171.symm.trans e_172) (distinctMessages m207.term m203.term (by decide +kernel))
    · exact absurd (e_171.symm.trans e_173) (distinctMessages m207.term m204.term (by decide +kernel))
    · exact absurd (e_171.symm.trans e_174) (distinctMessages m207.term m205.term (by decide +kernel))
    · decide
    · exact absurd (e_171.symm.trans e_176) (distinctMessages m207.term m208.term (by decide +kernel))
    · exact absurd (e_171.symm.trans e_177) (distinctMessages m207.term m209.term (by decide +kernel))
    · exact absurd (e_171.symm.trans e_178) (distinctMessages m207.term m211.term (by decide +kernel))
    · exact absurd (e_171.symm.trans e_179) (distinctMessages m207.term m213.term (by decide +kernel))
    · exact absurd (e_171.symm.trans e_180) (distinctMessages m207.term m215.term (by decide +kernel))
    · exact absurd (e_171.symm.trans e_181) (distinctMessages m207.term m218.term (by decide +kernel))
    · exact absurd (e_171.symm.trans e_182) (distinctMessages m207.term m220.term (by decide +kernel))
    · exact absurd (e_171.symm.trans e_183) (distinctMessages m207.term m222.term (by decide +kernel))
    · exact absurd (e_171.symm.trans e_184) (distinctMessages m207.term m224.term (by decide +kernel))
    · exact absurd (e_171.symm.trans e_185) (distinctMessages m207.term m225.term (by decide +kernel))
    · exact absurd (e_171.symm.trans e_186) (distinctMessages m207.term m227.term (by decide +kernel))
    · exact absurd (e_171.symm.trans e_187) (distinctMessages m207.term m229.term (by decide +kernel))
    · exact absurd (e_171.symm.trans e_188) (distinctMessages m207.term m231.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_116 with ⟨rfl, e_190⟩ | ⟨rfl, e_191⟩ | ⟨rfl, e_192⟩ | ⟨rfl, e_193⟩ | ⟨rfl, e_194⟩ | ⟨rfl, e_195⟩ | ⟨rfl, e_196⟩ | ⟨rfl, e_197⟩ | ⟨rfl, e_198⟩ | ⟨rfl, e_199⟩ | ⟨rfl, e_200⟩ | ⟨rfl, e_201⟩ | ⟨rfl, e_202⟩ | ⟨rfl, e_203⟩ | ⟨rfl, e_204⟩ | ⟨rfl, e_205⟩ | ⟨rfl, e_206⟩
    · exact absurd (e_189.symm.trans e_190) (distinctMessages m208.term m203.term (by decide +kernel))
    · exact absurd (e_189.symm.trans e_191) (distinctMessages m208.term m204.term (by decide +kernel))
    · exact absurd (e_189.symm.trans e_192) (distinctMessages m208.term m205.term (by decide +kernel))
    · exact absurd (e_189.symm.trans e_193) (distinctMessages m208.term m207.term (by decide +kernel))
    · decide
    · exact absurd (e_189.symm.trans e_195) (distinctMessages m208.term m209.term (by decide +kernel))
    · exact absurd (e_189.symm.trans e_196) (distinctMessages m208.term m211.term (by decide +kernel))
    · exact absurd (e_189.symm.trans e_197) (distinctMessages m208.term m213.term (by decide +kernel))
    · exact absurd (e_189.symm.trans e_198) (distinctMessages m208.term m215.term (by decide +kernel))
    · exact absurd (e_189.symm.trans e_199) (distinctMessages m208.term m218.term (by decide +kernel))
    · exact absurd (e_189.symm.trans e_200) (distinctMessages m208.term m220.term (by decide +kernel))
    · exact absurd (e_189.symm.trans e_201) (distinctMessages m208.term m222.term (by decide +kernel))
    · exact absurd (e_189.symm.trans e_202) (distinctMessages m208.term m224.term (by decide +kernel))
    · exact absurd (e_189.symm.trans e_203) (distinctMessages m208.term m225.term (by decide +kernel))
    · exact absurd (e_189.symm.trans e_204) (distinctMessages m208.term m227.term (by decide +kernel))
    · exact absurd (e_189.symm.trans e_205) (distinctMessages m208.term m229.term (by decide +kernel))
    · exact absurd (e_189.symm.trans e_206) (distinctMessages m208.term m231.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_116 with ⟨rfl, e_208⟩ | ⟨rfl, e_209⟩ | ⟨rfl, e_210⟩ | ⟨rfl, e_211⟩ | ⟨rfl, e_212⟩ | ⟨rfl, e_213⟩ | ⟨rfl, e_214⟩ | ⟨rfl, e_215⟩ | ⟨rfl, e_216⟩ | ⟨rfl, e_217⟩ | ⟨rfl, e_218⟩ | ⟨rfl, e_219⟩ | ⟨rfl, e_220⟩ | ⟨rfl, e_221⟩ | ⟨rfl, e_222⟩ | ⟨rfl, e_223⟩ | ⟨rfl, e_224⟩
    · exact absurd (e_207.symm.trans e_208) (distinctMessages m209.term m203.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_209) (distinctMessages m209.term m204.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_210) (distinctMessages m209.term m205.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_211) (distinctMessages m209.term m207.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_212) (distinctMessages m209.term m208.term (by decide +kernel))
    · decide
    · exact absurd (e_207.symm.trans e_214) (distinctMessages m209.term m211.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_215) (distinctMessages m209.term m213.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_216) (distinctMessages m209.term m215.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_217) (distinctMessages m209.term m218.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_218) (distinctMessages m209.term m220.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_219) (distinctMessages m209.term m222.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_220) (distinctMessages m209.term m224.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_221) (distinctMessages m209.term m225.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_222) (distinctMessages m209.term m227.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_223) (distinctMessages m209.term m229.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_224) (distinctMessages m209.term m231.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_116 with ⟨rfl, e_226⟩ | ⟨rfl, e_227⟩ | ⟨rfl, e_228⟩ | ⟨rfl, e_229⟩ | ⟨rfl, e_230⟩ | ⟨rfl, e_231⟩ | ⟨rfl, e_232⟩ | ⟨rfl, e_233⟩ | ⟨rfl, e_234⟩ | ⟨rfl, e_235⟩ | ⟨rfl, e_236⟩ | ⟨rfl, e_237⟩ | ⟨rfl, e_238⟩ | ⟨rfl, e_239⟩ | ⟨rfl, e_240⟩ | ⟨rfl, e_241⟩ | ⟨rfl, e_242⟩
    · exact absurd (e_225.symm.trans e_226) (distinctMessages m211.term m203.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_227) (distinctMessages m211.term m204.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_228) (distinctMessages m211.term m205.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_229) (distinctMessages m211.term m207.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_230) (distinctMessages m211.term m208.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_231) (distinctMessages m211.term m209.term (by decide +kernel))
    · decide
    · exact absurd (e_225.symm.trans e_233) (distinctMessages m211.term m213.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_234) (distinctMessages m211.term m215.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_235) (distinctMessages m211.term m218.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_236) (distinctMessages m211.term m220.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_237) (distinctMessages m211.term m222.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_238) (distinctMessages m211.term m224.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_239) (distinctMessages m211.term m225.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_240) (distinctMessages m211.term m227.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_241) (distinctMessages m211.term m229.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_242) (distinctMessages m211.term m231.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_116 with ⟨rfl, e_244⟩ | ⟨rfl, e_245⟩ | ⟨rfl, e_246⟩ | ⟨rfl, e_247⟩ | ⟨rfl, e_248⟩ | ⟨rfl, e_249⟩ | ⟨rfl, e_250⟩ | ⟨rfl, e_251⟩ | ⟨rfl, e_252⟩ | ⟨rfl, e_253⟩ | ⟨rfl, e_254⟩ | ⟨rfl, e_255⟩ | ⟨rfl, e_256⟩ | ⟨rfl, e_257⟩ | ⟨rfl, e_258⟩ | ⟨rfl, e_259⟩ | ⟨rfl, e_260⟩
    · exact absurd (e_243.symm.trans e_244) (distinctMessages m213.term m203.term (by decide +kernel))
    · exact absurd (e_243.symm.trans e_245) (distinctMessages m213.term m204.term (by decide +kernel))
    · exact absurd (e_243.symm.trans e_246) (distinctMessages m213.term m205.term (by decide +kernel))
    · exact absurd (e_243.symm.trans e_247) (distinctMessages m213.term m207.term (by decide +kernel))
    · exact absurd (e_243.symm.trans e_248) (distinctMessages m213.term m208.term (by decide +kernel))
    · exact absurd (e_243.symm.trans e_249) (distinctMessages m213.term m209.term (by decide +kernel))
    · exact absurd (e_243.symm.trans e_250) (distinctMessages m213.term m211.term (by decide +kernel))
    · decide
    · exact absurd (e_243.symm.trans e_252) (distinctMessages m213.term m215.term (by decide +kernel))
    · exact absurd (e_243.symm.trans e_253) (distinctMessages m213.term m218.term (by decide +kernel))
    · exact absurd (e_243.symm.trans e_254) (distinctMessages m213.term m220.term (by decide +kernel))
    · exact absurd (e_243.symm.trans e_255) (distinctMessages m213.term m222.term (by decide +kernel))
    · exact absurd (e_243.symm.trans e_256) (distinctMessages m213.term m224.term (by decide +kernel))
    · exact absurd (e_243.symm.trans e_257) (distinctMessages m213.term m225.term (by decide +kernel))
    · exact absurd (e_243.symm.trans e_258) (distinctMessages m213.term m227.term (by decide +kernel))
    · exact absurd (e_243.symm.trans e_259) (distinctMessages m213.term m229.term (by decide +kernel))
    · exact absurd (e_243.symm.trans e_260) (distinctMessages m213.term m231.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_116 with ⟨rfl, e_262⟩ | ⟨rfl, e_263⟩ | ⟨rfl, e_264⟩ | ⟨rfl, e_265⟩ | ⟨rfl, e_266⟩ | ⟨rfl, e_267⟩ | ⟨rfl, e_268⟩ | ⟨rfl, e_269⟩ | ⟨rfl, e_270⟩ | ⟨rfl, e_271⟩ | ⟨rfl, e_272⟩ | ⟨rfl, e_273⟩ | ⟨rfl, e_274⟩ | ⟨rfl, e_275⟩ | ⟨rfl, e_276⟩ | ⟨rfl, e_277⟩ | ⟨rfl, e_278⟩
    · exact absurd (e_261.symm.trans e_262) (distinctMessages m215.term m203.term (by decide +kernel))
    · exact absurd (e_261.symm.trans e_263) (distinctMessages m215.term m204.term (by decide +kernel))
    · exact absurd (e_261.symm.trans e_264) (distinctMessages m215.term m205.term (by decide +kernel))
    · exact absurd (e_261.symm.trans e_265) (distinctMessages m215.term m207.term (by decide +kernel))
    · exact absurd (e_261.symm.trans e_266) (distinctMessages m215.term m208.term (by decide +kernel))
    · exact absurd (e_261.symm.trans e_267) (distinctMessages m215.term m209.term (by decide +kernel))
    · exact absurd (e_261.symm.trans e_268) (distinctMessages m215.term m211.term (by decide +kernel))
    · exact absurd (e_261.symm.trans e_269) (distinctMessages m215.term m213.term (by decide +kernel))
    · decide
    · exact absurd (e_261.symm.trans e_271) (distinctMessages m215.term m218.term (by decide +kernel))
    · exact absurd (e_261.symm.trans e_272) (distinctMessages m215.term m220.term (by decide +kernel))
    · exact absurd (e_261.symm.trans e_273) (distinctMessages m215.term m222.term (by decide +kernel))
    · exact absurd (e_261.symm.trans e_274) (distinctMessages m215.term m224.term (by decide +kernel))
    · exact absurd (e_261.symm.trans e_275) (distinctMessages m215.term m225.term (by decide +kernel))
    · exact absurd (e_261.symm.trans e_276) (distinctMessages m215.term m227.term (by decide +kernel))
    · exact absurd (e_261.symm.trans e_277) (distinctMessages m215.term m229.term (by decide +kernel))
    · exact absurd (e_261.symm.trans e_278) (distinctMessages m215.term m231.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_116 with ⟨rfl, e_280⟩ | ⟨rfl, e_281⟩ | ⟨rfl, e_282⟩ | ⟨rfl, e_283⟩ | ⟨rfl, e_284⟩ | ⟨rfl, e_285⟩ | ⟨rfl, e_286⟩ | ⟨rfl, e_287⟩ | ⟨rfl, e_288⟩ | ⟨rfl, e_289⟩ | ⟨rfl, e_290⟩ | ⟨rfl, e_291⟩ | ⟨rfl, e_292⟩ | ⟨rfl, e_293⟩ | ⟨rfl, e_294⟩ | ⟨rfl, e_295⟩ | ⟨rfl, e_296⟩
    · exact absurd (e_279.symm.trans e_280) (distinctMessages m218.term m203.term (by decide +kernel))
    · exact absurd (e_279.symm.trans e_281) (distinctMessages m218.term m204.term (by decide +kernel))
    · exact absurd (e_279.symm.trans e_282) (distinctMessages m218.term m205.term (by decide +kernel))
    · exact absurd (e_279.symm.trans e_283) (distinctMessages m218.term m207.term (by decide +kernel))
    · exact absurd (e_279.symm.trans e_284) (distinctMessages m218.term m208.term (by decide +kernel))
    · exact absurd (e_279.symm.trans e_285) (distinctMessages m218.term m209.term (by decide +kernel))
    · exact absurd (e_279.symm.trans e_286) (distinctMessages m218.term m211.term (by decide +kernel))
    · exact absurd (e_279.symm.trans e_287) (distinctMessages m218.term m213.term (by decide +kernel))
    · exact absurd (e_279.symm.trans e_288) (distinctMessages m218.term m215.term (by decide +kernel))
    · decide
    · exact absurd (e_279.symm.trans e_290) (distinctMessages m218.term m220.term (by decide +kernel))
    · exact absurd (e_279.symm.trans e_291) (distinctMessages m218.term m222.term (by decide +kernel))
    · exact absurd (e_279.symm.trans e_292) (distinctMessages m218.term m224.term (by decide +kernel))
    · exact absurd (e_279.symm.trans e_293) (distinctMessages m218.term m225.term (by decide +kernel))
    · exact absurd (e_279.symm.trans e_294) (distinctMessages m218.term m227.term (by decide +kernel))
    · exact absurd (e_279.symm.trans e_295) (distinctMessages m218.term m229.term (by decide +kernel))
    · exact absurd (e_279.symm.trans e_296) (distinctMessages m218.term m231.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_116 with ⟨rfl, e_298⟩ | ⟨rfl, e_299⟩ | ⟨rfl, e_300⟩ | ⟨rfl, e_301⟩ | ⟨rfl, e_302⟩ | ⟨rfl, e_303⟩ | ⟨rfl, e_304⟩ | ⟨rfl, e_305⟩ | ⟨rfl, e_306⟩ | ⟨rfl, e_307⟩ | ⟨rfl, e_308⟩ | ⟨rfl, e_309⟩ | ⟨rfl, e_310⟩ | ⟨rfl, e_311⟩ | ⟨rfl, e_312⟩ | ⟨rfl, e_313⟩ | ⟨rfl, e_314⟩
    · exact absurd (e_297.symm.trans e_298) (distinctMessages m220.term m203.term (by decide +kernel))
    · exact absurd (e_297.symm.trans e_299) (distinctMessages m220.term m204.term (by decide +kernel))
    · exact absurd (e_297.symm.trans e_300) (distinctMessages m220.term m205.term (by decide +kernel))
    · exact absurd (e_297.symm.trans e_301) (distinctMessages m220.term m207.term (by decide +kernel))
    · exact absurd (e_297.symm.trans e_302) (distinctMessages m220.term m208.term (by decide +kernel))
    · exact absurd (e_297.symm.trans e_303) (distinctMessages m220.term m209.term (by decide +kernel))
    · exact absurd (e_297.symm.trans e_304) (distinctMessages m220.term m211.term (by decide +kernel))
    · exact absurd (e_297.symm.trans e_305) (distinctMessages m220.term m213.term (by decide +kernel))
    · exact absurd (e_297.symm.trans e_306) (distinctMessages m220.term m215.term (by decide +kernel))
    · exact absurd (e_297.symm.trans e_307) (distinctMessages m220.term m218.term (by decide +kernel))
    · decide
    · exact absurd (e_297.symm.trans e_309) (distinctMessages m220.term m222.term (by decide +kernel))
    · exact absurd (e_297.symm.trans e_310) (distinctMessages m220.term m224.term (by decide +kernel))
    · exact absurd (e_297.symm.trans e_311) (distinctMessages m220.term m225.term (by decide +kernel))
    · exact absurd (e_297.symm.trans e_312) (distinctMessages m220.term m227.term (by decide +kernel))
    · exact absurd (e_297.symm.trans e_313) (distinctMessages m220.term m229.term (by decide +kernel))
    · exact absurd (e_297.symm.trans e_314) (distinctMessages m220.term m231.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_116 with ⟨rfl, e_316⟩ | ⟨rfl, e_317⟩ | ⟨rfl, e_318⟩ | ⟨rfl, e_319⟩ | ⟨rfl, e_320⟩ | ⟨rfl, e_321⟩ | ⟨rfl, e_322⟩ | ⟨rfl, e_323⟩ | ⟨rfl, e_324⟩ | ⟨rfl, e_325⟩ | ⟨rfl, e_326⟩ | ⟨rfl, e_327⟩ | ⟨rfl, e_328⟩ | ⟨rfl, e_329⟩ | ⟨rfl, e_330⟩ | ⟨rfl, e_331⟩ | ⟨rfl, e_332⟩
    · exact absurd (e_315.symm.trans e_316) (distinctMessages m222.term m203.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_317) (distinctMessages m222.term m204.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_318) (distinctMessages m222.term m205.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_319) (distinctMessages m222.term m207.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_320) (distinctMessages m222.term m208.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_321) (distinctMessages m222.term m209.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_322) (distinctMessages m222.term m211.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_323) (distinctMessages m222.term m213.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_324) (distinctMessages m222.term m215.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_325) (distinctMessages m222.term m218.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_326) (distinctMessages m222.term m220.term (by decide +kernel))
    · decide
    · exact absurd (e_315.symm.trans e_328) (distinctMessages m222.term m224.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_329) (distinctMessages m222.term m225.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_330) (distinctMessages m222.term m227.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_331) (distinctMessages m222.term m229.term (by decide +kernel))
    · exact absurd (e_315.symm.trans e_332) (distinctMessages m222.term m231.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_116 with ⟨rfl, e_334⟩ | ⟨rfl, e_335⟩ | ⟨rfl, e_336⟩ | ⟨rfl, e_337⟩ | ⟨rfl, e_338⟩ | ⟨rfl, e_339⟩ | ⟨rfl, e_340⟩ | ⟨rfl, e_341⟩ | ⟨rfl, e_342⟩ | ⟨rfl, e_343⟩ | ⟨rfl, e_344⟩ | ⟨rfl, e_345⟩ | ⟨rfl, e_346⟩ | ⟨rfl, e_347⟩ | ⟨rfl, e_348⟩ | ⟨rfl, e_349⟩ | ⟨rfl, e_350⟩
    · exact absurd (e_333.symm.trans e_334) (distinctMessages m224.term m203.term (by decide +kernel))
    · exact absurd (e_333.symm.trans e_335) (distinctMessages m224.term m204.term (by decide +kernel))
    · exact absurd (e_333.symm.trans e_336) (distinctMessages m224.term m205.term (by decide +kernel))
    · exact absurd (e_333.symm.trans e_337) (distinctMessages m224.term m207.term (by decide +kernel))
    · exact absurd (e_333.symm.trans e_338) (distinctMessages m224.term m208.term (by decide +kernel))
    · exact absurd (e_333.symm.trans e_339) (distinctMessages m224.term m209.term (by decide +kernel))
    · exact absurd (e_333.symm.trans e_340) (distinctMessages m224.term m211.term (by decide +kernel))
    · exact absurd (e_333.symm.trans e_341) (distinctMessages m224.term m213.term (by decide +kernel))
    · exact absurd (e_333.symm.trans e_342) (distinctMessages m224.term m215.term (by decide +kernel))
    · exact absurd (e_333.symm.trans e_343) (distinctMessages m224.term m218.term (by decide +kernel))
    · exact absurd (e_333.symm.trans e_344) (distinctMessages m224.term m220.term (by decide +kernel))
    · exact absurd (e_333.symm.trans e_345) (distinctMessages m224.term m222.term (by decide +kernel))
    · decide
    · exact absurd (e_333.symm.trans e_347) (distinctMessages m224.term m225.term (by decide +kernel))
    · exact absurd (e_333.symm.trans e_348) (distinctMessages m224.term m227.term (by decide +kernel))
    · exact absurd (e_333.symm.trans e_349) (distinctMessages m224.term m229.term (by decide +kernel))
    · exact absurd (e_333.symm.trans e_350) (distinctMessages m224.term m231.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_116 with ⟨rfl, e_352⟩ | ⟨rfl, e_353⟩ | ⟨rfl, e_354⟩ | ⟨rfl, e_355⟩ | ⟨rfl, e_356⟩ | ⟨rfl, e_357⟩ | ⟨rfl, e_358⟩ | ⟨rfl, e_359⟩ | ⟨rfl, e_360⟩ | ⟨rfl, e_361⟩ | ⟨rfl, e_362⟩ | ⟨rfl, e_363⟩ | ⟨rfl, e_364⟩ | ⟨rfl, e_365⟩ | ⟨rfl, e_366⟩ | ⟨rfl, e_367⟩ | ⟨rfl, e_368⟩
    · exact absurd (e_351.symm.trans e_352) (distinctMessages m225.term m203.term (by decide +kernel))
    · exact absurd (e_351.symm.trans e_353) (distinctMessages m225.term m204.term (by decide +kernel))
    · exact absurd (e_351.symm.trans e_354) (distinctMessages m225.term m205.term (by decide +kernel))
    · exact absurd (e_351.symm.trans e_355) (distinctMessages m225.term m207.term (by decide +kernel))
    · exact absurd (e_351.symm.trans e_356) (distinctMessages m225.term m208.term (by decide +kernel))
    · exact absurd (e_351.symm.trans e_357) (distinctMessages m225.term m209.term (by decide +kernel))
    · exact absurd (e_351.symm.trans e_358) (distinctMessages m225.term m211.term (by decide +kernel))
    · exact absurd (e_351.symm.trans e_359) (distinctMessages m225.term m213.term (by decide +kernel))
    · exact absurd (e_351.symm.trans e_360) (distinctMessages m225.term m215.term (by decide +kernel))
    · exact absurd (e_351.symm.trans e_361) (distinctMessages m225.term m218.term (by decide +kernel))
    · exact absurd (e_351.symm.trans e_362) (distinctMessages m225.term m220.term (by decide +kernel))
    · exact absurd (e_351.symm.trans e_363) (distinctMessages m225.term m222.term (by decide +kernel))
    · exact absurd (e_351.symm.trans e_364) (distinctMessages m225.term m224.term (by decide +kernel))
    · decide
    · exact absurd (e_351.symm.trans e_366) (distinctMessages m225.term m227.term (by decide +kernel))
    · exact absurd (e_351.symm.trans e_367) (distinctMessages m225.term m229.term (by decide +kernel))
    · exact absurd (e_351.symm.trans e_368) (distinctMessages m225.term m231.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_116 with ⟨rfl, e_370⟩ | ⟨rfl, e_371⟩ | ⟨rfl, e_372⟩ | ⟨rfl, e_373⟩ | ⟨rfl, e_374⟩ | ⟨rfl, e_375⟩ | ⟨rfl, e_376⟩ | ⟨rfl, e_377⟩ | ⟨rfl, e_378⟩ | ⟨rfl, e_379⟩ | ⟨rfl, e_380⟩ | ⟨rfl, e_381⟩ | ⟨rfl, e_382⟩ | ⟨rfl, e_383⟩ | ⟨rfl, e_384⟩ | ⟨rfl, e_385⟩ | ⟨rfl, e_386⟩
    · exact absurd (e_369.symm.trans e_370) (distinctMessages m227.term m203.term (by decide +kernel))
    · exact absurd (e_369.symm.trans e_371) (distinctMessages m227.term m204.term (by decide +kernel))
    · exact absurd (e_369.symm.trans e_372) (distinctMessages m227.term m205.term (by decide +kernel))
    · exact absurd (e_369.symm.trans e_373) (distinctMessages m227.term m207.term (by decide +kernel))
    · exact absurd (e_369.symm.trans e_374) (distinctMessages m227.term m208.term (by decide +kernel))
    · exact absurd (e_369.symm.trans e_375) (distinctMessages m227.term m209.term (by decide +kernel))
    · exact absurd (e_369.symm.trans e_376) (distinctMessages m227.term m211.term (by decide +kernel))
    · exact absurd (e_369.symm.trans e_377) (distinctMessages m227.term m213.term (by decide +kernel))
    · exact absurd (e_369.symm.trans e_378) (distinctMessages m227.term m215.term (by decide +kernel))
    · exact absurd (e_369.symm.trans e_379) (distinctMessages m227.term m218.term (by decide +kernel))
    · exact absurd (e_369.symm.trans e_380) (distinctMessages m227.term m220.term (by decide +kernel))
    · exact absurd (e_369.symm.trans e_381) (distinctMessages m227.term m222.term (by decide +kernel))
    · exact absurd (e_369.symm.trans e_382) (distinctMessages m227.term m224.term (by decide +kernel))
    · exact absurd (e_369.symm.trans e_383) (distinctMessages m227.term m225.term (by decide +kernel))
    · decide
    · exact absurd (e_369.symm.trans e_385) (distinctMessages m227.term m229.term (by decide +kernel))
    · exact absurd (e_369.symm.trans e_386) (distinctMessages m227.term m231.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_116 with ⟨rfl, e_388⟩ | ⟨rfl, e_389⟩ | ⟨rfl, e_390⟩ | ⟨rfl, e_391⟩ | ⟨rfl, e_392⟩ | ⟨rfl, e_393⟩ | ⟨rfl, e_394⟩ | ⟨rfl, e_395⟩ | ⟨rfl, e_396⟩ | ⟨rfl, e_397⟩ | ⟨rfl, e_398⟩ | ⟨rfl, e_399⟩ | ⟨rfl, e_400⟩ | ⟨rfl, e_401⟩ | ⟨rfl, e_402⟩ | ⟨rfl, e_403⟩ | ⟨rfl, e_404⟩
    · exact absurd (e_387.symm.trans e_388) (distinctMessages m229.term m203.term (by decide +kernel))
    · exact absurd (e_387.symm.trans e_389) (distinctMessages m229.term m204.term (by decide +kernel))
    · exact absurd (e_387.symm.trans e_390) (distinctMessages m229.term m205.term (by decide +kernel))
    · exact absurd (e_387.symm.trans e_391) (distinctMessages m229.term m207.term (by decide +kernel))
    · exact absurd (e_387.symm.trans e_392) (distinctMessages m229.term m208.term (by decide +kernel))
    · exact absurd (e_387.symm.trans e_393) (distinctMessages m229.term m209.term (by decide +kernel))
    · exact absurd (e_387.symm.trans e_394) (distinctMessages m229.term m211.term (by decide +kernel))
    · exact absurd (e_387.symm.trans e_395) (distinctMessages m229.term m213.term (by decide +kernel))
    · exact absurd (e_387.symm.trans e_396) (distinctMessages m229.term m215.term (by decide +kernel))
    · exact absurd (e_387.symm.trans e_397) (distinctMessages m229.term m218.term (by decide +kernel))
    · exact absurd (e_387.symm.trans e_398) (distinctMessages m229.term m220.term (by decide +kernel))
    · exact absurd (e_387.symm.trans e_399) (distinctMessages m229.term m222.term (by decide +kernel))
    · exact absurd (e_387.symm.trans e_400) (distinctMessages m229.term m224.term (by decide +kernel))
    · exact absurd (e_387.symm.trans e_401) (distinctMessages m229.term m225.term (by decide +kernel))
    · exact absurd (e_387.symm.trans e_402) (distinctMessages m229.term m227.term (by decide +kernel))
    · decide
    · exact absurd (e_387.symm.trans e_404) (distinctMessages m229.term m231.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_116 with ⟨rfl, e_406⟩ | ⟨rfl, e_407⟩ | ⟨rfl, e_408⟩ | ⟨rfl, e_409⟩ | ⟨rfl, e_410⟩ | ⟨rfl, e_411⟩ | ⟨rfl, e_412⟩ | ⟨rfl, e_413⟩ | ⟨rfl, e_414⟩ | ⟨rfl, e_415⟩ | ⟨rfl, e_416⟩ | ⟨rfl, e_417⟩ | ⟨rfl, e_418⟩ | ⟨rfl, e_419⟩ | ⟨rfl, e_420⟩ | ⟨rfl, e_421⟩ | ⟨rfl, e_422⟩
    · exact absurd (e_405.symm.trans e_406) (distinctMessages m231.term m203.term (by decide +kernel))
    · exact absurd (e_405.symm.trans e_407) (distinctMessages m231.term m204.term (by decide +kernel))
    · exact absurd (e_405.symm.trans e_408) (distinctMessages m231.term m205.term (by decide +kernel))
    · exact absurd (e_405.symm.trans e_409) (distinctMessages m231.term m207.term (by decide +kernel))
    · exact absurd (e_405.symm.trans e_410) (distinctMessages m231.term m208.term (by decide +kernel))
    · exact absurd (e_405.symm.trans e_411) (distinctMessages m231.term m209.term (by decide +kernel))
    · exact absurd (e_405.symm.trans e_412) (distinctMessages m231.term m211.term (by decide +kernel))
    · exact absurd (e_405.symm.trans e_413) (distinctMessages m231.term m213.term (by decide +kernel))
    · exact absurd (e_405.symm.trans e_414) (distinctMessages m231.term m215.term (by decide +kernel))
    · exact absurd (e_405.symm.trans e_415) (distinctMessages m231.term m218.term (by decide +kernel))
    · exact absurd (e_405.symm.trans e_416) (distinctMessages m231.term m220.term (by decide +kernel))
    · exact absurd (e_405.symm.trans e_417) (distinctMessages m231.term m222.term (by decide +kernel))
    · exact absurd (e_405.symm.trans e_418) (distinctMessages m231.term m224.term (by decide +kernel))
    · exact absurd (e_405.symm.trans e_419) (distinctMessages m231.term m225.term (by decide +kernel))
    · exact absurd (e_405.symm.trans e_420) (distinctMessages m231.term m227.term (by decide +kernel))
    · exact absurd (e_405.symm.trans e_421) (distinctMessages m231.term m229.term (by decide +kernel))
    · decide

private theorem law_TypesDistinct : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.TypesDistinct.deep := by
  intro θ _
  change (∀ (msg_type1 : Message), InDomain sourceTheory.sig .msg msg_type1 → (∀ (msg_type2 : Message), InDomain sourceTheory.sig .msg msg_type2 → (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "IsType" [cls msg_type1, cls msg_A] time_i) ∧ (observed "IsType" [cls msg_type2, cls msg_A] time_j)) → (EqE sourceTheory.sig.equations msg_type1 msg_type2)))))))
  intro x_423 _ x_424 _ x_425 _ t_426 t_427
  rintro ⟨h_428, h_429⟩
  rcases rowsA_IsType h_428 with ⟨rfl, e_430, e_431⟩ | ⟨rfl, e_498, e_499⟩ | ⟨rfl, e_566, e_567⟩ | ⟨rfl, e_634, e_635⟩ | ⟨rfl, e_702, e_703⟩ | ⟨rfl, e_770, e_771⟩ | ⟨rfl, e_838, e_839⟩ | ⟨rfl, e_906, e_907⟩ | ⟨rfl, e_974, e_975⟩ | ⟨rfl, e_1042, e_1043⟩ | ⟨rfl, e_1110, e_1111⟩ | ⟨rfl, e_1178, e_1179⟩ | ⟨rfl, e_1246, e_1247⟩ | ⟨rfl, e_1314, e_1315⟩ | ⟨rfl, e_1382, e_1383⟩ | ⟨rfl, e_1450, e_1451⟩ | ⟨rfl, e_1518, e_1519⟩ | ⟨rfl, e_1586, e_1587⟩ | ⟨rfl, e_1654, e_1655⟩ | ⟨rfl, e_1722, e_1723⟩ | ⟨rfl, e_1790, e_1791⟩ | ⟨rfl, e_1858, e_1859⟩ | ⟨rfl, e_1926, e_1927⟩ | ⟨rfl, e_1994, e_1995⟩ | ⟨rfl, e_2062, e_2063⟩ | ⟨rfl, e_2130, e_2131⟩ | ⟨rfl, e_2198, e_2199⟩ | ⟨rfl, e_2266, e_2267⟩ | ⟨rfl, e_2334, e_2335⟩ | ⟨rfl, e_2402, e_2403⟩ | ⟨rfl, e_2470, e_2471⟩ | ⟨rfl, e_2538, e_2539⟩ | ⟨rfl, e_2606, e_2607⟩
  · rcases rowsA_IsType h_429 with ⟨rfl, e_432, e_433⟩ | ⟨rfl, e_434, e_435⟩ | ⟨rfl, e_436, e_437⟩ | ⟨rfl, e_438, e_439⟩ | ⟨rfl, e_440, e_441⟩ | ⟨rfl, e_442, e_443⟩ | ⟨rfl, e_444, e_445⟩ | ⟨rfl, e_446, e_447⟩ | ⟨rfl, e_448, e_449⟩ | ⟨rfl, e_450, e_451⟩ | ⟨rfl, e_452, e_453⟩ | ⟨rfl, e_454, e_455⟩ | ⟨rfl, e_456, e_457⟩ | ⟨rfl, e_458, e_459⟩ | ⟨rfl, e_460, e_461⟩ | ⟨rfl, e_462, e_463⟩ | ⟨rfl, e_464, e_465⟩ | ⟨rfl, e_466, e_467⟩ | ⟨rfl, e_468, e_469⟩ | ⟨rfl, e_470, e_471⟩ | ⟨rfl, e_472, e_473⟩ | ⟨rfl, e_474, e_475⟩ | ⟨rfl, e_476, e_477⟩ | ⟨rfl, e_478, e_479⟩ | ⟨rfl, e_480, e_481⟩ | ⟨rfl, e_482, e_483⟩ | ⟨rfl, e_484, e_485⟩ | ⟨rfl, e_486, e_487⟩ | ⟨rfl, e_488, e_489⟩ | ⟨rfl, e_490, e_491⟩ | ⟨rfl, e_492, e_493⟩ | ⟨rfl, e_494, e_495⟩ | ⟨rfl, e_496, e_497⟩
    · exact Msg.cls_eq_iff.mp (e_430.trans e_432.symm)
    · exact absurd (e_431.symm.trans e_435) (distinctMessages m2.term m4.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_437) (distinctMessages m2.term m17.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_439) (distinctMessages m2.term m34.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_441) (distinctMessages m2.term m35.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_443) (distinctMessages m2.term m62.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_445) (distinctMessages m2.term m63.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_447) (distinctMessages m2.term m73.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_449) (distinctMessages m2.term m74.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_451) (distinctMessages m2.term m75.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_453) (distinctMessages m2.term m76.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_455) (distinctMessages m2.term m61.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_457) (distinctMessages m2.term m61.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_459) (distinctMessages m2.term m62.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_461) (distinctMessages m2.term m63.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_463) (distinctMessages m2.term m74.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_465) (distinctMessages m2.term m75.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_467) (distinctMessages m2.term m76.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_430.trans e_468.symm)
    · exact absurd (e_431.symm.trans e_471) (distinctMessages m2.term m4.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_473) (distinctMessages m2.term m61.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_475) (distinctMessages m2.term m62.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_477) (distinctMessages m2.term m63.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_479) (distinctMessages m2.term m62.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_481) (distinctMessages m2.term m63.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_430.trans e_482.symm)
    · exact absurd (e_431.symm.trans e_485) (distinctMessages m2.term m4.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_487) (distinctMessages m2.term m61.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_489) (distinctMessages m2.term m62.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_491) (distinctMessages m2.term m63.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_493) (distinctMessages m2.term m61.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_495) (distinctMessages m2.term m62.term (by decide +kernel))
    · exact absurd (e_431.symm.trans e_497) (distinctMessages m2.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_500, e_501⟩ | ⟨rfl, e_502, e_503⟩ | ⟨rfl, e_504, e_505⟩ | ⟨rfl, e_506, e_507⟩ | ⟨rfl, e_508, e_509⟩ | ⟨rfl, e_510, e_511⟩ | ⟨rfl, e_512, e_513⟩ | ⟨rfl, e_514, e_515⟩ | ⟨rfl, e_516, e_517⟩ | ⟨rfl, e_518, e_519⟩ | ⟨rfl, e_520, e_521⟩ | ⟨rfl, e_522, e_523⟩ | ⟨rfl, e_524, e_525⟩ | ⟨rfl, e_526, e_527⟩ | ⟨rfl, e_528, e_529⟩ | ⟨rfl, e_530, e_531⟩ | ⟨rfl, e_532, e_533⟩ | ⟨rfl, e_534, e_535⟩ | ⟨rfl, e_536, e_537⟩ | ⟨rfl, e_538, e_539⟩ | ⟨rfl, e_540, e_541⟩ | ⟨rfl, e_542, e_543⟩ | ⟨rfl, e_544, e_545⟩ | ⟨rfl, e_546, e_547⟩ | ⟨rfl, e_548, e_549⟩ | ⟨rfl, e_550, e_551⟩ | ⟨rfl, e_552, e_553⟩ | ⟨rfl, e_554, e_555⟩ | ⟨rfl, e_556, e_557⟩ | ⟨rfl, e_558, e_559⟩ | ⟨rfl, e_560, e_561⟩ | ⟨rfl, e_562, e_563⟩ | ⟨rfl, e_564, e_565⟩
    · exact absurd (e_499.symm.trans e_501) (distinctMessages m4.term m2.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_498.trans e_502.symm)
    · exact absurd (e_499.symm.trans e_505) (distinctMessages m4.term m17.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_507) (distinctMessages m4.term m34.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_509) (distinctMessages m4.term m35.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_511) (distinctMessages m4.term m62.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_513) (distinctMessages m4.term m63.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_515) (distinctMessages m4.term m73.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_517) (distinctMessages m4.term m74.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_519) (distinctMessages m4.term m75.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_521) (distinctMessages m4.term m76.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_523) (distinctMessages m4.term m61.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_525) (distinctMessages m4.term m61.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_527) (distinctMessages m4.term m62.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_529) (distinctMessages m4.term m63.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_531) (distinctMessages m4.term m74.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_533) (distinctMessages m4.term m75.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_535) (distinctMessages m4.term m76.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_537) (distinctMessages m4.term m2.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_498.trans e_538.symm)
    · exact absurd (e_499.symm.trans e_541) (distinctMessages m4.term m61.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_543) (distinctMessages m4.term m62.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_545) (distinctMessages m4.term m63.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_547) (distinctMessages m4.term m62.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_549) (distinctMessages m4.term m63.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_551) (distinctMessages m4.term m2.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_498.trans e_552.symm)
    · exact absurd (e_499.symm.trans e_555) (distinctMessages m4.term m61.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_557) (distinctMessages m4.term m62.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_559) (distinctMessages m4.term m63.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_561) (distinctMessages m4.term m61.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_563) (distinctMessages m4.term m62.term (by decide +kernel))
    · exact absurd (e_499.symm.trans e_565) (distinctMessages m4.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_568, e_569⟩ | ⟨rfl, e_570, e_571⟩ | ⟨rfl, e_572, e_573⟩ | ⟨rfl, e_574, e_575⟩ | ⟨rfl, e_576, e_577⟩ | ⟨rfl, e_578, e_579⟩ | ⟨rfl, e_580, e_581⟩ | ⟨rfl, e_582, e_583⟩ | ⟨rfl, e_584, e_585⟩ | ⟨rfl, e_586, e_587⟩ | ⟨rfl, e_588, e_589⟩ | ⟨rfl, e_590, e_591⟩ | ⟨rfl, e_592, e_593⟩ | ⟨rfl, e_594, e_595⟩ | ⟨rfl, e_596, e_597⟩ | ⟨rfl, e_598, e_599⟩ | ⟨rfl, e_600, e_601⟩ | ⟨rfl, e_602, e_603⟩ | ⟨rfl, e_604, e_605⟩ | ⟨rfl, e_606, e_607⟩ | ⟨rfl, e_608, e_609⟩ | ⟨rfl, e_610, e_611⟩ | ⟨rfl, e_612, e_613⟩ | ⟨rfl, e_614, e_615⟩ | ⟨rfl, e_616, e_617⟩ | ⟨rfl, e_618, e_619⟩ | ⟨rfl, e_620, e_621⟩ | ⟨rfl, e_622, e_623⟩ | ⟨rfl, e_624, e_625⟩ | ⟨rfl, e_626, e_627⟩ | ⟨rfl, e_628, e_629⟩ | ⟨rfl, e_630, e_631⟩ | ⟨rfl, e_632, e_633⟩
    · exact absurd (e_567.symm.trans e_569) (distinctMessages m17.term m2.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_571) (distinctMessages m17.term m4.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_566.trans e_572.symm)
    · exact absurd (e_567.symm.trans e_575) (distinctMessages m17.term m34.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_577) (distinctMessages m17.term m35.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_579) (distinctMessages m17.term m62.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_581) (distinctMessages m17.term m63.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_583) (distinctMessages m17.term m73.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_585) (distinctMessages m17.term m74.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_587) (distinctMessages m17.term m75.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_589) (distinctMessages m17.term m76.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_591) (distinctMessages m17.term m61.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_593) (distinctMessages m17.term m61.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_595) (distinctMessages m17.term m62.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_597) (distinctMessages m17.term m63.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_599) (distinctMessages m17.term m74.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_601) (distinctMessages m17.term m75.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_603) (distinctMessages m17.term m76.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_605) (distinctMessages m17.term m2.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_607) (distinctMessages m17.term m4.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_609) (distinctMessages m17.term m61.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_611) (distinctMessages m17.term m62.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_613) (distinctMessages m17.term m63.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_615) (distinctMessages m17.term m62.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_617) (distinctMessages m17.term m63.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_619) (distinctMessages m17.term m2.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_621) (distinctMessages m17.term m4.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_623) (distinctMessages m17.term m61.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_625) (distinctMessages m17.term m62.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_627) (distinctMessages m17.term m63.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_629) (distinctMessages m17.term m61.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_631) (distinctMessages m17.term m62.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_633) (distinctMessages m17.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_636, e_637⟩ | ⟨rfl, e_638, e_639⟩ | ⟨rfl, e_640, e_641⟩ | ⟨rfl, e_642, e_643⟩ | ⟨rfl, e_644, e_645⟩ | ⟨rfl, e_646, e_647⟩ | ⟨rfl, e_648, e_649⟩ | ⟨rfl, e_650, e_651⟩ | ⟨rfl, e_652, e_653⟩ | ⟨rfl, e_654, e_655⟩ | ⟨rfl, e_656, e_657⟩ | ⟨rfl, e_658, e_659⟩ | ⟨rfl, e_660, e_661⟩ | ⟨rfl, e_662, e_663⟩ | ⟨rfl, e_664, e_665⟩ | ⟨rfl, e_666, e_667⟩ | ⟨rfl, e_668, e_669⟩ | ⟨rfl, e_670, e_671⟩ | ⟨rfl, e_672, e_673⟩ | ⟨rfl, e_674, e_675⟩ | ⟨rfl, e_676, e_677⟩ | ⟨rfl, e_678, e_679⟩ | ⟨rfl, e_680, e_681⟩ | ⟨rfl, e_682, e_683⟩ | ⟨rfl, e_684, e_685⟩ | ⟨rfl, e_686, e_687⟩ | ⟨rfl, e_688, e_689⟩ | ⟨rfl, e_690, e_691⟩ | ⟨rfl, e_692, e_693⟩ | ⟨rfl, e_694, e_695⟩ | ⟨rfl, e_696, e_697⟩ | ⟨rfl, e_698, e_699⟩ | ⟨rfl, e_700, e_701⟩
    · exact absurd (e_635.symm.trans e_637) (distinctMessages m34.term m2.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_639) (distinctMessages m34.term m4.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_641) (distinctMessages m34.term m17.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_634.trans e_642.symm)
    · exact absurd (e_635.symm.trans e_645) (distinctMessages m34.term m35.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_647) (distinctMessages m34.term m62.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_649) (distinctMessages m34.term m63.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_651) (distinctMessages m34.term m73.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_653) (distinctMessages m34.term m74.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_655) (distinctMessages m34.term m75.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_657) (distinctMessages m34.term m76.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_659) (distinctMessages m34.term m61.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_661) (distinctMessages m34.term m61.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_663) (distinctMessages m34.term m62.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_665) (distinctMessages m34.term m63.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_667) (distinctMessages m34.term m74.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_669) (distinctMessages m34.term m75.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_671) (distinctMessages m34.term m76.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_673) (distinctMessages m34.term m2.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_675) (distinctMessages m34.term m4.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_677) (distinctMessages m34.term m61.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_679) (distinctMessages m34.term m62.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_681) (distinctMessages m34.term m63.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_683) (distinctMessages m34.term m62.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_685) (distinctMessages m34.term m63.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_687) (distinctMessages m34.term m2.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_689) (distinctMessages m34.term m4.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_691) (distinctMessages m34.term m61.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_693) (distinctMessages m34.term m62.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_695) (distinctMessages m34.term m63.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_697) (distinctMessages m34.term m61.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_699) (distinctMessages m34.term m62.term (by decide +kernel))
    · exact absurd (e_635.symm.trans e_701) (distinctMessages m34.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_704, e_705⟩ | ⟨rfl, e_706, e_707⟩ | ⟨rfl, e_708, e_709⟩ | ⟨rfl, e_710, e_711⟩ | ⟨rfl, e_712, e_713⟩ | ⟨rfl, e_714, e_715⟩ | ⟨rfl, e_716, e_717⟩ | ⟨rfl, e_718, e_719⟩ | ⟨rfl, e_720, e_721⟩ | ⟨rfl, e_722, e_723⟩ | ⟨rfl, e_724, e_725⟩ | ⟨rfl, e_726, e_727⟩ | ⟨rfl, e_728, e_729⟩ | ⟨rfl, e_730, e_731⟩ | ⟨rfl, e_732, e_733⟩ | ⟨rfl, e_734, e_735⟩ | ⟨rfl, e_736, e_737⟩ | ⟨rfl, e_738, e_739⟩ | ⟨rfl, e_740, e_741⟩ | ⟨rfl, e_742, e_743⟩ | ⟨rfl, e_744, e_745⟩ | ⟨rfl, e_746, e_747⟩ | ⟨rfl, e_748, e_749⟩ | ⟨rfl, e_750, e_751⟩ | ⟨rfl, e_752, e_753⟩ | ⟨rfl, e_754, e_755⟩ | ⟨rfl, e_756, e_757⟩ | ⟨rfl, e_758, e_759⟩ | ⟨rfl, e_760, e_761⟩ | ⟨rfl, e_762, e_763⟩ | ⟨rfl, e_764, e_765⟩ | ⟨rfl, e_766, e_767⟩ | ⟨rfl, e_768, e_769⟩
    · exact absurd (e_703.symm.trans e_705) (distinctMessages m35.term m2.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_707) (distinctMessages m35.term m4.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_709) (distinctMessages m35.term m17.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_711) (distinctMessages m35.term m34.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_702.trans e_712.symm)
    · exact absurd (e_703.symm.trans e_715) (distinctMessages m35.term m62.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_717) (distinctMessages m35.term m63.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_719) (distinctMessages m35.term m73.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_721) (distinctMessages m35.term m74.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_723) (distinctMessages m35.term m75.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_725) (distinctMessages m35.term m76.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_727) (distinctMessages m35.term m61.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_729) (distinctMessages m35.term m61.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_731) (distinctMessages m35.term m62.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_733) (distinctMessages m35.term m63.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_735) (distinctMessages m35.term m74.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_737) (distinctMessages m35.term m75.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_739) (distinctMessages m35.term m76.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_741) (distinctMessages m35.term m2.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_743) (distinctMessages m35.term m4.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_745) (distinctMessages m35.term m61.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_747) (distinctMessages m35.term m62.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_749) (distinctMessages m35.term m63.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_751) (distinctMessages m35.term m62.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_753) (distinctMessages m35.term m63.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_755) (distinctMessages m35.term m2.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_757) (distinctMessages m35.term m4.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_759) (distinctMessages m35.term m61.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_761) (distinctMessages m35.term m62.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_763) (distinctMessages m35.term m63.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_765) (distinctMessages m35.term m61.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_767) (distinctMessages m35.term m62.term (by decide +kernel))
    · exact absurd (e_703.symm.trans e_769) (distinctMessages m35.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_772, e_773⟩ | ⟨rfl, e_774, e_775⟩ | ⟨rfl, e_776, e_777⟩ | ⟨rfl, e_778, e_779⟩ | ⟨rfl, e_780, e_781⟩ | ⟨rfl, e_782, e_783⟩ | ⟨rfl, e_784, e_785⟩ | ⟨rfl, e_786, e_787⟩ | ⟨rfl, e_788, e_789⟩ | ⟨rfl, e_790, e_791⟩ | ⟨rfl, e_792, e_793⟩ | ⟨rfl, e_794, e_795⟩ | ⟨rfl, e_796, e_797⟩ | ⟨rfl, e_798, e_799⟩ | ⟨rfl, e_800, e_801⟩ | ⟨rfl, e_802, e_803⟩ | ⟨rfl, e_804, e_805⟩ | ⟨rfl, e_806, e_807⟩ | ⟨rfl, e_808, e_809⟩ | ⟨rfl, e_810, e_811⟩ | ⟨rfl, e_812, e_813⟩ | ⟨rfl, e_814, e_815⟩ | ⟨rfl, e_816, e_817⟩ | ⟨rfl, e_818, e_819⟩ | ⟨rfl, e_820, e_821⟩ | ⟨rfl, e_822, e_823⟩ | ⟨rfl, e_824, e_825⟩ | ⟨rfl, e_826, e_827⟩ | ⟨rfl, e_828, e_829⟩ | ⟨rfl, e_830, e_831⟩ | ⟨rfl, e_832, e_833⟩ | ⟨rfl, e_834, e_835⟩ | ⟨rfl, e_836, e_837⟩
    · exact absurd (e_771.symm.trans e_773) (distinctMessages m62.term m2.term (by decide +kernel))
    · exact absurd (e_771.symm.trans e_775) (distinctMessages m62.term m4.term (by decide +kernel))
    · exact absurd (e_771.symm.trans e_777) (distinctMessages m62.term m17.term (by decide +kernel))
    · exact absurd (e_771.symm.trans e_779) (distinctMessages m62.term m34.term (by decide +kernel))
    · exact absurd (e_771.symm.trans e_781) (distinctMessages m62.term m35.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_770.trans e_782.symm)
    · exact absurd (e_771.symm.trans e_785) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_771.symm.trans e_787) (distinctMessages m62.term m73.term (by decide +kernel))
    · exact absurd (e_771.symm.trans e_789) (distinctMessages m62.term m74.term (by decide +kernel))
    · exact absurd (e_771.symm.trans e_791) (distinctMessages m62.term m75.term (by decide +kernel))
    · exact absurd (e_771.symm.trans e_793) (distinctMessages m62.term m76.term (by decide +kernel))
    · exact absurd (e_771.symm.trans e_795) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact absurd (e_771.symm.trans e_797) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_770.trans e_798.symm)
    · exact absurd (e_771.symm.trans e_801) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_771.symm.trans e_803) (distinctMessages m62.term m74.term (by decide +kernel))
    · exact absurd (e_771.symm.trans e_805) (distinctMessages m62.term m75.term (by decide +kernel))
    · exact absurd (e_771.symm.trans e_807) (distinctMessages m62.term m76.term (by decide +kernel))
    · exact absurd (e_771.symm.trans e_809) (distinctMessages m62.term m2.term (by decide +kernel))
    · exact absurd (e_771.symm.trans e_811) (distinctMessages m62.term m4.term (by decide +kernel))
    · exact absurd (e_771.symm.trans e_813) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_770.trans e_814.symm)
    · exact absurd (e_771.symm.trans e_817) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_770.trans e_818.symm)
    · exact absurd (e_771.symm.trans e_821) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_771.symm.trans e_823) (distinctMessages m62.term m2.term (by decide +kernel))
    · exact absurd (e_771.symm.trans e_825) (distinctMessages m62.term m4.term (by decide +kernel))
    · exact absurd (e_771.symm.trans e_827) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_770.trans e_828.symm)
    · exact absurd (e_771.symm.trans e_831) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_771.symm.trans e_833) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_770.trans e_834.symm)
    · exact absurd (e_771.symm.trans e_837) (distinctMessages m62.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_840, e_841⟩ | ⟨rfl, e_842, e_843⟩ | ⟨rfl, e_844, e_845⟩ | ⟨rfl, e_846, e_847⟩ | ⟨rfl, e_848, e_849⟩ | ⟨rfl, e_850, e_851⟩ | ⟨rfl, e_852, e_853⟩ | ⟨rfl, e_854, e_855⟩ | ⟨rfl, e_856, e_857⟩ | ⟨rfl, e_858, e_859⟩ | ⟨rfl, e_860, e_861⟩ | ⟨rfl, e_862, e_863⟩ | ⟨rfl, e_864, e_865⟩ | ⟨rfl, e_866, e_867⟩ | ⟨rfl, e_868, e_869⟩ | ⟨rfl, e_870, e_871⟩ | ⟨rfl, e_872, e_873⟩ | ⟨rfl, e_874, e_875⟩ | ⟨rfl, e_876, e_877⟩ | ⟨rfl, e_878, e_879⟩ | ⟨rfl, e_880, e_881⟩ | ⟨rfl, e_882, e_883⟩ | ⟨rfl, e_884, e_885⟩ | ⟨rfl, e_886, e_887⟩ | ⟨rfl, e_888, e_889⟩ | ⟨rfl, e_890, e_891⟩ | ⟨rfl, e_892, e_893⟩ | ⟨rfl, e_894, e_895⟩ | ⟨rfl, e_896, e_897⟩ | ⟨rfl, e_898, e_899⟩ | ⟨rfl, e_900, e_901⟩ | ⟨rfl, e_902, e_903⟩ | ⟨rfl, e_904, e_905⟩
    · exact absurd (e_839.symm.trans e_841) (distinctMessages m63.term m2.term (by decide +kernel))
    · exact absurd (e_839.symm.trans e_843) (distinctMessages m63.term m4.term (by decide +kernel))
    · exact absurd (e_839.symm.trans e_845) (distinctMessages m63.term m17.term (by decide +kernel))
    · exact absurd (e_839.symm.trans e_847) (distinctMessages m63.term m34.term (by decide +kernel))
    · exact absurd (e_839.symm.trans e_849) (distinctMessages m63.term m35.term (by decide +kernel))
    · exact absurd (e_839.symm.trans e_851) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_838.trans e_852.symm)
    · exact absurd (e_839.symm.trans e_855) (distinctMessages m63.term m73.term (by decide +kernel))
    · exact absurd (e_839.symm.trans e_857) (distinctMessages m63.term m74.term (by decide +kernel))
    · exact absurd (e_839.symm.trans e_859) (distinctMessages m63.term m75.term (by decide +kernel))
    · exact absurd (e_839.symm.trans e_861) (distinctMessages m63.term m76.term (by decide +kernel))
    · exact absurd (e_839.symm.trans e_863) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_839.symm.trans e_865) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_839.symm.trans e_867) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_838.trans e_868.symm)
    · exact absurd (e_839.symm.trans e_871) (distinctMessages m63.term m74.term (by decide +kernel))
    · exact absurd (e_839.symm.trans e_873) (distinctMessages m63.term m75.term (by decide +kernel))
    · exact absurd (e_839.symm.trans e_875) (distinctMessages m63.term m76.term (by decide +kernel))
    · exact absurd (e_839.symm.trans e_877) (distinctMessages m63.term m2.term (by decide +kernel))
    · exact absurd (e_839.symm.trans e_879) (distinctMessages m63.term m4.term (by decide +kernel))
    · exact absurd (e_839.symm.trans e_881) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_839.symm.trans e_883) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_838.trans e_884.symm)
    · exact absurd (e_839.symm.trans e_887) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_838.trans e_888.symm)
    · exact absurd (e_839.symm.trans e_891) (distinctMessages m63.term m2.term (by decide +kernel))
    · exact absurd (e_839.symm.trans e_893) (distinctMessages m63.term m4.term (by decide +kernel))
    · exact absurd (e_839.symm.trans e_895) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_839.symm.trans e_897) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_838.trans e_898.symm)
    · exact absurd (e_839.symm.trans e_901) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_839.symm.trans e_903) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_838.trans e_904.symm)
  · rcases rowsA_IsType h_429 with ⟨rfl, e_908, e_909⟩ | ⟨rfl, e_910, e_911⟩ | ⟨rfl, e_912, e_913⟩ | ⟨rfl, e_914, e_915⟩ | ⟨rfl, e_916, e_917⟩ | ⟨rfl, e_918, e_919⟩ | ⟨rfl, e_920, e_921⟩ | ⟨rfl, e_922, e_923⟩ | ⟨rfl, e_924, e_925⟩ | ⟨rfl, e_926, e_927⟩ | ⟨rfl, e_928, e_929⟩ | ⟨rfl, e_930, e_931⟩ | ⟨rfl, e_932, e_933⟩ | ⟨rfl, e_934, e_935⟩ | ⟨rfl, e_936, e_937⟩ | ⟨rfl, e_938, e_939⟩ | ⟨rfl, e_940, e_941⟩ | ⟨rfl, e_942, e_943⟩ | ⟨rfl, e_944, e_945⟩ | ⟨rfl, e_946, e_947⟩ | ⟨rfl, e_948, e_949⟩ | ⟨rfl, e_950, e_951⟩ | ⟨rfl, e_952, e_953⟩ | ⟨rfl, e_954, e_955⟩ | ⟨rfl, e_956, e_957⟩ | ⟨rfl, e_958, e_959⟩ | ⟨rfl, e_960, e_961⟩ | ⟨rfl, e_962, e_963⟩ | ⟨rfl, e_964, e_965⟩ | ⟨rfl, e_966, e_967⟩ | ⟨rfl, e_968, e_969⟩ | ⟨rfl, e_970, e_971⟩ | ⟨rfl, e_972, e_973⟩
    · exact absurd (e_907.symm.trans e_909) (distinctMessages m73.term m2.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_911) (distinctMessages m73.term m4.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_913) (distinctMessages m73.term m17.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_915) (distinctMessages m73.term m34.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_917) (distinctMessages m73.term m35.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_919) (distinctMessages m73.term m62.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_921) (distinctMessages m73.term m63.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_906.trans e_922.symm)
    · exact absurd (e_907.symm.trans e_925) (distinctMessages m73.term m74.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_927) (distinctMessages m73.term m75.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_929) (distinctMessages m73.term m76.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_931) (distinctMessages m73.term m61.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_933) (distinctMessages m73.term m61.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_935) (distinctMessages m73.term m62.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_937) (distinctMessages m73.term m63.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_939) (distinctMessages m73.term m74.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_941) (distinctMessages m73.term m75.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_943) (distinctMessages m73.term m76.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_945) (distinctMessages m73.term m2.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_947) (distinctMessages m73.term m4.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_949) (distinctMessages m73.term m61.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_951) (distinctMessages m73.term m62.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_953) (distinctMessages m73.term m63.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_955) (distinctMessages m73.term m62.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_957) (distinctMessages m73.term m63.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_959) (distinctMessages m73.term m2.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_961) (distinctMessages m73.term m4.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_963) (distinctMessages m73.term m61.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_965) (distinctMessages m73.term m62.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_967) (distinctMessages m73.term m63.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_969) (distinctMessages m73.term m61.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_971) (distinctMessages m73.term m62.term (by decide +kernel))
    · exact absurd (e_907.symm.trans e_973) (distinctMessages m73.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_976, e_977⟩ | ⟨rfl, e_978, e_979⟩ | ⟨rfl, e_980, e_981⟩ | ⟨rfl, e_982, e_983⟩ | ⟨rfl, e_984, e_985⟩ | ⟨rfl, e_986, e_987⟩ | ⟨rfl, e_988, e_989⟩ | ⟨rfl, e_990, e_991⟩ | ⟨rfl, e_992, e_993⟩ | ⟨rfl, e_994, e_995⟩ | ⟨rfl, e_996, e_997⟩ | ⟨rfl, e_998, e_999⟩ | ⟨rfl, e_1000, e_1001⟩ | ⟨rfl, e_1002, e_1003⟩ | ⟨rfl, e_1004, e_1005⟩ | ⟨rfl, e_1006, e_1007⟩ | ⟨rfl, e_1008, e_1009⟩ | ⟨rfl, e_1010, e_1011⟩ | ⟨rfl, e_1012, e_1013⟩ | ⟨rfl, e_1014, e_1015⟩ | ⟨rfl, e_1016, e_1017⟩ | ⟨rfl, e_1018, e_1019⟩ | ⟨rfl, e_1020, e_1021⟩ | ⟨rfl, e_1022, e_1023⟩ | ⟨rfl, e_1024, e_1025⟩ | ⟨rfl, e_1026, e_1027⟩ | ⟨rfl, e_1028, e_1029⟩ | ⟨rfl, e_1030, e_1031⟩ | ⟨rfl, e_1032, e_1033⟩ | ⟨rfl, e_1034, e_1035⟩ | ⟨rfl, e_1036, e_1037⟩ | ⟨rfl, e_1038, e_1039⟩ | ⟨rfl, e_1040, e_1041⟩
    · exact absurd (e_975.symm.trans e_977) (distinctMessages m74.term m2.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_979) (distinctMessages m74.term m4.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_981) (distinctMessages m74.term m17.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_983) (distinctMessages m74.term m34.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_985) (distinctMessages m74.term m35.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_987) (distinctMessages m74.term m62.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_989) (distinctMessages m74.term m63.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_991) (distinctMessages m74.term m73.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_974.trans e_992.symm)
    · exact absurd (e_975.symm.trans e_995) (distinctMessages m74.term m75.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_997) (distinctMessages m74.term m76.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_999) (distinctMessages m74.term m61.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_1001) (distinctMessages m74.term m61.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_1003) (distinctMessages m74.term m62.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_1005) (distinctMessages m74.term m63.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_974.trans e_1006.symm)
    · exact absurd (e_975.symm.trans e_1009) (distinctMessages m74.term m75.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_1011) (distinctMessages m74.term m76.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_1013) (distinctMessages m74.term m2.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_1015) (distinctMessages m74.term m4.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_1017) (distinctMessages m74.term m61.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_1019) (distinctMessages m74.term m62.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_1021) (distinctMessages m74.term m63.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_1023) (distinctMessages m74.term m62.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_1025) (distinctMessages m74.term m63.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_1027) (distinctMessages m74.term m2.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_1029) (distinctMessages m74.term m4.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_1031) (distinctMessages m74.term m61.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_1033) (distinctMessages m74.term m62.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_1035) (distinctMessages m74.term m63.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_1037) (distinctMessages m74.term m61.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_1039) (distinctMessages m74.term m62.term (by decide +kernel))
    · exact absurd (e_975.symm.trans e_1041) (distinctMessages m74.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_1044, e_1045⟩ | ⟨rfl, e_1046, e_1047⟩ | ⟨rfl, e_1048, e_1049⟩ | ⟨rfl, e_1050, e_1051⟩ | ⟨rfl, e_1052, e_1053⟩ | ⟨rfl, e_1054, e_1055⟩ | ⟨rfl, e_1056, e_1057⟩ | ⟨rfl, e_1058, e_1059⟩ | ⟨rfl, e_1060, e_1061⟩ | ⟨rfl, e_1062, e_1063⟩ | ⟨rfl, e_1064, e_1065⟩ | ⟨rfl, e_1066, e_1067⟩ | ⟨rfl, e_1068, e_1069⟩ | ⟨rfl, e_1070, e_1071⟩ | ⟨rfl, e_1072, e_1073⟩ | ⟨rfl, e_1074, e_1075⟩ | ⟨rfl, e_1076, e_1077⟩ | ⟨rfl, e_1078, e_1079⟩ | ⟨rfl, e_1080, e_1081⟩ | ⟨rfl, e_1082, e_1083⟩ | ⟨rfl, e_1084, e_1085⟩ | ⟨rfl, e_1086, e_1087⟩ | ⟨rfl, e_1088, e_1089⟩ | ⟨rfl, e_1090, e_1091⟩ | ⟨rfl, e_1092, e_1093⟩ | ⟨rfl, e_1094, e_1095⟩ | ⟨rfl, e_1096, e_1097⟩ | ⟨rfl, e_1098, e_1099⟩ | ⟨rfl, e_1100, e_1101⟩ | ⟨rfl, e_1102, e_1103⟩ | ⟨rfl, e_1104, e_1105⟩ | ⟨rfl, e_1106, e_1107⟩ | ⟨rfl, e_1108, e_1109⟩
    · exact absurd (e_1043.symm.trans e_1045) (distinctMessages m75.term m2.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1047) (distinctMessages m75.term m4.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1049) (distinctMessages m75.term m17.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1051) (distinctMessages m75.term m34.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1053) (distinctMessages m75.term m35.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1055) (distinctMessages m75.term m62.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1057) (distinctMessages m75.term m63.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1059) (distinctMessages m75.term m73.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1061) (distinctMessages m75.term m74.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1042.trans e_1062.symm)
    · exact absurd (e_1043.symm.trans e_1065) (distinctMessages m75.term m76.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1067) (distinctMessages m75.term m61.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1069) (distinctMessages m75.term m61.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1071) (distinctMessages m75.term m62.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1073) (distinctMessages m75.term m63.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1075) (distinctMessages m75.term m74.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1042.trans e_1076.symm)
    · exact absurd (e_1043.symm.trans e_1079) (distinctMessages m75.term m76.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1081) (distinctMessages m75.term m2.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1083) (distinctMessages m75.term m4.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1085) (distinctMessages m75.term m61.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1087) (distinctMessages m75.term m62.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1089) (distinctMessages m75.term m63.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1091) (distinctMessages m75.term m62.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1093) (distinctMessages m75.term m63.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1095) (distinctMessages m75.term m2.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1097) (distinctMessages m75.term m4.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1099) (distinctMessages m75.term m61.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1101) (distinctMessages m75.term m62.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1103) (distinctMessages m75.term m63.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1105) (distinctMessages m75.term m61.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1107) (distinctMessages m75.term m62.term (by decide +kernel))
    · exact absurd (e_1043.symm.trans e_1109) (distinctMessages m75.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_1112, e_1113⟩ | ⟨rfl, e_1114, e_1115⟩ | ⟨rfl, e_1116, e_1117⟩ | ⟨rfl, e_1118, e_1119⟩ | ⟨rfl, e_1120, e_1121⟩ | ⟨rfl, e_1122, e_1123⟩ | ⟨rfl, e_1124, e_1125⟩ | ⟨rfl, e_1126, e_1127⟩ | ⟨rfl, e_1128, e_1129⟩ | ⟨rfl, e_1130, e_1131⟩ | ⟨rfl, e_1132, e_1133⟩ | ⟨rfl, e_1134, e_1135⟩ | ⟨rfl, e_1136, e_1137⟩ | ⟨rfl, e_1138, e_1139⟩ | ⟨rfl, e_1140, e_1141⟩ | ⟨rfl, e_1142, e_1143⟩ | ⟨rfl, e_1144, e_1145⟩ | ⟨rfl, e_1146, e_1147⟩ | ⟨rfl, e_1148, e_1149⟩ | ⟨rfl, e_1150, e_1151⟩ | ⟨rfl, e_1152, e_1153⟩ | ⟨rfl, e_1154, e_1155⟩ | ⟨rfl, e_1156, e_1157⟩ | ⟨rfl, e_1158, e_1159⟩ | ⟨rfl, e_1160, e_1161⟩ | ⟨rfl, e_1162, e_1163⟩ | ⟨rfl, e_1164, e_1165⟩ | ⟨rfl, e_1166, e_1167⟩ | ⟨rfl, e_1168, e_1169⟩ | ⟨rfl, e_1170, e_1171⟩ | ⟨rfl, e_1172, e_1173⟩ | ⟨rfl, e_1174, e_1175⟩ | ⟨rfl, e_1176, e_1177⟩
    · exact absurd (e_1111.symm.trans e_1113) (distinctMessages m76.term m2.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1115) (distinctMessages m76.term m4.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1117) (distinctMessages m76.term m17.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1119) (distinctMessages m76.term m34.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1121) (distinctMessages m76.term m35.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1123) (distinctMessages m76.term m62.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1125) (distinctMessages m76.term m63.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1127) (distinctMessages m76.term m73.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1129) (distinctMessages m76.term m74.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1131) (distinctMessages m76.term m75.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1110.trans e_1132.symm)
    · exact absurd (e_1111.symm.trans e_1135) (distinctMessages m76.term m61.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1137) (distinctMessages m76.term m61.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1139) (distinctMessages m76.term m62.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1141) (distinctMessages m76.term m63.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1143) (distinctMessages m76.term m74.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1145) (distinctMessages m76.term m75.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1110.trans e_1146.symm)
    · exact absurd (e_1111.symm.trans e_1149) (distinctMessages m76.term m2.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1151) (distinctMessages m76.term m4.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1153) (distinctMessages m76.term m61.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1155) (distinctMessages m76.term m62.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1157) (distinctMessages m76.term m63.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1159) (distinctMessages m76.term m62.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1161) (distinctMessages m76.term m63.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1163) (distinctMessages m76.term m2.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1165) (distinctMessages m76.term m4.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1167) (distinctMessages m76.term m61.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1169) (distinctMessages m76.term m62.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1171) (distinctMessages m76.term m63.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1173) (distinctMessages m76.term m61.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1175) (distinctMessages m76.term m62.term (by decide +kernel))
    · exact absurd (e_1111.symm.trans e_1177) (distinctMessages m76.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_1180, e_1181⟩ | ⟨rfl, e_1182, e_1183⟩ | ⟨rfl, e_1184, e_1185⟩ | ⟨rfl, e_1186, e_1187⟩ | ⟨rfl, e_1188, e_1189⟩ | ⟨rfl, e_1190, e_1191⟩ | ⟨rfl, e_1192, e_1193⟩ | ⟨rfl, e_1194, e_1195⟩ | ⟨rfl, e_1196, e_1197⟩ | ⟨rfl, e_1198, e_1199⟩ | ⟨rfl, e_1200, e_1201⟩ | ⟨rfl, e_1202, e_1203⟩ | ⟨rfl, e_1204, e_1205⟩ | ⟨rfl, e_1206, e_1207⟩ | ⟨rfl, e_1208, e_1209⟩ | ⟨rfl, e_1210, e_1211⟩ | ⟨rfl, e_1212, e_1213⟩ | ⟨rfl, e_1214, e_1215⟩ | ⟨rfl, e_1216, e_1217⟩ | ⟨rfl, e_1218, e_1219⟩ | ⟨rfl, e_1220, e_1221⟩ | ⟨rfl, e_1222, e_1223⟩ | ⟨rfl, e_1224, e_1225⟩ | ⟨rfl, e_1226, e_1227⟩ | ⟨rfl, e_1228, e_1229⟩ | ⟨rfl, e_1230, e_1231⟩ | ⟨rfl, e_1232, e_1233⟩ | ⟨rfl, e_1234, e_1235⟩ | ⟨rfl, e_1236, e_1237⟩ | ⟨rfl, e_1238, e_1239⟩ | ⟨rfl, e_1240, e_1241⟩ | ⟨rfl, e_1242, e_1243⟩ | ⟨rfl, e_1244, e_1245⟩
    · exact absurd (e_1179.symm.trans e_1181) (distinctMessages m61.term m2.term (by decide +kernel))
    · exact absurd (e_1179.symm.trans e_1183) (distinctMessages m61.term m4.term (by decide +kernel))
    · exact absurd (e_1179.symm.trans e_1185) (distinctMessages m61.term m17.term (by decide +kernel))
    · exact absurd (e_1179.symm.trans e_1187) (distinctMessages m61.term m34.term (by decide +kernel))
    · exact absurd (e_1179.symm.trans e_1189) (distinctMessages m61.term m35.term (by decide +kernel))
    · exact absurd (e_1179.symm.trans e_1191) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_1179.symm.trans e_1193) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact absurd (e_1179.symm.trans e_1195) (distinctMessages m61.term m73.term (by decide +kernel))
    · exact absurd (e_1179.symm.trans e_1197) (distinctMessages m61.term m74.term (by decide +kernel))
    · exact absurd (e_1179.symm.trans e_1199) (distinctMessages m61.term m75.term (by decide +kernel))
    · exact absurd (e_1179.symm.trans e_1201) (distinctMessages m61.term m76.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1178.trans e_1202.symm)
    · exact Msg.cls_eq_iff.mp (e_1178.trans e_1204.symm)
    · exact absurd (e_1179.symm.trans e_1207) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_1179.symm.trans e_1209) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact absurd (e_1179.symm.trans e_1211) (distinctMessages m61.term m74.term (by decide +kernel))
    · exact absurd (e_1179.symm.trans e_1213) (distinctMessages m61.term m75.term (by decide +kernel))
    · exact absurd (e_1179.symm.trans e_1215) (distinctMessages m61.term m76.term (by decide +kernel))
    · exact absurd (e_1179.symm.trans e_1217) (distinctMessages m61.term m2.term (by decide +kernel))
    · exact absurd (e_1179.symm.trans e_1219) (distinctMessages m61.term m4.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1178.trans e_1220.symm)
    · exact absurd (e_1179.symm.trans e_1223) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_1179.symm.trans e_1225) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact absurd (e_1179.symm.trans e_1227) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_1179.symm.trans e_1229) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact absurd (e_1179.symm.trans e_1231) (distinctMessages m61.term m2.term (by decide +kernel))
    · exact absurd (e_1179.symm.trans e_1233) (distinctMessages m61.term m4.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1178.trans e_1234.symm)
    · exact absurd (e_1179.symm.trans e_1237) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_1179.symm.trans e_1239) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1178.trans e_1240.symm)
    · exact absurd (e_1179.symm.trans e_1243) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_1179.symm.trans e_1245) (distinctMessages m61.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_1248, e_1249⟩ | ⟨rfl, e_1250, e_1251⟩ | ⟨rfl, e_1252, e_1253⟩ | ⟨rfl, e_1254, e_1255⟩ | ⟨rfl, e_1256, e_1257⟩ | ⟨rfl, e_1258, e_1259⟩ | ⟨rfl, e_1260, e_1261⟩ | ⟨rfl, e_1262, e_1263⟩ | ⟨rfl, e_1264, e_1265⟩ | ⟨rfl, e_1266, e_1267⟩ | ⟨rfl, e_1268, e_1269⟩ | ⟨rfl, e_1270, e_1271⟩ | ⟨rfl, e_1272, e_1273⟩ | ⟨rfl, e_1274, e_1275⟩ | ⟨rfl, e_1276, e_1277⟩ | ⟨rfl, e_1278, e_1279⟩ | ⟨rfl, e_1280, e_1281⟩ | ⟨rfl, e_1282, e_1283⟩ | ⟨rfl, e_1284, e_1285⟩ | ⟨rfl, e_1286, e_1287⟩ | ⟨rfl, e_1288, e_1289⟩ | ⟨rfl, e_1290, e_1291⟩ | ⟨rfl, e_1292, e_1293⟩ | ⟨rfl, e_1294, e_1295⟩ | ⟨rfl, e_1296, e_1297⟩ | ⟨rfl, e_1298, e_1299⟩ | ⟨rfl, e_1300, e_1301⟩ | ⟨rfl, e_1302, e_1303⟩ | ⟨rfl, e_1304, e_1305⟩ | ⟨rfl, e_1306, e_1307⟩ | ⟨rfl, e_1308, e_1309⟩ | ⟨rfl, e_1310, e_1311⟩ | ⟨rfl, e_1312, e_1313⟩
    · exact absurd (e_1247.symm.trans e_1249) (distinctMessages m61.term m2.term (by decide +kernel))
    · exact absurd (e_1247.symm.trans e_1251) (distinctMessages m61.term m4.term (by decide +kernel))
    · exact absurd (e_1247.symm.trans e_1253) (distinctMessages m61.term m17.term (by decide +kernel))
    · exact absurd (e_1247.symm.trans e_1255) (distinctMessages m61.term m34.term (by decide +kernel))
    · exact absurd (e_1247.symm.trans e_1257) (distinctMessages m61.term m35.term (by decide +kernel))
    · exact absurd (e_1247.symm.trans e_1259) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_1247.symm.trans e_1261) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact absurd (e_1247.symm.trans e_1263) (distinctMessages m61.term m73.term (by decide +kernel))
    · exact absurd (e_1247.symm.trans e_1265) (distinctMessages m61.term m74.term (by decide +kernel))
    · exact absurd (e_1247.symm.trans e_1267) (distinctMessages m61.term m75.term (by decide +kernel))
    · exact absurd (e_1247.symm.trans e_1269) (distinctMessages m61.term m76.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1246.trans e_1270.symm)
    · exact Msg.cls_eq_iff.mp (e_1246.trans e_1272.symm)
    · exact absurd (e_1247.symm.trans e_1275) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_1247.symm.trans e_1277) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact absurd (e_1247.symm.trans e_1279) (distinctMessages m61.term m74.term (by decide +kernel))
    · exact absurd (e_1247.symm.trans e_1281) (distinctMessages m61.term m75.term (by decide +kernel))
    · exact absurd (e_1247.symm.trans e_1283) (distinctMessages m61.term m76.term (by decide +kernel))
    · exact absurd (e_1247.symm.trans e_1285) (distinctMessages m61.term m2.term (by decide +kernel))
    · exact absurd (e_1247.symm.trans e_1287) (distinctMessages m61.term m4.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1246.trans e_1288.symm)
    · exact absurd (e_1247.symm.trans e_1291) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_1247.symm.trans e_1293) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact absurd (e_1247.symm.trans e_1295) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_1247.symm.trans e_1297) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact absurd (e_1247.symm.trans e_1299) (distinctMessages m61.term m2.term (by decide +kernel))
    · exact absurd (e_1247.symm.trans e_1301) (distinctMessages m61.term m4.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1246.trans e_1302.symm)
    · exact absurd (e_1247.symm.trans e_1305) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_1247.symm.trans e_1307) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1246.trans e_1308.symm)
    · exact absurd (e_1247.symm.trans e_1311) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_1247.symm.trans e_1313) (distinctMessages m61.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_1316, e_1317⟩ | ⟨rfl, e_1318, e_1319⟩ | ⟨rfl, e_1320, e_1321⟩ | ⟨rfl, e_1322, e_1323⟩ | ⟨rfl, e_1324, e_1325⟩ | ⟨rfl, e_1326, e_1327⟩ | ⟨rfl, e_1328, e_1329⟩ | ⟨rfl, e_1330, e_1331⟩ | ⟨rfl, e_1332, e_1333⟩ | ⟨rfl, e_1334, e_1335⟩ | ⟨rfl, e_1336, e_1337⟩ | ⟨rfl, e_1338, e_1339⟩ | ⟨rfl, e_1340, e_1341⟩ | ⟨rfl, e_1342, e_1343⟩ | ⟨rfl, e_1344, e_1345⟩ | ⟨rfl, e_1346, e_1347⟩ | ⟨rfl, e_1348, e_1349⟩ | ⟨rfl, e_1350, e_1351⟩ | ⟨rfl, e_1352, e_1353⟩ | ⟨rfl, e_1354, e_1355⟩ | ⟨rfl, e_1356, e_1357⟩ | ⟨rfl, e_1358, e_1359⟩ | ⟨rfl, e_1360, e_1361⟩ | ⟨rfl, e_1362, e_1363⟩ | ⟨rfl, e_1364, e_1365⟩ | ⟨rfl, e_1366, e_1367⟩ | ⟨rfl, e_1368, e_1369⟩ | ⟨rfl, e_1370, e_1371⟩ | ⟨rfl, e_1372, e_1373⟩ | ⟨rfl, e_1374, e_1375⟩ | ⟨rfl, e_1376, e_1377⟩ | ⟨rfl, e_1378, e_1379⟩ | ⟨rfl, e_1380, e_1381⟩
    · exact absurd (e_1315.symm.trans e_1317) (distinctMessages m62.term m2.term (by decide +kernel))
    · exact absurd (e_1315.symm.trans e_1319) (distinctMessages m62.term m4.term (by decide +kernel))
    · exact absurd (e_1315.symm.trans e_1321) (distinctMessages m62.term m17.term (by decide +kernel))
    · exact absurd (e_1315.symm.trans e_1323) (distinctMessages m62.term m34.term (by decide +kernel))
    · exact absurd (e_1315.symm.trans e_1325) (distinctMessages m62.term m35.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1314.trans e_1326.symm)
    · exact absurd (e_1315.symm.trans e_1329) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_1315.symm.trans e_1331) (distinctMessages m62.term m73.term (by decide +kernel))
    · exact absurd (e_1315.symm.trans e_1333) (distinctMessages m62.term m74.term (by decide +kernel))
    · exact absurd (e_1315.symm.trans e_1335) (distinctMessages m62.term m75.term (by decide +kernel))
    · exact absurd (e_1315.symm.trans e_1337) (distinctMessages m62.term m76.term (by decide +kernel))
    · exact absurd (e_1315.symm.trans e_1339) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact absurd (e_1315.symm.trans e_1341) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1314.trans e_1342.symm)
    · exact absurd (e_1315.symm.trans e_1345) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_1315.symm.trans e_1347) (distinctMessages m62.term m74.term (by decide +kernel))
    · exact absurd (e_1315.symm.trans e_1349) (distinctMessages m62.term m75.term (by decide +kernel))
    · exact absurd (e_1315.symm.trans e_1351) (distinctMessages m62.term m76.term (by decide +kernel))
    · exact absurd (e_1315.symm.trans e_1353) (distinctMessages m62.term m2.term (by decide +kernel))
    · exact absurd (e_1315.symm.trans e_1355) (distinctMessages m62.term m4.term (by decide +kernel))
    · exact absurd (e_1315.symm.trans e_1357) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1314.trans e_1358.symm)
    · exact absurd (e_1315.symm.trans e_1361) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1314.trans e_1362.symm)
    · exact absurd (e_1315.symm.trans e_1365) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_1315.symm.trans e_1367) (distinctMessages m62.term m2.term (by decide +kernel))
    · exact absurd (e_1315.symm.trans e_1369) (distinctMessages m62.term m4.term (by decide +kernel))
    · exact absurd (e_1315.symm.trans e_1371) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1314.trans e_1372.symm)
    · exact absurd (e_1315.symm.trans e_1375) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_1315.symm.trans e_1377) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1314.trans e_1378.symm)
    · exact absurd (e_1315.symm.trans e_1381) (distinctMessages m62.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_1384, e_1385⟩ | ⟨rfl, e_1386, e_1387⟩ | ⟨rfl, e_1388, e_1389⟩ | ⟨rfl, e_1390, e_1391⟩ | ⟨rfl, e_1392, e_1393⟩ | ⟨rfl, e_1394, e_1395⟩ | ⟨rfl, e_1396, e_1397⟩ | ⟨rfl, e_1398, e_1399⟩ | ⟨rfl, e_1400, e_1401⟩ | ⟨rfl, e_1402, e_1403⟩ | ⟨rfl, e_1404, e_1405⟩ | ⟨rfl, e_1406, e_1407⟩ | ⟨rfl, e_1408, e_1409⟩ | ⟨rfl, e_1410, e_1411⟩ | ⟨rfl, e_1412, e_1413⟩ | ⟨rfl, e_1414, e_1415⟩ | ⟨rfl, e_1416, e_1417⟩ | ⟨rfl, e_1418, e_1419⟩ | ⟨rfl, e_1420, e_1421⟩ | ⟨rfl, e_1422, e_1423⟩ | ⟨rfl, e_1424, e_1425⟩ | ⟨rfl, e_1426, e_1427⟩ | ⟨rfl, e_1428, e_1429⟩ | ⟨rfl, e_1430, e_1431⟩ | ⟨rfl, e_1432, e_1433⟩ | ⟨rfl, e_1434, e_1435⟩ | ⟨rfl, e_1436, e_1437⟩ | ⟨rfl, e_1438, e_1439⟩ | ⟨rfl, e_1440, e_1441⟩ | ⟨rfl, e_1442, e_1443⟩ | ⟨rfl, e_1444, e_1445⟩ | ⟨rfl, e_1446, e_1447⟩ | ⟨rfl, e_1448, e_1449⟩
    · exact absurd (e_1383.symm.trans e_1385) (distinctMessages m63.term m2.term (by decide +kernel))
    · exact absurd (e_1383.symm.trans e_1387) (distinctMessages m63.term m4.term (by decide +kernel))
    · exact absurd (e_1383.symm.trans e_1389) (distinctMessages m63.term m17.term (by decide +kernel))
    · exact absurd (e_1383.symm.trans e_1391) (distinctMessages m63.term m34.term (by decide +kernel))
    · exact absurd (e_1383.symm.trans e_1393) (distinctMessages m63.term m35.term (by decide +kernel))
    · exact absurd (e_1383.symm.trans e_1395) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1382.trans e_1396.symm)
    · exact absurd (e_1383.symm.trans e_1399) (distinctMessages m63.term m73.term (by decide +kernel))
    · exact absurd (e_1383.symm.trans e_1401) (distinctMessages m63.term m74.term (by decide +kernel))
    · exact absurd (e_1383.symm.trans e_1403) (distinctMessages m63.term m75.term (by decide +kernel))
    · exact absurd (e_1383.symm.trans e_1405) (distinctMessages m63.term m76.term (by decide +kernel))
    · exact absurd (e_1383.symm.trans e_1407) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_1383.symm.trans e_1409) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_1383.symm.trans e_1411) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1382.trans e_1412.symm)
    · exact absurd (e_1383.symm.trans e_1415) (distinctMessages m63.term m74.term (by decide +kernel))
    · exact absurd (e_1383.symm.trans e_1417) (distinctMessages m63.term m75.term (by decide +kernel))
    · exact absurd (e_1383.symm.trans e_1419) (distinctMessages m63.term m76.term (by decide +kernel))
    · exact absurd (e_1383.symm.trans e_1421) (distinctMessages m63.term m2.term (by decide +kernel))
    · exact absurd (e_1383.symm.trans e_1423) (distinctMessages m63.term m4.term (by decide +kernel))
    · exact absurd (e_1383.symm.trans e_1425) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_1383.symm.trans e_1427) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1382.trans e_1428.symm)
    · exact absurd (e_1383.symm.trans e_1431) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1382.trans e_1432.symm)
    · exact absurd (e_1383.symm.trans e_1435) (distinctMessages m63.term m2.term (by decide +kernel))
    · exact absurd (e_1383.symm.trans e_1437) (distinctMessages m63.term m4.term (by decide +kernel))
    · exact absurd (e_1383.symm.trans e_1439) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_1383.symm.trans e_1441) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1382.trans e_1442.symm)
    · exact absurd (e_1383.symm.trans e_1445) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_1383.symm.trans e_1447) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1382.trans e_1448.symm)
  · rcases rowsA_IsType h_429 with ⟨rfl, e_1452, e_1453⟩ | ⟨rfl, e_1454, e_1455⟩ | ⟨rfl, e_1456, e_1457⟩ | ⟨rfl, e_1458, e_1459⟩ | ⟨rfl, e_1460, e_1461⟩ | ⟨rfl, e_1462, e_1463⟩ | ⟨rfl, e_1464, e_1465⟩ | ⟨rfl, e_1466, e_1467⟩ | ⟨rfl, e_1468, e_1469⟩ | ⟨rfl, e_1470, e_1471⟩ | ⟨rfl, e_1472, e_1473⟩ | ⟨rfl, e_1474, e_1475⟩ | ⟨rfl, e_1476, e_1477⟩ | ⟨rfl, e_1478, e_1479⟩ | ⟨rfl, e_1480, e_1481⟩ | ⟨rfl, e_1482, e_1483⟩ | ⟨rfl, e_1484, e_1485⟩ | ⟨rfl, e_1486, e_1487⟩ | ⟨rfl, e_1488, e_1489⟩ | ⟨rfl, e_1490, e_1491⟩ | ⟨rfl, e_1492, e_1493⟩ | ⟨rfl, e_1494, e_1495⟩ | ⟨rfl, e_1496, e_1497⟩ | ⟨rfl, e_1498, e_1499⟩ | ⟨rfl, e_1500, e_1501⟩ | ⟨rfl, e_1502, e_1503⟩ | ⟨rfl, e_1504, e_1505⟩ | ⟨rfl, e_1506, e_1507⟩ | ⟨rfl, e_1508, e_1509⟩ | ⟨rfl, e_1510, e_1511⟩ | ⟨rfl, e_1512, e_1513⟩ | ⟨rfl, e_1514, e_1515⟩ | ⟨rfl, e_1516, e_1517⟩
    · exact absurd (e_1451.symm.trans e_1453) (distinctMessages m74.term m2.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1455) (distinctMessages m74.term m4.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1457) (distinctMessages m74.term m17.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1459) (distinctMessages m74.term m34.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1461) (distinctMessages m74.term m35.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1463) (distinctMessages m74.term m62.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1465) (distinctMessages m74.term m63.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1467) (distinctMessages m74.term m73.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1450.trans e_1468.symm)
    · exact absurd (e_1451.symm.trans e_1471) (distinctMessages m74.term m75.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1473) (distinctMessages m74.term m76.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1475) (distinctMessages m74.term m61.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1477) (distinctMessages m74.term m61.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1479) (distinctMessages m74.term m62.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1481) (distinctMessages m74.term m63.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1450.trans e_1482.symm)
    · exact absurd (e_1451.symm.trans e_1485) (distinctMessages m74.term m75.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1487) (distinctMessages m74.term m76.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1489) (distinctMessages m74.term m2.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1491) (distinctMessages m74.term m4.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1493) (distinctMessages m74.term m61.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1495) (distinctMessages m74.term m62.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1497) (distinctMessages m74.term m63.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1499) (distinctMessages m74.term m62.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1501) (distinctMessages m74.term m63.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1503) (distinctMessages m74.term m2.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1505) (distinctMessages m74.term m4.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1507) (distinctMessages m74.term m61.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1509) (distinctMessages m74.term m62.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1511) (distinctMessages m74.term m63.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1513) (distinctMessages m74.term m61.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1515) (distinctMessages m74.term m62.term (by decide +kernel))
    · exact absurd (e_1451.symm.trans e_1517) (distinctMessages m74.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_1520, e_1521⟩ | ⟨rfl, e_1522, e_1523⟩ | ⟨rfl, e_1524, e_1525⟩ | ⟨rfl, e_1526, e_1527⟩ | ⟨rfl, e_1528, e_1529⟩ | ⟨rfl, e_1530, e_1531⟩ | ⟨rfl, e_1532, e_1533⟩ | ⟨rfl, e_1534, e_1535⟩ | ⟨rfl, e_1536, e_1537⟩ | ⟨rfl, e_1538, e_1539⟩ | ⟨rfl, e_1540, e_1541⟩ | ⟨rfl, e_1542, e_1543⟩ | ⟨rfl, e_1544, e_1545⟩ | ⟨rfl, e_1546, e_1547⟩ | ⟨rfl, e_1548, e_1549⟩ | ⟨rfl, e_1550, e_1551⟩ | ⟨rfl, e_1552, e_1553⟩ | ⟨rfl, e_1554, e_1555⟩ | ⟨rfl, e_1556, e_1557⟩ | ⟨rfl, e_1558, e_1559⟩ | ⟨rfl, e_1560, e_1561⟩ | ⟨rfl, e_1562, e_1563⟩ | ⟨rfl, e_1564, e_1565⟩ | ⟨rfl, e_1566, e_1567⟩ | ⟨rfl, e_1568, e_1569⟩ | ⟨rfl, e_1570, e_1571⟩ | ⟨rfl, e_1572, e_1573⟩ | ⟨rfl, e_1574, e_1575⟩ | ⟨rfl, e_1576, e_1577⟩ | ⟨rfl, e_1578, e_1579⟩ | ⟨rfl, e_1580, e_1581⟩ | ⟨rfl, e_1582, e_1583⟩ | ⟨rfl, e_1584, e_1585⟩
    · exact absurd (e_1519.symm.trans e_1521) (distinctMessages m75.term m2.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1523) (distinctMessages m75.term m4.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1525) (distinctMessages m75.term m17.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1527) (distinctMessages m75.term m34.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1529) (distinctMessages m75.term m35.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1531) (distinctMessages m75.term m62.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1533) (distinctMessages m75.term m63.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1535) (distinctMessages m75.term m73.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1537) (distinctMessages m75.term m74.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1518.trans e_1538.symm)
    · exact absurd (e_1519.symm.trans e_1541) (distinctMessages m75.term m76.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1543) (distinctMessages m75.term m61.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1545) (distinctMessages m75.term m61.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1547) (distinctMessages m75.term m62.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1549) (distinctMessages m75.term m63.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1551) (distinctMessages m75.term m74.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1518.trans e_1552.symm)
    · exact absurd (e_1519.symm.trans e_1555) (distinctMessages m75.term m76.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1557) (distinctMessages m75.term m2.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1559) (distinctMessages m75.term m4.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1561) (distinctMessages m75.term m61.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1563) (distinctMessages m75.term m62.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1565) (distinctMessages m75.term m63.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1567) (distinctMessages m75.term m62.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1569) (distinctMessages m75.term m63.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1571) (distinctMessages m75.term m2.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1573) (distinctMessages m75.term m4.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1575) (distinctMessages m75.term m61.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1577) (distinctMessages m75.term m62.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1579) (distinctMessages m75.term m63.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1581) (distinctMessages m75.term m61.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1583) (distinctMessages m75.term m62.term (by decide +kernel))
    · exact absurd (e_1519.symm.trans e_1585) (distinctMessages m75.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_1588, e_1589⟩ | ⟨rfl, e_1590, e_1591⟩ | ⟨rfl, e_1592, e_1593⟩ | ⟨rfl, e_1594, e_1595⟩ | ⟨rfl, e_1596, e_1597⟩ | ⟨rfl, e_1598, e_1599⟩ | ⟨rfl, e_1600, e_1601⟩ | ⟨rfl, e_1602, e_1603⟩ | ⟨rfl, e_1604, e_1605⟩ | ⟨rfl, e_1606, e_1607⟩ | ⟨rfl, e_1608, e_1609⟩ | ⟨rfl, e_1610, e_1611⟩ | ⟨rfl, e_1612, e_1613⟩ | ⟨rfl, e_1614, e_1615⟩ | ⟨rfl, e_1616, e_1617⟩ | ⟨rfl, e_1618, e_1619⟩ | ⟨rfl, e_1620, e_1621⟩ | ⟨rfl, e_1622, e_1623⟩ | ⟨rfl, e_1624, e_1625⟩ | ⟨rfl, e_1626, e_1627⟩ | ⟨rfl, e_1628, e_1629⟩ | ⟨rfl, e_1630, e_1631⟩ | ⟨rfl, e_1632, e_1633⟩ | ⟨rfl, e_1634, e_1635⟩ | ⟨rfl, e_1636, e_1637⟩ | ⟨rfl, e_1638, e_1639⟩ | ⟨rfl, e_1640, e_1641⟩ | ⟨rfl, e_1642, e_1643⟩ | ⟨rfl, e_1644, e_1645⟩ | ⟨rfl, e_1646, e_1647⟩ | ⟨rfl, e_1648, e_1649⟩ | ⟨rfl, e_1650, e_1651⟩ | ⟨rfl, e_1652, e_1653⟩
    · exact absurd (e_1587.symm.trans e_1589) (distinctMessages m76.term m2.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1591) (distinctMessages m76.term m4.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1593) (distinctMessages m76.term m17.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1595) (distinctMessages m76.term m34.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1597) (distinctMessages m76.term m35.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1599) (distinctMessages m76.term m62.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1601) (distinctMessages m76.term m63.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1603) (distinctMessages m76.term m73.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1605) (distinctMessages m76.term m74.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1607) (distinctMessages m76.term m75.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1586.trans e_1608.symm)
    · exact absurd (e_1587.symm.trans e_1611) (distinctMessages m76.term m61.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1613) (distinctMessages m76.term m61.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1615) (distinctMessages m76.term m62.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1617) (distinctMessages m76.term m63.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1619) (distinctMessages m76.term m74.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1621) (distinctMessages m76.term m75.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1586.trans e_1622.symm)
    · exact absurd (e_1587.symm.trans e_1625) (distinctMessages m76.term m2.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1627) (distinctMessages m76.term m4.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1629) (distinctMessages m76.term m61.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1631) (distinctMessages m76.term m62.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1633) (distinctMessages m76.term m63.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1635) (distinctMessages m76.term m62.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1637) (distinctMessages m76.term m63.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1639) (distinctMessages m76.term m2.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1641) (distinctMessages m76.term m4.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1643) (distinctMessages m76.term m61.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1645) (distinctMessages m76.term m62.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1647) (distinctMessages m76.term m63.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1649) (distinctMessages m76.term m61.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1651) (distinctMessages m76.term m62.term (by decide +kernel))
    · exact absurd (e_1587.symm.trans e_1653) (distinctMessages m76.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_1656, e_1657⟩ | ⟨rfl, e_1658, e_1659⟩ | ⟨rfl, e_1660, e_1661⟩ | ⟨rfl, e_1662, e_1663⟩ | ⟨rfl, e_1664, e_1665⟩ | ⟨rfl, e_1666, e_1667⟩ | ⟨rfl, e_1668, e_1669⟩ | ⟨rfl, e_1670, e_1671⟩ | ⟨rfl, e_1672, e_1673⟩ | ⟨rfl, e_1674, e_1675⟩ | ⟨rfl, e_1676, e_1677⟩ | ⟨rfl, e_1678, e_1679⟩ | ⟨rfl, e_1680, e_1681⟩ | ⟨rfl, e_1682, e_1683⟩ | ⟨rfl, e_1684, e_1685⟩ | ⟨rfl, e_1686, e_1687⟩ | ⟨rfl, e_1688, e_1689⟩ | ⟨rfl, e_1690, e_1691⟩ | ⟨rfl, e_1692, e_1693⟩ | ⟨rfl, e_1694, e_1695⟩ | ⟨rfl, e_1696, e_1697⟩ | ⟨rfl, e_1698, e_1699⟩ | ⟨rfl, e_1700, e_1701⟩ | ⟨rfl, e_1702, e_1703⟩ | ⟨rfl, e_1704, e_1705⟩ | ⟨rfl, e_1706, e_1707⟩ | ⟨rfl, e_1708, e_1709⟩ | ⟨rfl, e_1710, e_1711⟩ | ⟨rfl, e_1712, e_1713⟩ | ⟨rfl, e_1714, e_1715⟩ | ⟨rfl, e_1716, e_1717⟩ | ⟨rfl, e_1718, e_1719⟩ | ⟨rfl, e_1720, e_1721⟩
    · exact Msg.cls_eq_iff.mp (e_1654.trans e_1656.symm)
    · exact absurd (e_1655.symm.trans e_1659) (distinctMessages m2.term m4.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1661) (distinctMessages m2.term m17.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1663) (distinctMessages m2.term m34.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1665) (distinctMessages m2.term m35.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1667) (distinctMessages m2.term m62.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1669) (distinctMessages m2.term m63.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1671) (distinctMessages m2.term m73.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1673) (distinctMessages m2.term m74.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1675) (distinctMessages m2.term m75.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1677) (distinctMessages m2.term m76.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1679) (distinctMessages m2.term m61.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1681) (distinctMessages m2.term m61.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1683) (distinctMessages m2.term m62.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1685) (distinctMessages m2.term m63.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1687) (distinctMessages m2.term m74.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1689) (distinctMessages m2.term m75.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1691) (distinctMessages m2.term m76.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1654.trans e_1692.symm)
    · exact absurd (e_1655.symm.trans e_1695) (distinctMessages m2.term m4.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1697) (distinctMessages m2.term m61.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1699) (distinctMessages m2.term m62.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1701) (distinctMessages m2.term m63.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1703) (distinctMessages m2.term m62.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1705) (distinctMessages m2.term m63.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1654.trans e_1706.symm)
    · exact absurd (e_1655.symm.trans e_1709) (distinctMessages m2.term m4.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1711) (distinctMessages m2.term m61.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1713) (distinctMessages m2.term m62.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1715) (distinctMessages m2.term m63.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1717) (distinctMessages m2.term m61.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1719) (distinctMessages m2.term m62.term (by decide +kernel))
    · exact absurd (e_1655.symm.trans e_1721) (distinctMessages m2.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_1724, e_1725⟩ | ⟨rfl, e_1726, e_1727⟩ | ⟨rfl, e_1728, e_1729⟩ | ⟨rfl, e_1730, e_1731⟩ | ⟨rfl, e_1732, e_1733⟩ | ⟨rfl, e_1734, e_1735⟩ | ⟨rfl, e_1736, e_1737⟩ | ⟨rfl, e_1738, e_1739⟩ | ⟨rfl, e_1740, e_1741⟩ | ⟨rfl, e_1742, e_1743⟩ | ⟨rfl, e_1744, e_1745⟩ | ⟨rfl, e_1746, e_1747⟩ | ⟨rfl, e_1748, e_1749⟩ | ⟨rfl, e_1750, e_1751⟩ | ⟨rfl, e_1752, e_1753⟩ | ⟨rfl, e_1754, e_1755⟩ | ⟨rfl, e_1756, e_1757⟩ | ⟨rfl, e_1758, e_1759⟩ | ⟨rfl, e_1760, e_1761⟩ | ⟨rfl, e_1762, e_1763⟩ | ⟨rfl, e_1764, e_1765⟩ | ⟨rfl, e_1766, e_1767⟩ | ⟨rfl, e_1768, e_1769⟩ | ⟨rfl, e_1770, e_1771⟩ | ⟨rfl, e_1772, e_1773⟩ | ⟨rfl, e_1774, e_1775⟩ | ⟨rfl, e_1776, e_1777⟩ | ⟨rfl, e_1778, e_1779⟩ | ⟨rfl, e_1780, e_1781⟩ | ⟨rfl, e_1782, e_1783⟩ | ⟨rfl, e_1784, e_1785⟩ | ⟨rfl, e_1786, e_1787⟩ | ⟨rfl, e_1788, e_1789⟩
    · exact absurd (e_1723.symm.trans e_1725) (distinctMessages m4.term m2.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1722.trans e_1726.symm)
    · exact absurd (e_1723.symm.trans e_1729) (distinctMessages m4.term m17.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1731) (distinctMessages m4.term m34.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1733) (distinctMessages m4.term m35.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1735) (distinctMessages m4.term m62.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1737) (distinctMessages m4.term m63.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1739) (distinctMessages m4.term m73.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1741) (distinctMessages m4.term m74.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1743) (distinctMessages m4.term m75.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1745) (distinctMessages m4.term m76.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1747) (distinctMessages m4.term m61.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1749) (distinctMessages m4.term m61.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1751) (distinctMessages m4.term m62.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1753) (distinctMessages m4.term m63.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1755) (distinctMessages m4.term m74.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1757) (distinctMessages m4.term m75.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1759) (distinctMessages m4.term m76.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1761) (distinctMessages m4.term m2.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1722.trans e_1762.symm)
    · exact absurd (e_1723.symm.trans e_1765) (distinctMessages m4.term m61.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1767) (distinctMessages m4.term m62.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1769) (distinctMessages m4.term m63.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1771) (distinctMessages m4.term m62.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1773) (distinctMessages m4.term m63.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1775) (distinctMessages m4.term m2.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1722.trans e_1776.symm)
    · exact absurd (e_1723.symm.trans e_1779) (distinctMessages m4.term m61.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1781) (distinctMessages m4.term m62.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1783) (distinctMessages m4.term m63.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1785) (distinctMessages m4.term m61.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1787) (distinctMessages m4.term m62.term (by decide +kernel))
    · exact absurd (e_1723.symm.trans e_1789) (distinctMessages m4.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_1792, e_1793⟩ | ⟨rfl, e_1794, e_1795⟩ | ⟨rfl, e_1796, e_1797⟩ | ⟨rfl, e_1798, e_1799⟩ | ⟨rfl, e_1800, e_1801⟩ | ⟨rfl, e_1802, e_1803⟩ | ⟨rfl, e_1804, e_1805⟩ | ⟨rfl, e_1806, e_1807⟩ | ⟨rfl, e_1808, e_1809⟩ | ⟨rfl, e_1810, e_1811⟩ | ⟨rfl, e_1812, e_1813⟩ | ⟨rfl, e_1814, e_1815⟩ | ⟨rfl, e_1816, e_1817⟩ | ⟨rfl, e_1818, e_1819⟩ | ⟨rfl, e_1820, e_1821⟩ | ⟨rfl, e_1822, e_1823⟩ | ⟨rfl, e_1824, e_1825⟩ | ⟨rfl, e_1826, e_1827⟩ | ⟨rfl, e_1828, e_1829⟩ | ⟨rfl, e_1830, e_1831⟩ | ⟨rfl, e_1832, e_1833⟩ | ⟨rfl, e_1834, e_1835⟩ | ⟨rfl, e_1836, e_1837⟩ | ⟨rfl, e_1838, e_1839⟩ | ⟨rfl, e_1840, e_1841⟩ | ⟨rfl, e_1842, e_1843⟩ | ⟨rfl, e_1844, e_1845⟩ | ⟨rfl, e_1846, e_1847⟩ | ⟨rfl, e_1848, e_1849⟩ | ⟨rfl, e_1850, e_1851⟩ | ⟨rfl, e_1852, e_1853⟩ | ⟨rfl, e_1854, e_1855⟩ | ⟨rfl, e_1856, e_1857⟩
    · exact absurd (e_1791.symm.trans e_1793) (distinctMessages m61.term m2.term (by decide +kernel))
    · exact absurd (e_1791.symm.trans e_1795) (distinctMessages m61.term m4.term (by decide +kernel))
    · exact absurd (e_1791.symm.trans e_1797) (distinctMessages m61.term m17.term (by decide +kernel))
    · exact absurd (e_1791.symm.trans e_1799) (distinctMessages m61.term m34.term (by decide +kernel))
    · exact absurd (e_1791.symm.trans e_1801) (distinctMessages m61.term m35.term (by decide +kernel))
    · exact absurd (e_1791.symm.trans e_1803) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_1791.symm.trans e_1805) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact absurd (e_1791.symm.trans e_1807) (distinctMessages m61.term m73.term (by decide +kernel))
    · exact absurd (e_1791.symm.trans e_1809) (distinctMessages m61.term m74.term (by decide +kernel))
    · exact absurd (e_1791.symm.trans e_1811) (distinctMessages m61.term m75.term (by decide +kernel))
    · exact absurd (e_1791.symm.trans e_1813) (distinctMessages m61.term m76.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1790.trans e_1814.symm)
    · exact Msg.cls_eq_iff.mp (e_1790.trans e_1816.symm)
    · exact absurd (e_1791.symm.trans e_1819) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_1791.symm.trans e_1821) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact absurd (e_1791.symm.trans e_1823) (distinctMessages m61.term m74.term (by decide +kernel))
    · exact absurd (e_1791.symm.trans e_1825) (distinctMessages m61.term m75.term (by decide +kernel))
    · exact absurd (e_1791.symm.trans e_1827) (distinctMessages m61.term m76.term (by decide +kernel))
    · exact absurd (e_1791.symm.trans e_1829) (distinctMessages m61.term m2.term (by decide +kernel))
    · exact absurd (e_1791.symm.trans e_1831) (distinctMessages m61.term m4.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1790.trans e_1832.symm)
    · exact absurd (e_1791.symm.trans e_1835) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_1791.symm.trans e_1837) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact absurd (e_1791.symm.trans e_1839) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_1791.symm.trans e_1841) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact absurd (e_1791.symm.trans e_1843) (distinctMessages m61.term m2.term (by decide +kernel))
    · exact absurd (e_1791.symm.trans e_1845) (distinctMessages m61.term m4.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1790.trans e_1846.symm)
    · exact absurd (e_1791.symm.trans e_1849) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_1791.symm.trans e_1851) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1790.trans e_1852.symm)
    · exact absurd (e_1791.symm.trans e_1855) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_1791.symm.trans e_1857) (distinctMessages m61.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_1860, e_1861⟩ | ⟨rfl, e_1862, e_1863⟩ | ⟨rfl, e_1864, e_1865⟩ | ⟨rfl, e_1866, e_1867⟩ | ⟨rfl, e_1868, e_1869⟩ | ⟨rfl, e_1870, e_1871⟩ | ⟨rfl, e_1872, e_1873⟩ | ⟨rfl, e_1874, e_1875⟩ | ⟨rfl, e_1876, e_1877⟩ | ⟨rfl, e_1878, e_1879⟩ | ⟨rfl, e_1880, e_1881⟩ | ⟨rfl, e_1882, e_1883⟩ | ⟨rfl, e_1884, e_1885⟩ | ⟨rfl, e_1886, e_1887⟩ | ⟨rfl, e_1888, e_1889⟩ | ⟨rfl, e_1890, e_1891⟩ | ⟨rfl, e_1892, e_1893⟩ | ⟨rfl, e_1894, e_1895⟩ | ⟨rfl, e_1896, e_1897⟩ | ⟨rfl, e_1898, e_1899⟩ | ⟨rfl, e_1900, e_1901⟩ | ⟨rfl, e_1902, e_1903⟩ | ⟨rfl, e_1904, e_1905⟩ | ⟨rfl, e_1906, e_1907⟩ | ⟨rfl, e_1908, e_1909⟩ | ⟨rfl, e_1910, e_1911⟩ | ⟨rfl, e_1912, e_1913⟩ | ⟨rfl, e_1914, e_1915⟩ | ⟨rfl, e_1916, e_1917⟩ | ⟨rfl, e_1918, e_1919⟩ | ⟨rfl, e_1920, e_1921⟩ | ⟨rfl, e_1922, e_1923⟩ | ⟨rfl, e_1924, e_1925⟩
    · exact absurd (e_1859.symm.trans e_1861) (distinctMessages m62.term m2.term (by decide +kernel))
    · exact absurd (e_1859.symm.trans e_1863) (distinctMessages m62.term m4.term (by decide +kernel))
    · exact absurd (e_1859.symm.trans e_1865) (distinctMessages m62.term m17.term (by decide +kernel))
    · exact absurd (e_1859.symm.trans e_1867) (distinctMessages m62.term m34.term (by decide +kernel))
    · exact absurd (e_1859.symm.trans e_1869) (distinctMessages m62.term m35.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1858.trans e_1870.symm)
    · exact absurd (e_1859.symm.trans e_1873) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_1859.symm.trans e_1875) (distinctMessages m62.term m73.term (by decide +kernel))
    · exact absurd (e_1859.symm.trans e_1877) (distinctMessages m62.term m74.term (by decide +kernel))
    · exact absurd (e_1859.symm.trans e_1879) (distinctMessages m62.term m75.term (by decide +kernel))
    · exact absurd (e_1859.symm.trans e_1881) (distinctMessages m62.term m76.term (by decide +kernel))
    · exact absurd (e_1859.symm.trans e_1883) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact absurd (e_1859.symm.trans e_1885) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1858.trans e_1886.symm)
    · exact absurd (e_1859.symm.trans e_1889) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_1859.symm.trans e_1891) (distinctMessages m62.term m74.term (by decide +kernel))
    · exact absurd (e_1859.symm.trans e_1893) (distinctMessages m62.term m75.term (by decide +kernel))
    · exact absurd (e_1859.symm.trans e_1895) (distinctMessages m62.term m76.term (by decide +kernel))
    · exact absurd (e_1859.symm.trans e_1897) (distinctMessages m62.term m2.term (by decide +kernel))
    · exact absurd (e_1859.symm.trans e_1899) (distinctMessages m62.term m4.term (by decide +kernel))
    · exact absurd (e_1859.symm.trans e_1901) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1858.trans e_1902.symm)
    · exact absurd (e_1859.symm.trans e_1905) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1858.trans e_1906.symm)
    · exact absurd (e_1859.symm.trans e_1909) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_1859.symm.trans e_1911) (distinctMessages m62.term m2.term (by decide +kernel))
    · exact absurd (e_1859.symm.trans e_1913) (distinctMessages m62.term m4.term (by decide +kernel))
    · exact absurd (e_1859.symm.trans e_1915) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1858.trans e_1916.symm)
    · exact absurd (e_1859.symm.trans e_1919) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_1859.symm.trans e_1921) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1858.trans e_1922.symm)
    · exact absurd (e_1859.symm.trans e_1925) (distinctMessages m62.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_1928, e_1929⟩ | ⟨rfl, e_1930, e_1931⟩ | ⟨rfl, e_1932, e_1933⟩ | ⟨rfl, e_1934, e_1935⟩ | ⟨rfl, e_1936, e_1937⟩ | ⟨rfl, e_1938, e_1939⟩ | ⟨rfl, e_1940, e_1941⟩ | ⟨rfl, e_1942, e_1943⟩ | ⟨rfl, e_1944, e_1945⟩ | ⟨rfl, e_1946, e_1947⟩ | ⟨rfl, e_1948, e_1949⟩ | ⟨rfl, e_1950, e_1951⟩ | ⟨rfl, e_1952, e_1953⟩ | ⟨rfl, e_1954, e_1955⟩ | ⟨rfl, e_1956, e_1957⟩ | ⟨rfl, e_1958, e_1959⟩ | ⟨rfl, e_1960, e_1961⟩ | ⟨rfl, e_1962, e_1963⟩ | ⟨rfl, e_1964, e_1965⟩ | ⟨rfl, e_1966, e_1967⟩ | ⟨rfl, e_1968, e_1969⟩ | ⟨rfl, e_1970, e_1971⟩ | ⟨rfl, e_1972, e_1973⟩ | ⟨rfl, e_1974, e_1975⟩ | ⟨rfl, e_1976, e_1977⟩ | ⟨rfl, e_1978, e_1979⟩ | ⟨rfl, e_1980, e_1981⟩ | ⟨rfl, e_1982, e_1983⟩ | ⟨rfl, e_1984, e_1985⟩ | ⟨rfl, e_1986, e_1987⟩ | ⟨rfl, e_1988, e_1989⟩ | ⟨rfl, e_1990, e_1991⟩ | ⟨rfl, e_1992, e_1993⟩
    · exact absurd (e_1927.symm.trans e_1929) (distinctMessages m63.term m2.term (by decide +kernel))
    · exact absurd (e_1927.symm.trans e_1931) (distinctMessages m63.term m4.term (by decide +kernel))
    · exact absurd (e_1927.symm.trans e_1933) (distinctMessages m63.term m17.term (by decide +kernel))
    · exact absurd (e_1927.symm.trans e_1935) (distinctMessages m63.term m34.term (by decide +kernel))
    · exact absurd (e_1927.symm.trans e_1937) (distinctMessages m63.term m35.term (by decide +kernel))
    · exact absurd (e_1927.symm.trans e_1939) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1926.trans e_1940.symm)
    · exact absurd (e_1927.symm.trans e_1943) (distinctMessages m63.term m73.term (by decide +kernel))
    · exact absurd (e_1927.symm.trans e_1945) (distinctMessages m63.term m74.term (by decide +kernel))
    · exact absurd (e_1927.symm.trans e_1947) (distinctMessages m63.term m75.term (by decide +kernel))
    · exact absurd (e_1927.symm.trans e_1949) (distinctMessages m63.term m76.term (by decide +kernel))
    · exact absurd (e_1927.symm.trans e_1951) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_1927.symm.trans e_1953) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_1927.symm.trans e_1955) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1926.trans e_1956.symm)
    · exact absurd (e_1927.symm.trans e_1959) (distinctMessages m63.term m74.term (by decide +kernel))
    · exact absurd (e_1927.symm.trans e_1961) (distinctMessages m63.term m75.term (by decide +kernel))
    · exact absurd (e_1927.symm.trans e_1963) (distinctMessages m63.term m76.term (by decide +kernel))
    · exact absurd (e_1927.symm.trans e_1965) (distinctMessages m63.term m2.term (by decide +kernel))
    · exact absurd (e_1927.symm.trans e_1967) (distinctMessages m63.term m4.term (by decide +kernel))
    · exact absurd (e_1927.symm.trans e_1969) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_1927.symm.trans e_1971) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1926.trans e_1972.symm)
    · exact absurd (e_1927.symm.trans e_1975) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1926.trans e_1976.symm)
    · exact absurd (e_1927.symm.trans e_1979) (distinctMessages m63.term m2.term (by decide +kernel))
    · exact absurd (e_1927.symm.trans e_1981) (distinctMessages m63.term m4.term (by decide +kernel))
    · exact absurd (e_1927.symm.trans e_1983) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_1927.symm.trans e_1985) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1926.trans e_1986.symm)
    · exact absurd (e_1927.symm.trans e_1989) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_1927.symm.trans e_1991) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1926.trans e_1992.symm)
  · rcases rowsA_IsType h_429 with ⟨rfl, e_1996, e_1997⟩ | ⟨rfl, e_1998, e_1999⟩ | ⟨rfl, e_2000, e_2001⟩ | ⟨rfl, e_2002, e_2003⟩ | ⟨rfl, e_2004, e_2005⟩ | ⟨rfl, e_2006, e_2007⟩ | ⟨rfl, e_2008, e_2009⟩ | ⟨rfl, e_2010, e_2011⟩ | ⟨rfl, e_2012, e_2013⟩ | ⟨rfl, e_2014, e_2015⟩ | ⟨rfl, e_2016, e_2017⟩ | ⟨rfl, e_2018, e_2019⟩ | ⟨rfl, e_2020, e_2021⟩ | ⟨rfl, e_2022, e_2023⟩ | ⟨rfl, e_2024, e_2025⟩ | ⟨rfl, e_2026, e_2027⟩ | ⟨rfl, e_2028, e_2029⟩ | ⟨rfl, e_2030, e_2031⟩ | ⟨rfl, e_2032, e_2033⟩ | ⟨rfl, e_2034, e_2035⟩ | ⟨rfl, e_2036, e_2037⟩ | ⟨rfl, e_2038, e_2039⟩ | ⟨rfl, e_2040, e_2041⟩ | ⟨rfl, e_2042, e_2043⟩ | ⟨rfl, e_2044, e_2045⟩ | ⟨rfl, e_2046, e_2047⟩ | ⟨rfl, e_2048, e_2049⟩ | ⟨rfl, e_2050, e_2051⟩ | ⟨rfl, e_2052, e_2053⟩ | ⟨rfl, e_2054, e_2055⟩ | ⟨rfl, e_2056, e_2057⟩ | ⟨rfl, e_2058, e_2059⟩ | ⟨rfl, e_2060, e_2061⟩
    · exact absurd (e_1995.symm.trans e_1997) (distinctMessages m62.term m2.term (by decide +kernel))
    · exact absurd (e_1995.symm.trans e_1999) (distinctMessages m62.term m4.term (by decide +kernel))
    · exact absurd (e_1995.symm.trans e_2001) (distinctMessages m62.term m17.term (by decide +kernel))
    · exact absurd (e_1995.symm.trans e_2003) (distinctMessages m62.term m34.term (by decide +kernel))
    · exact absurd (e_1995.symm.trans e_2005) (distinctMessages m62.term m35.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1994.trans e_2006.symm)
    · exact absurd (e_1995.symm.trans e_2009) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_1995.symm.trans e_2011) (distinctMessages m62.term m73.term (by decide +kernel))
    · exact absurd (e_1995.symm.trans e_2013) (distinctMessages m62.term m74.term (by decide +kernel))
    · exact absurd (e_1995.symm.trans e_2015) (distinctMessages m62.term m75.term (by decide +kernel))
    · exact absurd (e_1995.symm.trans e_2017) (distinctMessages m62.term m76.term (by decide +kernel))
    · exact absurd (e_1995.symm.trans e_2019) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact absurd (e_1995.symm.trans e_2021) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1994.trans e_2022.symm)
    · exact absurd (e_1995.symm.trans e_2025) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_1995.symm.trans e_2027) (distinctMessages m62.term m74.term (by decide +kernel))
    · exact absurd (e_1995.symm.trans e_2029) (distinctMessages m62.term m75.term (by decide +kernel))
    · exact absurd (e_1995.symm.trans e_2031) (distinctMessages m62.term m76.term (by decide +kernel))
    · exact absurd (e_1995.symm.trans e_2033) (distinctMessages m62.term m2.term (by decide +kernel))
    · exact absurd (e_1995.symm.trans e_2035) (distinctMessages m62.term m4.term (by decide +kernel))
    · exact absurd (e_1995.symm.trans e_2037) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1994.trans e_2038.symm)
    · exact absurd (e_1995.symm.trans e_2041) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1994.trans e_2042.symm)
    · exact absurd (e_1995.symm.trans e_2045) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_1995.symm.trans e_2047) (distinctMessages m62.term m2.term (by decide +kernel))
    · exact absurd (e_1995.symm.trans e_2049) (distinctMessages m62.term m4.term (by decide +kernel))
    · exact absurd (e_1995.symm.trans e_2051) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1994.trans e_2052.symm)
    · exact absurd (e_1995.symm.trans e_2055) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_1995.symm.trans e_2057) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_1994.trans e_2058.symm)
    · exact absurd (e_1995.symm.trans e_2061) (distinctMessages m62.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_2064, e_2065⟩ | ⟨rfl, e_2066, e_2067⟩ | ⟨rfl, e_2068, e_2069⟩ | ⟨rfl, e_2070, e_2071⟩ | ⟨rfl, e_2072, e_2073⟩ | ⟨rfl, e_2074, e_2075⟩ | ⟨rfl, e_2076, e_2077⟩ | ⟨rfl, e_2078, e_2079⟩ | ⟨rfl, e_2080, e_2081⟩ | ⟨rfl, e_2082, e_2083⟩ | ⟨rfl, e_2084, e_2085⟩ | ⟨rfl, e_2086, e_2087⟩ | ⟨rfl, e_2088, e_2089⟩ | ⟨rfl, e_2090, e_2091⟩ | ⟨rfl, e_2092, e_2093⟩ | ⟨rfl, e_2094, e_2095⟩ | ⟨rfl, e_2096, e_2097⟩ | ⟨rfl, e_2098, e_2099⟩ | ⟨rfl, e_2100, e_2101⟩ | ⟨rfl, e_2102, e_2103⟩ | ⟨rfl, e_2104, e_2105⟩ | ⟨rfl, e_2106, e_2107⟩ | ⟨rfl, e_2108, e_2109⟩ | ⟨rfl, e_2110, e_2111⟩ | ⟨rfl, e_2112, e_2113⟩ | ⟨rfl, e_2114, e_2115⟩ | ⟨rfl, e_2116, e_2117⟩ | ⟨rfl, e_2118, e_2119⟩ | ⟨rfl, e_2120, e_2121⟩ | ⟨rfl, e_2122, e_2123⟩ | ⟨rfl, e_2124, e_2125⟩ | ⟨rfl, e_2126, e_2127⟩ | ⟨rfl, e_2128, e_2129⟩
    · exact absurd (e_2063.symm.trans e_2065) (distinctMessages m63.term m2.term (by decide +kernel))
    · exact absurd (e_2063.symm.trans e_2067) (distinctMessages m63.term m4.term (by decide +kernel))
    · exact absurd (e_2063.symm.trans e_2069) (distinctMessages m63.term m17.term (by decide +kernel))
    · exact absurd (e_2063.symm.trans e_2071) (distinctMessages m63.term m34.term (by decide +kernel))
    · exact absurd (e_2063.symm.trans e_2073) (distinctMessages m63.term m35.term (by decide +kernel))
    · exact absurd (e_2063.symm.trans e_2075) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2062.trans e_2076.symm)
    · exact absurd (e_2063.symm.trans e_2079) (distinctMessages m63.term m73.term (by decide +kernel))
    · exact absurd (e_2063.symm.trans e_2081) (distinctMessages m63.term m74.term (by decide +kernel))
    · exact absurd (e_2063.symm.trans e_2083) (distinctMessages m63.term m75.term (by decide +kernel))
    · exact absurd (e_2063.symm.trans e_2085) (distinctMessages m63.term m76.term (by decide +kernel))
    · exact absurd (e_2063.symm.trans e_2087) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_2063.symm.trans e_2089) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_2063.symm.trans e_2091) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2062.trans e_2092.symm)
    · exact absurd (e_2063.symm.trans e_2095) (distinctMessages m63.term m74.term (by decide +kernel))
    · exact absurd (e_2063.symm.trans e_2097) (distinctMessages m63.term m75.term (by decide +kernel))
    · exact absurd (e_2063.symm.trans e_2099) (distinctMessages m63.term m76.term (by decide +kernel))
    · exact absurd (e_2063.symm.trans e_2101) (distinctMessages m63.term m2.term (by decide +kernel))
    · exact absurd (e_2063.symm.trans e_2103) (distinctMessages m63.term m4.term (by decide +kernel))
    · exact absurd (e_2063.symm.trans e_2105) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_2063.symm.trans e_2107) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2062.trans e_2108.symm)
    · exact absurd (e_2063.symm.trans e_2111) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2062.trans e_2112.symm)
    · exact absurd (e_2063.symm.trans e_2115) (distinctMessages m63.term m2.term (by decide +kernel))
    · exact absurd (e_2063.symm.trans e_2117) (distinctMessages m63.term m4.term (by decide +kernel))
    · exact absurd (e_2063.symm.trans e_2119) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_2063.symm.trans e_2121) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2062.trans e_2122.symm)
    · exact absurd (e_2063.symm.trans e_2125) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_2063.symm.trans e_2127) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2062.trans e_2128.symm)
  · rcases rowsA_IsType h_429 with ⟨rfl, e_2132, e_2133⟩ | ⟨rfl, e_2134, e_2135⟩ | ⟨rfl, e_2136, e_2137⟩ | ⟨rfl, e_2138, e_2139⟩ | ⟨rfl, e_2140, e_2141⟩ | ⟨rfl, e_2142, e_2143⟩ | ⟨rfl, e_2144, e_2145⟩ | ⟨rfl, e_2146, e_2147⟩ | ⟨rfl, e_2148, e_2149⟩ | ⟨rfl, e_2150, e_2151⟩ | ⟨rfl, e_2152, e_2153⟩ | ⟨rfl, e_2154, e_2155⟩ | ⟨rfl, e_2156, e_2157⟩ | ⟨rfl, e_2158, e_2159⟩ | ⟨rfl, e_2160, e_2161⟩ | ⟨rfl, e_2162, e_2163⟩ | ⟨rfl, e_2164, e_2165⟩ | ⟨rfl, e_2166, e_2167⟩ | ⟨rfl, e_2168, e_2169⟩ | ⟨rfl, e_2170, e_2171⟩ | ⟨rfl, e_2172, e_2173⟩ | ⟨rfl, e_2174, e_2175⟩ | ⟨rfl, e_2176, e_2177⟩ | ⟨rfl, e_2178, e_2179⟩ | ⟨rfl, e_2180, e_2181⟩ | ⟨rfl, e_2182, e_2183⟩ | ⟨rfl, e_2184, e_2185⟩ | ⟨rfl, e_2186, e_2187⟩ | ⟨rfl, e_2188, e_2189⟩ | ⟨rfl, e_2190, e_2191⟩ | ⟨rfl, e_2192, e_2193⟩ | ⟨rfl, e_2194, e_2195⟩ | ⟨rfl, e_2196, e_2197⟩
    · exact Msg.cls_eq_iff.mp (e_2130.trans e_2132.symm)
    · exact absurd (e_2131.symm.trans e_2135) (distinctMessages m2.term m4.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2137) (distinctMessages m2.term m17.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2139) (distinctMessages m2.term m34.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2141) (distinctMessages m2.term m35.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2143) (distinctMessages m2.term m62.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2145) (distinctMessages m2.term m63.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2147) (distinctMessages m2.term m73.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2149) (distinctMessages m2.term m74.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2151) (distinctMessages m2.term m75.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2153) (distinctMessages m2.term m76.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2155) (distinctMessages m2.term m61.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2157) (distinctMessages m2.term m61.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2159) (distinctMessages m2.term m62.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2161) (distinctMessages m2.term m63.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2163) (distinctMessages m2.term m74.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2165) (distinctMessages m2.term m75.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2167) (distinctMessages m2.term m76.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2130.trans e_2168.symm)
    · exact absurd (e_2131.symm.trans e_2171) (distinctMessages m2.term m4.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2173) (distinctMessages m2.term m61.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2175) (distinctMessages m2.term m62.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2177) (distinctMessages m2.term m63.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2179) (distinctMessages m2.term m62.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2181) (distinctMessages m2.term m63.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2130.trans e_2182.symm)
    · exact absurd (e_2131.symm.trans e_2185) (distinctMessages m2.term m4.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2187) (distinctMessages m2.term m61.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2189) (distinctMessages m2.term m62.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2191) (distinctMessages m2.term m63.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2193) (distinctMessages m2.term m61.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2195) (distinctMessages m2.term m62.term (by decide +kernel))
    · exact absurd (e_2131.symm.trans e_2197) (distinctMessages m2.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_2200, e_2201⟩ | ⟨rfl, e_2202, e_2203⟩ | ⟨rfl, e_2204, e_2205⟩ | ⟨rfl, e_2206, e_2207⟩ | ⟨rfl, e_2208, e_2209⟩ | ⟨rfl, e_2210, e_2211⟩ | ⟨rfl, e_2212, e_2213⟩ | ⟨rfl, e_2214, e_2215⟩ | ⟨rfl, e_2216, e_2217⟩ | ⟨rfl, e_2218, e_2219⟩ | ⟨rfl, e_2220, e_2221⟩ | ⟨rfl, e_2222, e_2223⟩ | ⟨rfl, e_2224, e_2225⟩ | ⟨rfl, e_2226, e_2227⟩ | ⟨rfl, e_2228, e_2229⟩ | ⟨rfl, e_2230, e_2231⟩ | ⟨rfl, e_2232, e_2233⟩ | ⟨rfl, e_2234, e_2235⟩ | ⟨rfl, e_2236, e_2237⟩ | ⟨rfl, e_2238, e_2239⟩ | ⟨rfl, e_2240, e_2241⟩ | ⟨rfl, e_2242, e_2243⟩ | ⟨rfl, e_2244, e_2245⟩ | ⟨rfl, e_2246, e_2247⟩ | ⟨rfl, e_2248, e_2249⟩ | ⟨rfl, e_2250, e_2251⟩ | ⟨rfl, e_2252, e_2253⟩ | ⟨rfl, e_2254, e_2255⟩ | ⟨rfl, e_2256, e_2257⟩ | ⟨rfl, e_2258, e_2259⟩ | ⟨rfl, e_2260, e_2261⟩ | ⟨rfl, e_2262, e_2263⟩ | ⟨rfl, e_2264, e_2265⟩
    · exact absurd (e_2199.symm.trans e_2201) (distinctMessages m4.term m2.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2198.trans e_2202.symm)
    · exact absurd (e_2199.symm.trans e_2205) (distinctMessages m4.term m17.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2207) (distinctMessages m4.term m34.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2209) (distinctMessages m4.term m35.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2211) (distinctMessages m4.term m62.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2213) (distinctMessages m4.term m63.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2215) (distinctMessages m4.term m73.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2217) (distinctMessages m4.term m74.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2219) (distinctMessages m4.term m75.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2221) (distinctMessages m4.term m76.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2223) (distinctMessages m4.term m61.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2225) (distinctMessages m4.term m61.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2227) (distinctMessages m4.term m62.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2229) (distinctMessages m4.term m63.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2231) (distinctMessages m4.term m74.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2233) (distinctMessages m4.term m75.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2235) (distinctMessages m4.term m76.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2237) (distinctMessages m4.term m2.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2198.trans e_2238.symm)
    · exact absurd (e_2199.symm.trans e_2241) (distinctMessages m4.term m61.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2243) (distinctMessages m4.term m62.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2245) (distinctMessages m4.term m63.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2247) (distinctMessages m4.term m62.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2249) (distinctMessages m4.term m63.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2251) (distinctMessages m4.term m2.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2198.trans e_2252.symm)
    · exact absurd (e_2199.symm.trans e_2255) (distinctMessages m4.term m61.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2257) (distinctMessages m4.term m62.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2259) (distinctMessages m4.term m63.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2261) (distinctMessages m4.term m61.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2263) (distinctMessages m4.term m62.term (by decide +kernel))
    · exact absurd (e_2199.symm.trans e_2265) (distinctMessages m4.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_2268, e_2269⟩ | ⟨rfl, e_2270, e_2271⟩ | ⟨rfl, e_2272, e_2273⟩ | ⟨rfl, e_2274, e_2275⟩ | ⟨rfl, e_2276, e_2277⟩ | ⟨rfl, e_2278, e_2279⟩ | ⟨rfl, e_2280, e_2281⟩ | ⟨rfl, e_2282, e_2283⟩ | ⟨rfl, e_2284, e_2285⟩ | ⟨rfl, e_2286, e_2287⟩ | ⟨rfl, e_2288, e_2289⟩ | ⟨rfl, e_2290, e_2291⟩ | ⟨rfl, e_2292, e_2293⟩ | ⟨rfl, e_2294, e_2295⟩ | ⟨rfl, e_2296, e_2297⟩ | ⟨rfl, e_2298, e_2299⟩ | ⟨rfl, e_2300, e_2301⟩ | ⟨rfl, e_2302, e_2303⟩ | ⟨rfl, e_2304, e_2305⟩ | ⟨rfl, e_2306, e_2307⟩ | ⟨rfl, e_2308, e_2309⟩ | ⟨rfl, e_2310, e_2311⟩ | ⟨rfl, e_2312, e_2313⟩ | ⟨rfl, e_2314, e_2315⟩ | ⟨rfl, e_2316, e_2317⟩ | ⟨rfl, e_2318, e_2319⟩ | ⟨rfl, e_2320, e_2321⟩ | ⟨rfl, e_2322, e_2323⟩ | ⟨rfl, e_2324, e_2325⟩ | ⟨rfl, e_2326, e_2327⟩ | ⟨rfl, e_2328, e_2329⟩ | ⟨rfl, e_2330, e_2331⟩ | ⟨rfl, e_2332, e_2333⟩
    · exact absurd (e_2267.symm.trans e_2269) (distinctMessages m61.term m2.term (by decide +kernel))
    · exact absurd (e_2267.symm.trans e_2271) (distinctMessages m61.term m4.term (by decide +kernel))
    · exact absurd (e_2267.symm.trans e_2273) (distinctMessages m61.term m17.term (by decide +kernel))
    · exact absurd (e_2267.symm.trans e_2275) (distinctMessages m61.term m34.term (by decide +kernel))
    · exact absurd (e_2267.symm.trans e_2277) (distinctMessages m61.term m35.term (by decide +kernel))
    · exact absurd (e_2267.symm.trans e_2279) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_2267.symm.trans e_2281) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact absurd (e_2267.symm.trans e_2283) (distinctMessages m61.term m73.term (by decide +kernel))
    · exact absurd (e_2267.symm.trans e_2285) (distinctMessages m61.term m74.term (by decide +kernel))
    · exact absurd (e_2267.symm.trans e_2287) (distinctMessages m61.term m75.term (by decide +kernel))
    · exact absurd (e_2267.symm.trans e_2289) (distinctMessages m61.term m76.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2266.trans e_2290.symm)
    · exact Msg.cls_eq_iff.mp (e_2266.trans e_2292.symm)
    · exact absurd (e_2267.symm.trans e_2295) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_2267.symm.trans e_2297) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact absurd (e_2267.symm.trans e_2299) (distinctMessages m61.term m74.term (by decide +kernel))
    · exact absurd (e_2267.symm.trans e_2301) (distinctMessages m61.term m75.term (by decide +kernel))
    · exact absurd (e_2267.symm.trans e_2303) (distinctMessages m61.term m76.term (by decide +kernel))
    · exact absurd (e_2267.symm.trans e_2305) (distinctMessages m61.term m2.term (by decide +kernel))
    · exact absurd (e_2267.symm.trans e_2307) (distinctMessages m61.term m4.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2266.trans e_2308.symm)
    · exact absurd (e_2267.symm.trans e_2311) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_2267.symm.trans e_2313) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact absurd (e_2267.symm.trans e_2315) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_2267.symm.trans e_2317) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact absurd (e_2267.symm.trans e_2319) (distinctMessages m61.term m2.term (by decide +kernel))
    · exact absurd (e_2267.symm.trans e_2321) (distinctMessages m61.term m4.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2266.trans e_2322.symm)
    · exact absurd (e_2267.symm.trans e_2325) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_2267.symm.trans e_2327) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2266.trans e_2328.symm)
    · exact absurd (e_2267.symm.trans e_2331) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_2267.symm.trans e_2333) (distinctMessages m61.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_2336, e_2337⟩ | ⟨rfl, e_2338, e_2339⟩ | ⟨rfl, e_2340, e_2341⟩ | ⟨rfl, e_2342, e_2343⟩ | ⟨rfl, e_2344, e_2345⟩ | ⟨rfl, e_2346, e_2347⟩ | ⟨rfl, e_2348, e_2349⟩ | ⟨rfl, e_2350, e_2351⟩ | ⟨rfl, e_2352, e_2353⟩ | ⟨rfl, e_2354, e_2355⟩ | ⟨rfl, e_2356, e_2357⟩ | ⟨rfl, e_2358, e_2359⟩ | ⟨rfl, e_2360, e_2361⟩ | ⟨rfl, e_2362, e_2363⟩ | ⟨rfl, e_2364, e_2365⟩ | ⟨rfl, e_2366, e_2367⟩ | ⟨rfl, e_2368, e_2369⟩ | ⟨rfl, e_2370, e_2371⟩ | ⟨rfl, e_2372, e_2373⟩ | ⟨rfl, e_2374, e_2375⟩ | ⟨rfl, e_2376, e_2377⟩ | ⟨rfl, e_2378, e_2379⟩ | ⟨rfl, e_2380, e_2381⟩ | ⟨rfl, e_2382, e_2383⟩ | ⟨rfl, e_2384, e_2385⟩ | ⟨rfl, e_2386, e_2387⟩ | ⟨rfl, e_2388, e_2389⟩ | ⟨rfl, e_2390, e_2391⟩ | ⟨rfl, e_2392, e_2393⟩ | ⟨rfl, e_2394, e_2395⟩ | ⟨rfl, e_2396, e_2397⟩ | ⟨rfl, e_2398, e_2399⟩ | ⟨rfl, e_2400, e_2401⟩
    · exact absurd (e_2335.symm.trans e_2337) (distinctMessages m62.term m2.term (by decide +kernel))
    · exact absurd (e_2335.symm.trans e_2339) (distinctMessages m62.term m4.term (by decide +kernel))
    · exact absurd (e_2335.symm.trans e_2341) (distinctMessages m62.term m17.term (by decide +kernel))
    · exact absurd (e_2335.symm.trans e_2343) (distinctMessages m62.term m34.term (by decide +kernel))
    · exact absurd (e_2335.symm.trans e_2345) (distinctMessages m62.term m35.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2334.trans e_2346.symm)
    · exact absurd (e_2335.symm.trans e_2349) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_2335.symm.trans e_2351) (distinctMessages m62.term m73.term (by decide +kernel))
    · exact absurd (e_2335.symm.trans e_2353) (distinctMessages m62.term m74.term (by decide +kernel))
    · exact absurd (e_2335.symm.trans e_2355) (distinctMessages m62.term m75.term (by decide +kernel))
    · exact absurd (e_2335.symm.trans e_2357) (distinctMessages m62.term m76.term (by decide +kernel))
    · exact absurd (e_2335.symm.trans e_2359) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact absurd (e_2335.symm.trans e_2361) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2334.trans e_2362.symm)
    · exact absurd (e_2335.symm.trans e_2365) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_2335.symm.trans e_2367) (distinctMessages m62.term m74.term (by decide +kernel))
    · exact absurd (e_2335.symm.trans e_2369) (distinctMessages m62.term m75.term (by decide +kernel))
    · exact absurd (e_2335.symm.trans e_2371) (distinctMessages m62.term m76.term (by decide +kernel))
    · exact absurd (e_2335.symm.trans e_2373) (distinctMessages m62.term m2.term (by decide +kernel))
    · exact absurd (e_2335.symm.trans e_2375) (distinctMessages m62.term m4.term (by decide +kernel))
    · exact absurd (e_2335.symm.trans e_2377) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2334.trans e_2378.symm)
    · exact absurd (e_2335.symm.trans e_2381) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2334.trans e_2382.symm)
    · exact absurd (e_2335.symm.trans e_2385) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_2335.symm.trans e_2387) (distinctMessages m62.term m2.term (by decide +kernel))
    · exact absurd (e_2335.symm.trans e_2389) (distinctMessages m62.term m4.term (by decide +kernel))
    · exact absurd (e_2335.symm.trans e_2391) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2334.trans e_2392.symm)
    · exact absurd (e_2335.symm.trans e_2395) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_2335.symm.trans e_2397) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2334.trans e_2398.symm)
    · exact absurd (e_2335.symm.trans e_2401) (distinctMessages m62.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_2404, e_2405⟩ | ⟨rfl, e_2406, e_2407⟩ | ⟨rfl, e_2408, e_2409⟩ | ⟨rfl, e_2410, e_2411⟩ | ⟨rfl, e_2412, e_2413⟩ | ⟨rfl, e_2414, e_2415⟩ | ⟨rfl, e_2416, e_2417⟩ | ⟨rfl, e_2418, e_2419⟩ | ⟨rfl, e_2420, e_2421⟩ | ⟨rfl, e_2422, e_2423⟩ | ⟨rfl, e_2424, e_2425⟩ | ⟨rfl, e_2426, e_2427⟩ | ⟨rfl, e_2428, e_2429⟩ | ⟨rfl, e_2430, e_2431⟩ | ⟨rfl, e_2432, e_2433⟩ | ⟨rfl, e_2434, e_2435⟩ | ⟨rfl, e_2436, e_2437⟩ | ⟨rfl, e_2438, e_2439⟩ | ⟨rfl, e_2440, e_2441⟩ | ⟨rfl, e_2442, e_2443⟩ | ⟨rfl, e_2444, e_2445⟩ | ⟨rfl, e_2446, e_2447⟩ | ⟨rfl, e_2448, e_2449⟩ | ⟨rfl, e_2450, e_2451⟩ | ⟨rfl, e_2452, e_2453⟩ | ⟨rfl, e_2454, e_2455⟩ | ⟨rfl, e_2456, e_2457⟩ | ⟨rfl, e_2458, e_2459⟩ | ⟨rfl, e_2460, e_2461⟩ | ⟨rfl, e_2462, e_2463⟩ | ⟨rfl, e_2464, e_2465⟩ | ⟨rfl, e_2466, e_2467⟩ | ⟨rfl, e_2468, e_2469⟩
    · exact absurd (e_2403.symm.trans e_2405) (distinctMessages m63.term m2.term (by decide +kernel))
    · exact absurd (e_2403.symm.trans e_2407) (distinctMessages m63.term m4.term (by decide +kernel))
    · exact absurd (e_2403.symm.trans e_2409) (distinctMessages m63.term m17.term (by decide +kernel))
    · exact absurd (e_2403.symm.trans e_2411) (distinctMessages m63.term m34.term (by decide +kernel))
    · exact absurd (e_2403.symm.trans e_2413) (distinctMessages m63.term m35.term (by decide +kernel))
    · exact absurd (e_2403.symm.trans e_2415) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2402.trans e_2416.symm)
    · exact absurd (e_2403.symm.trans e_2419) (distinctMessages m63.term m73.term (by decide +kernel))
    · exact absurd (e_2403.symm.trans e_2421) (distinctMessages m63.term m74.term (by decide +kernel))
    · exact absurd (e_2403.symm.trans e_2423) (distinctMessages m63.term m75.term (by decide +kernel))
    · exact absurd (e_2403.symm.trans e_2425) (distinctMessages m63.term m76.term (by decide +kernel))
    · exact absurd (e_2403.symm.trans e_2427) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_2403.symm.trans e_2429) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_2403.symm.trans e_2431) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2402.trans e_2432.symm)
    · exact absurd (e_2403.symm.trans e_2435) (distinctMessages m63.term m74.term (by decide +kernel))
    · exact absurd (e_2403.symm.trans e_2437) (distinctMessages m63.term m75.term (by decide +kernel))
    · exact absurd (e_2403.symm.trans e_2439) (distinctMessages m63.term m76.term (by decide +kernel))
    · exact absurd (e_2403.symm.trans e_2441) (distinctMessages m63.term m2.term (by decide +kernel))
    · exact absurd (e_2403.symm.trans e_2443) (distinctMessages m63.term m4.term (by decide +kernel))
    · exact absurd (e_2403.symm.trans e_2445) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_2403.symm.trans e_2447) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2402.trans e_2448.symm)
    · exact absurd (e_2403.symm.trans e_2451) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2402.trans e_2452.symm)
    · exact absurd (e_2403.symm.trans e_2455) (distinctMessages m63.term m2.term (by decide +kernel))
    · exact absurd (e_2403.symm.trans e_2457) (distinctMessages m63.term m4.term (by decide +kernel))
    · exact absurd (e_2403.symm.trans e_2459) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_2403.symm.trans e_2461) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2402.trans e_2462.symm)
    · exact absurd (e_2403.symm.trans e_2465) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_2403.symm.trans e_2467) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2402.trans e_2468.symm)
  · rcases rowsA_IsType h_429 with ⟨rfl, e_2472, e_2473⟩ | ⟨rfl, e_2474, e_2475⟩ | ⟨rfl, e_2476, e_2477⟩ | ⟨rfl, e_2478, e_2479⟩ | ⟨rfl, e_2480, e_2481⟩ | ⟨rfl, e_2482, e_2483⟩ | ⟨rfl, e_2484, e_2485⟩ | ⟨rfl, e_2486, e_2487⟩ | ⟨rfl, e_2488, e_2489⟩ | ⟨rfl, e_2490, e_2491⟩ | ⟨rfl, e_2492, e_2493⟩ | ⟨rfl, e_2494, e_2495⟩ | ⟨rfl, e_2496, e_2497⟩ | ⟨rfl, e_2498, e_2499⟩ | ⟨rfl, e_2500, e_2501⟩ | ⟨rfl, e_2502, e_2503⟩ | ⟨rfl, e_2504, e_2505⟩ | ⟨rfl, e_2506, e_2507⟩ | ⟨rfl, e_2508, e_2509⟩ | ⟨rfl, e_2510, e_2511⟩ | ⟨rfl, e_2512, e_2513⟩ | ⟨rfl, e_2514, e_2515⟩ | ⟨rfl, e_2516, e_2517⟩ | ⟨rfl, e_2518, e_2519⟩ | ⟨rfl, e_2520, e_2521⟩ | ⟨rfl, e_2522, e_2523⟩ | ⟨rfl, e_2524, e_2525⟩ | ⟨rfl, e_2526, e_2527⟩ | ⟨rfl, e_2528, e_2529⟩ | ⟨rfl, e_2530, e_2531⟩ | ⟨rfl, e_2532, e_2533⟩ | ⟨rfl, e_2534, e_2535⟩ | ⟨rfl, e_2536, e_2537⟩
    · exact absurd (e_2471.symm.trans e_2473) (distinctMessages m61.term m2.term (by decide +kernel))
    · exact absurd (e_2471.symm.trans e_2475) (distinctMessages m61.term m4.term (by decide +kernel))
    · exact absurd (e_2471.symm.trans e_2477) (distinctMessages m61.term m17.term (by decide +kernel))
    · exact absurd (e_2471.symm.trans e_2479) (distinctMessages m61.term m34.term (by decide +kernel))
    · exact absurd (e_2471.symm.trans e_2481) (distinctMessages m61.term m35.term (by decide +kernel))
    · exact absurd (e_2471.symm.trans e_2483) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_2471.symm.trans e_2485) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact absurd (e_2471.symm.trans e_2487) (distinctMessages m61.term m73.term (by decide +kernel))
    · exact absurd (e_2471.symm.trans e_2489) (distinctMessages m61.term m74.term (by decide +kernel))
    · exact absurd (e_2471.symm.trans e_2491) (distinctMessages m61.term m75.term (by decide +kernel))
    · exact absurd (e_2471.symm.trans e_2493) (distinctMessages m61.term m76.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2470.trans e_2494.symm)
    · exact Msg.cls_eq_iff.mp (e_2470.trans e_2496.symm)
    · exact absurd (e_2471.symm.trans e_2499) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_2471.symm.trans e_2501) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact absurd (e_2471.symm.trans e_2503) (distinctMessages m61.term m74.term (by decide +kernel))
    · exact absurd (e_2471.symm.trans e_2505) (distinctMessages m61.term m75.term (by decide +kernel))
    · exact absurd (e_2471.symm.trans e_2507) (distinctMessages m61.term m76.term (by decide +kernel))
    · exact absurd (e_2471.symm.trans e_2509) (distinctMessages m61.term m2.term (by decide +kernel))
    · exact absurd (e_2471.symm.trans e_2511) (distinctMessages m61.term m4.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2470.trans e_2512.symm)
    · exact absurd (e_2471.symm.trans e_2515) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_2471.symm.trans e_2517) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact absurd (e_2471.symm.trans e_2519) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_2471.symm.trans e_2521) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact absurd (e_2471.symm.trans e_2523) (distinctMessages m61.term m2.term (by decide +kernel))
    · exact absurd (e_2471.symm.trans e_2525) (distinctMessages m61.term m4.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2470.trans e_2526.symm)
    · exact absurd (e_2471.symm.trans e_2529) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_2471.symm.trans e_2531) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2470.trans e_2532.symm)
    · exact absurd (e_2471.symm.trans e_2535) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_2471.symm.trans e_2537) (distinctMessages m61.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_2540, e_2541⟩ | ⟨rfl, e_2542, e_2543⟩ | ⟨rfl, e_2544, e_2545⟩ | ⟨rfl, e_2546, e_2547⟩ | ⟨rfl, e_2548, e_2549⟩ | ⟨rfl, e_2550, e_2551⟩ | ⟨rfl, e_2552, e_2553⟩ | ⟨rfl, e_2554, e_2555⟩ | ⟨rfl, e_2556, e_2557⟩ | ⟨rfl, e_2558, e_2559⟩ | ⟨rfl, e_2560, e_2561⟩ | ⟨rfl, e_2562, e_2563⟩ | ⟨rfl, e_2564, e_2565⟩ | ⟨rfl, e_2566, e_2567⟩ | ⟨rfl, e_2568, e_2569⟩ | ⟨rfl, e_2570, e_2571⟩ | ⟨rfl, e_2572, e_2573⟩ | ⟨rfl, e_2574, e_2575⟩ | ⟨rfl, e_2576, e_2577⟩ | ⟨rfl, e_2578, e_2579⟩ | ⟨rfl, e_2580, e_2581⟩ | ⟨rfl, e_2582, e_2583⟩ | ⟨rfl, e_2584, e_2585⟩ | ⟨rfl, e_2586, e_2587⟩ | ⟨rfl, e_2588, e_2589⟩ | ⟨rfl, e_2590, e_2591⟩ | ⟨rfl, e_2592, e_2593⟩ | ⟨rfl, e_2594, e_2595⟩ | ⟨rfl, e_2596, e_2597⟩ | ⟨rfl, e_2598, e_2599⟩ | ⟨rfl, e_2600, e_2601⟩ | ⟨rfl, e_2602, e_2603⟩ | ⟨rfl, e_2604, e_2605⟩
    · exact absurd (e_2539.symm.trans e_2541) (distinctMessages m62.term m2.term (by decide +kernel))
    · exact absurd (e_2539.symm.trans e_2543) (distinctMessages m62.term m4.term (by decide +kernel))
    · exact absurd (e_2539.symm.trans e_2545) (distinctMessages m62.term m17.term (by decide +kernel))
    · exact absurd (e_2539.symm.trans e_2547) (distinctMessages m62.term m34.term (by decide +kernel))
    · exact absurd (e_2539.symm.trans e_2549) (distinctMessages m62.term m35.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2538.trans e_2550.symm)
    · exact absurd (e_2539.symm.trans e_2553) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_2539.symm.trans e_2555) (distinctMessages m62.term m73.term (by decide +kernel))
    · exact absurd (e_2539.symm.trans e_2557) (distinctMessages m62.term m74.term (by decide +kernel))
    · exact absurd (e_2539.symm.trans e_2559) (distinctMessages m62.term m75.term (by decide +kernel))
    · exact absurd (e_2539.symm.trans e_2561) (distinctMessages m62.term m76.term (by decide +kernel))
    · exact absurd (e_2539.symm.trans e_2563) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact absurd (e_2539.symm.trans e_2565) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2538.trans e_2566.symm)
    · exact absurd (e_2539.symm.trans e_2569) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_2539.symm.trans e_2571) (distinctMessages m62.term m74.term (by decide +kernel))
    · exact absurd (e_2539.symm.trans e_2573) (distinctMessages m62.term m75.term (by decide +kernel))
    · exact absurd (e_2539.symm.trans e_2575) (distinctMessages m62.term m76.term (by decide +kernel))
    · exact absurd (e_2539.symm.trans e_2577) (distinctMessages m62.term m2.term (by decide +kernel))
    · exact absurd (e_2539.symm.trans e_2579) (distinctMessages m62.term m4.term (by decide +kernel))
    · exact absurd (e_2539.symm.trans e_2581) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2538.trans e_2582.symm)
    · exact absurd (e_2539.symm.trans e_2585) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2538.trans e_2586.symm)
    · exact absurd (e_2539.symm.trans e_2589) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_2539.symm.trans e_2591) (distinctMessages m62.term m2.term (by decide +kernel))
    · exact absurd (e_2539.symm.trans e_2593) (distinctMessages m62.term m4.term (by decide +kernel))
    · exact absurd (e_2539.symm.trans e_2595) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2538.trans e_2596.symm)
    · exact absurd (e_2539.symm.trans e_2599) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_2539.symm.trans e_2601) (distinctMessages m62.term m61.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2538.trans e_2602.symm)
    · exact absurd (e_2539.symm.trans e_2605) (distinctMessages m62.term m63.term (by decide +kernel))
  · rcases rowsA_IsType h_429 with ⟨rfl, e_2608, e_2609⟩ | ⟨rfl, e_2610, e_2611⟩ | ⟨rfl, e_2612, e_2613⟩ | ⟨rfl, e_2614, e_2615⟩ | ⟨rfl, e_2616, e_2617⟩ | ⟨rfl, e_2618, e_2619⟩ | ⟨rfl, e_2620, e_2621⟩ | ⟨rfl, e_2622, e_2623⟩ | ⟨rfl, e_2624, e_2625⟩ | ⟨rfl, e_2626, e_2627⟩ | ⟨rfl, e_2628, e_2629⟩ | ⟨rfl, e_2630, e_2631⟩ | ⟨rfl, e_2632, e_2633⟩ | ⟨rfl, e_2634, e_2635⟩ | ⟨rfl, e_2636, e_2637⟩ | ⟨rfl, e_2638, e_2639⟩ | ⟨rfl, e_2640, e_2641⟩ | ⟨rfl, e_2642, e_2643⟩ | ⟨rfl, e_2644, e_2645⟩ | ⟨rfl, e_2646, e_2647⟩ | ⟨rfl, e_2648, e_2649⟩ | ⟨rfl, e_2650, e_2651⟩ | ⟨rfl, e_2652, e_2653⟩ | ⟨rfl, e_2654, e_2655⟩ | ⟨rfl, e_2656, e_2657⟩ | ⟨rfl, e_2658, e_2659⟩ | ⟨rfl, e_2660, e_2661⟩ | ⟨rfl, e_2662, e_2663⟩ | ⟨rfl, e_2664, e_2665⟩ | ⟨rfl, e_2666, e_2667⟩ | ⟨rfl, e_2668, e_2669⟩ | ⟨rfl, e_2670, e_2671⟩ | ⟨rfl, e_2672, e_2673⟩
    · exact absurd (e_2607.symm.trans e_2609) (distinctMessages m63.term m2.term (by decide +kernel))
    · exact absurd (e_2607.symm.trans e_2611) (distinctMessages m63.term m4.term (by decide +kernel))
    · exact absurd (e_2607.symm.trans e_2613) (distinctMessages m63.term m17.term (by decide +kernel))
    · exact absurd (e_2607.symm.trans e_2615) (distinctMessages m63.term m34.term (by decide +kernel))
    · exact absurd (e_2607.symm.trans e_2617) (distinctMessages m63.term m35.term (by decide +kernel))
    · exact absurd (e_2607.symm.trans e_2619) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2606.trans e_2620.symm)
    · exact absurd (e_2607.symm.trans e_2623) (distinctMessages m63.term m73.term (by decide +kernel))
    · exact absurd (e_2607.symm.trans e_2625) (distinctMessages m63.term m74.term (by decide +kernel))
    · exact absurd (e_2607.symm.trans e_2627) (distinctMessages m63.term m75.term (by decide +kernel))
    · exact absurd (e_2607.symm.trans e_2629) (distinctMessages m63.term m76.term (by decide +kernel))
    · exact absurd (e_2607.symm.trans e_2631) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_2607.symm.trans e_2633) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_2607.symm.trans e_2635) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2606.trans e_2636.symm)
    · exact absurd (e_2607.symm.trans e_2639) (distinctMessages m63.term m74.term (by decide +kernel))
    · exact absurd (e_2607.symm.trans e_2641) (distinctMessages m63.term m75.term (by decide +kernel))
    · exact absurd (e_2607.symm.trans e_2643) (distinctMessages m63.term m76.term (by decide +kernel))
    · exact absurd (e_2607.symm.trans e_2645) (distinctMessages m63.term m2.term (by decide +kernel))
    · exact absurd (e_2607.symm.trans e_2647) (distinctMessages m63.term m4.term (by decide +kernel))
    · exact absurd (e_2607.symm.trans e_2649) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_2607.symm.trans e_2651) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2606.trans e_2652.symm)
    · exact absurd (e_2607.symm.trans e_2655) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2606.trans e_2656.symm)
    · exact absurd (e_2607.symm.trans e_2659) (distinctMessages m63.term m2.term (by decide +kernel))
    · exact absurd (e_2607.symm.trans e_2661) (distinctMessages m63.term m4.term (by decide +kernel))
    · exact absurd (e_2607.symm.trans e_2663) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_2607.symm.trans e_2665) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2606.trans e_2666.symm)
    · exact absurd (e_2607.symm.trans e_2669) (distinctMessages m63.term m61.term (by decide +kernel))
    · exact absurd (e_2607.symm.trans e_2671) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_2606.trans e_2672.symm)

private theorem law_SingleKeyPerName : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.SingleKeyPerName.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (msg_ltk1 : Message), InDomain sourceTheory.sig .msg msg_ltk1 → (∀ (msg_ltk2 : Message), InDomain sourceTheory.sig .msg msg_ltk2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "KeyGen" [cls msg_A, cls msg_ltk1] time_i) ∧ (observed "KeyGen" [cls msg_A, cls msg_ltk2] time_j)) → (time_i = time_j)))))))
  intro x_2674 _ x_2675 _ x_2676 _ t_2677 t_2678
  rintro ⟨h_2679, h_2680⟩
  rcases rowsA_KeyGen h_2679 with ⟨rfl, e_2681, e_2682⟩ | ⟨rfl, e_2707, e_2708⟩ | ⟨rfl, e_2733, e_2734⟩ | ⟨rfl, e_2759, e_2760⟩ | ⟨rfl, e_2785, e_2786⟩ | ⟨rfl, e_2811, e_2812⟩ | ⟨rfl, e_2837, e_2838⟩ | ⟨rfl, e_2863, e_2864⟩ | ⟨rfl, e_2889, e_2890⟩ | ⟨rfl, e_2915, e_2916⟩ | ⟨rfl, e_2941, e_2942⟩ | ⟨rfl, e_2967, e_2968⟩
  · rcases rowsA_KeyGen h_2680 with ⟨rfl, e_2683, e_2684⟩ | ⟨rfl, e_2685, e_2686⟩ | ⟨rfl, e_2687, e_2688⟩ | ⟨rfl, e_2689, e_2690⟩ | ⟨rfl, e_2691, e_2692⟩ | ⟨rfl, e_2693, e_2694⟩ | ⟨rfl, e_2695, e_2696⟩ | ⟨rfl, e_2697, e_2698⟩ | ⟨rfl, e_2699, e_2700⟩ | ⟨rfl, e_2701, e_2702⟩ | ⟨rfl, e_2703, e_2704⟩ | ⟨rfl, e_2705, e_2706⟩
    · decide
    · exact absurd (e_2681.symm.trans e_2685) (distinctMessages m17.term m62.term (by decide +kernel))
    · exact absurd (e_2681.symm.trans e_2687) (distinctMessages m17.term m63.term (by decide +kernel))
    · exact absurd (e_2681.symm.trans e_2689) (distinctMessages m17.term m2.term (by decide +kernel))
    · exact absurd (e_2681.symm.trans e_2691) (distinctMessages m17.term m4.term (by decide +kernel))
    · exact absurd (e_2681.symm.trans e_2693) (distinctMessages m17.term m34.term (by decide +kernel))
    · exact absurd (e_2681.symm.trans e_2695) (distinctMessages m17.term m35.term (by decide +kernel))
    · exact absurd (e_2681.symm.trans e_2697) (distinctMessages m17.term m73.term (by decide +kernel))
    · exact absurd (e_2681.symm.trans e_2699) (distinctMessages m17.term m74.term (by decide +kernel))
    · exact absurd (e_2681.symm.trans e_2701) (distinctMessages m17.term m75.term (by decide +kernel))
    · exact absurd (e_2681.symm.trans e_2703) (distinctMessages m17.term m76.term (by decide +kernel))
    · exact absurd (e_2681.symm.trans e_2705) (distinctMessages m17.term m61.term (by decide +kernel))
  · rcases rowsA_KeyGen h_2680 with ⟨rfl, e_2709, e_2710⟩ | ⟨rfl, e_2711, e_2712⟩ | ⟨rfl, e_2713, e_2714⟩ | ⟨rfl, e_2715, e_2716⟩ | ⟨rfl, e_2717, e_2718⟩ | ⟨rfl, e_2719, e_2720⟩ | ⟨rfl, e_2721, e_2722⟩ | ⟨rfl, e_2723, e_2724⟩ | ⟨rfl, e_2725, e_2726⟩ | ⟨rfl, e_2727, e_2728⟩ | ⟨rfl, e_2729, e_2730⟩ | ⟨rfl, e_2731, e_2732⟩
    · exact absurd (e_2707.symm.trans e_2709) (distinctMessages m62.term m17.term (by decide +kernel))
    · decide
    · exact absurd (e_2707.symm.trans e_2713) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_2707.symm.trans e_2715) (distinctMessages m62.term m2.term (by decide +kernel))
    · exact absurd (e_2707.symm.trans e_2717) (distinctMessages m62.term m4.term (by decide +kernel))
    · exact absurd (e_2707.symm.trans e_2719) (distinctMessages m62.term m34.term (by decide +kernel))
    · exact absurd (e_2707.symm.trans e_2721) (distinctMessages m62.term m35.term (by decide +kernel))
    · exact absurd (e_2707.symm.trans e_2723) (distinctMessages m62.term m73.term (by decide +kernel))
    · exact absurd (e_2707.symm.trans e_2725) (distinctMessages m62.term m74.term (by decide +kernel))
    · exact absurd (e_2707.symm.trans e_2727) (distinctMessages m62.term m75.term (by decide +kernel))
    · exact absurd (e_2707.symm.trans e_2729) (distinctMessages m62.term m76.term (by decide +kernel))
    · exact absurd (e_2707.symm.trans e_2731) (distinctMessages m62.term m61.term (by decide +kernel))
  · rcases rowsA_KeyGen h_2680 with ⟨rfl, e_2735, e_2736⟩ | ⟨rfl, e_2737, e_2738⟩ | ⟨rfl, e_2739, e_2740⟩ | ⟨rfl, e_2741, e_2742⟩ | ⟨rfl, e_2743, e_2744⟩ | ⟨rfl, e_2745, e_2746⟩ | ⟨rfl, e_2747, e_2748⟩ | ⟨rfl, e_2749, e_2750⟩ | ⟨rfl, e_2751, e_2752⟩ | ⟨rfl, e_2753, e_2754⟩ | ⟨rfl, e_2755, e_2756⟩ | ⟨rfl, e_2757, e_2758⟩
    · exact absurd (e_2733.symm.trans e_2735) (distinctMessages m63.term m17.term (by decide +kernel))
    · exact absurd (e_2733.symm.trans e_2737) (distinctMessages m63.term m62.term (by decide +kernel))
    · decide
    · exact absurd (e_2733.symm.trans e_2741) (distinctMessages m63.term m2.term (by decide +kernel))
    · exact absurd (e_2733.symm.trans e_2743) (distinctMessages m63.term m4.term (by decide +kernel))
    · exact absurd (e_2733.symm.trans e_2745) (distinctMessages m63.term m34.term (by decide +kernel))
    · exact absurd (e_2733.symm.trans e_2747) (distinctMessages m63.term m35.term (by decide +kernel))
    · exact absurd (e_2733.symm.trans e_2749) (distinctMessages m63.term m73.term (by decide +kernel))
    · exact absurd (e_2733.symm.trans e_2751) (distinctMessages m63.term m74.term (by decide +kernel))
    · exact absurd (e_2733.symm.trans e_2753) (distinctMessages m63.term m75.term (by decide +kernel))
    · exact absurd (e_2733.symm.trans e_2755) (distinctMessages m63.term m76.term (by decide +kernel))
    · exact absurd (e_2733.symm.trans e_2757) (distinctMessages m63.term m61.term (by decide +kernel))
  · rcases rowsA_KeyGen h_2680 with ⟨rfl, e_2761, e_2762⟩ | ⟨rfl, e_2763, e_2764⟩ | ⟨rfl, e_2765, e_2766⟩ | ⟨rfl, e_2767, e_2768⟩ | ⟨rfl, e_2769, e_2770⟩ | ⟨rfl, e_2771, e_2772⟩ | ⟨rfl, e_2773, e_2774⟩ | ⟨rfl, e_2775, e_2776⟩ | ⟨rfl, e_2777, e_2778⟩ | ⟨rfl, e_2779, e_2780⟩ | ⟨rfl, e_2781, e_2782⟩ | ⟨rfl, e_2783, e_2784⟩
    · exact absurd (e_2759.symm.trans e_2761) (distinctMessages m2.term m17.term (by decide +kernel))
    · exact absurd (e_2759.symm.trans e_2763) (distinctMessages m2.term m62.term (by decide +kernel))
    · exact absurd (e_2759.symm.trans e_2765) (distinctMessages m2.term m63.term (by decide +kernel))
    · decide
    · exact absurd (e_2759.symm.trans e_2769) (distinctMessages m2.term m4.term (by decide +kernel))
    · exact absurd (e_2759.symm.trans e_2771) (distinctMessages m2.term m34.term (by decide +kernel))
    · exact absurd (e_2759.symm.trans e_2773) (distinctMessages m2.term m35.term (by decide +kernel))
    · exact absurd (e_2759.symm.trans e_2775) (distinctMessages m2.term m73.term (by decide +kernel))
    · exact absurd (e_2759.symm.trans e_2777) (distinctMessages m2.term m74.term (by decide +kernel))
    · exact absurd (e_2759.symm.trans e_2779) (distinctMessages m2.term m75.term (by decide +kernel))
    · exact absurd (e_2759.symm.trans e_2781) (distinctMessages m2.term m76.term (by decide +kernel))
    · exact absurd (e_2759.symm.trans e_2783) (distinctMessages m2.term m61.term (by decide +kernel))
  · rcases rowsA_KeyGen h_2680 with ⟨rfl, e_2787, e_2788⟩ | ⟨rfl, e_2789, e_2790⟩ | ⟨rfl, e_2791, e_2792⟩ | ⟨rfl, e_2793, e_2794⟩ | ⟨rfl, e_2795, e_2796⟩ | ⟨rfl, e_2797, e_2798⟩ | ⟨rfl, e_2799, e_2800⟩ | ⟨rfl, e_2801, e_2802⟩ | ⟨rfl, e_2803, e_2804⟩ | ⟨rfl, e_2805, e_2806⟩ | ⟨rfl, e_2807, e_2808⟩ | ⟨rfl, e_2809, e_2810⟩
    · exact absurd (e_2785.symm.trans e_2787) (distinctMessages m4.term m17.term (by decide +kernel))
    · exact absurd (e_2785.symm.trans e_2789) (distinctMessages m4.term m62.term (by decide +kernel))
    · exact absurd (e_2785.symm.trans e_2791) (distinctMessages m4.term m63.term (by decide +kernel))
    · exact absurd (e_2785.symm.trans e_2793) (distinctMessages m4.term m2.term (by decide +kernel))
    · decide
    · exact absurd (e_2785.symm.trans e_2797) (distinctMessages m4.term m34.term (by decide +kernel))
    · exact absurd (e_2785.symm.trans e_2799) (distinctMessages m4.term m35.term (by decide +kernel))
    · exact absurd (e_2785.symm.trans e_2801) (distinctMessages m4.term m73.term (by decide +kernel))
    · exact absurd (e_2785.symm.trans e_2803) (distinctMessages m4.term m74.term (by decide +kernel))
    · exact absurd (e_2785.symm.trans e_2805) (distinctMessages m4.term m75.term (by decide +kernel))
    · exact absurd (e_2785.symm.trans e_2807) (distinctMessages m4.term m76.term (by decide +kernel))
    · exact absurd (e_2785.symm.trans e_2809) (distinctMessages m4.term m61.term (by decide +kernel))
  · rcases rowsA_KeyGen h_2680 with ⟨rfl, e_2813, e_2814⟩ | ⟨rfl, e_2815, e_2816⟩ | ⟨rfl, e_2817, e_2818⟩ | ⟨rfl, e_2819, e_2820⟩ | ⟨rfl, e_2821, e_2822⟩ | ⟨rfl, e_2823, e_2824⟩ | ⟨rfl, e_2825, e_2826⟩ | ⟨rfl, e_2827, e_2828⟩ | ⟨rfl, e_2829, e_2830⟩ | ⟨rfl, e_2831, e_2832⟩ | ⟨rfl, e_2833, e_2834⟩ | ⟨rfl, e_2835, e_2836⟩
    · exact absurd (e_2811.symm.trans e_2813) (distinctMessages m34.term m17.term (by decide +kernel))
    · exact absurd (e_2811.symm.trans e_2815) (distinctMessages m34.term m62.term (by decide +kernel))
    · exact absurd (e_2811.symm.trans e_2817) (distinctMessages m34.term m63.term (by decide +kernel))
    · exact absurd (e_2811.symm.trans e_2819) (distinctMessages m34.term m2.term (by decide +kernel))
    · exact absurd (e_2811.symm.trans e_2821) (distinctMessages m34.term m4.term (by decide +kernel))
    · decide
    · exact absurd (e_2811.symm.trans e_2825) (distinctMessages m34.term m35.term (by decide +kernel))
    · exact absurd (e_2811.symm.trans e_2827) (distinctMessages m34.term m73.term (by decide +kernel))
    · exact absurd (e_2811.symm.trans e_2829) (distinctMessages m34.term m74.term (by decide +kernel))
    · exact absurd (e_2811.symm.trans e_2831) (distinctMessages m34.term m75.term (by decide +kernel))
    · exact absurd (e_2811.symm.trans e_2833) (distinctMessages m34.term m76.term (by decide +kernel))
    · exact absurd (e_2811.symm.trans e_2835) (distinctMessages m34.term m61.term (by decide +kernel))
  · rcases rowsA_KeyGen h_2680 with ⟨rfl, e_2839, e_2840⟩ | ⟨rfl, e_2841, e_2842⟩ | ⟨rfl, e_2843, e_2844⟩ | ⟨rfl, e_2845, e_2846⟩ | ⟨rfl, e_2847, e_2848⟩ | ⟨rfl, e_2849, e_2850⟩ | ⟨rfl, e_2851, e_2852⟩ | ⟨rfl, e_2853, e_2854⟩ | ⟨rfl, e_2855, e_2856⟩ | ⟨rfl, e_2857, e_2858⟩ | ⟨rfl, e_2859, e_2860⟩ | ⟨rfl, e_2861, e_2862⟩
    · exact absurd (e_2837.symm.trans e_2839) (distinctMessages m35.term m17.term (by decide +kernel))
    · exact absurd (e_2837.symm.trans e_2841) (distinctMessages m35.term m62.term (by decide +kernel))
    · exact absurd (e_2837.symm.trans e_2843) (distinctMessages m35.term m63.term (by decide +kernel))
    · exact absurd (e_2837.symm.trans e_2845) (distinctMessages m35.term m2.term (by decide +kernel))
    · exact absurd (e_2837.symm.trans e_2847) (distinctMessages m35.term m4.term (by decide +kernel))
    · exact absurd (e_2837.symm.trans e_2849) (distinctMessages m35.term m34.term (by decide +kernel))
    · decide
    · exact absurd (e_2837.symm.trans e_2853) (distinctMessages m35.term m73.term (by decide +kernel))
    · exact absurd (e_2837.symm.trans e_2855) (distinctMessages m35.term m74.term (by decide +kernel))
    · exact absurd (e_2837.symm.trans e_2857) (distinctMessages m35.term m75.term (by decide +kernel))
    · exact absurd (e_2837.symm.trans e_2859) (distinctMessages m35.term m76.term (by decide +kernel))
    · exact absurd (e_2837.symm.trans e_2861) (distinctMessages m35.term m61.term (by decide +kernel))
  · rcases rowsA_KeyGen h_2680 with ⟨rfl, e_2865, e_2866⟩ | ⟨rfl, e_2867, e_2868⟩ | ⟨rfl, e_2869, e_2870⟩ | ⟨rfl, e_2871, e_2872⟩ | ⟨rfl, e_2873, e_2874⟩ | ⟨rfl, e_2875, e_2876⟩ | ⟨rfl, e_2877, e_2878⟩ | ⟨rfl, e_2879, e_2880⟩ | ⟨rfl, e_2881, e_2882⟩ | ⟨rfl, e_2883, e_2884⟩ | ⟨rfl, e_2885, e_2886⟩ | ⟨rfl, e_2887, e_2888⟩
    · exact absurd (e_2863.symm.trans e_2865) (distinctMessages m73.term m17.term (by decide +kernel))
    · exact absurd (e_2863.symm.trans e_2867) (distinctMessages m73.term m62.term (by decide +kernel))
    · exact absurd (e_2863.symm.trans e_2869) (distinctMessages m73.term m63.term (by decide +kernel))
    · exact absurd (e_2863.symm.trans e_2871) (distinctMessages m73.term m2.term (by decide +kernel))
    · exact absurd (e_2863.symm.trans e_2873) (distinctMessages m73.term m4.term (by decide +kernel))
    · exact absurd (e_2863.symm.trans e_2875) (distinctMessages m73.term m34.term (by decide +kernel))
    · exact absurd (e_2863.symm.trans e_2877) (distinctMessages m73.term m35.term (by decide +kernel))
    · decide
    · exact absurd (e_2863.symm.trans e_2881) (distinctMessages m73.term m74.term (by decide +kernel))
    · exact absurd (e_2863.symm.trans e_2883) (distinctMessages m73.term m75.term (by decide +kernel))
    · exact absurd (e_2863.symm.trans e_2885) (distinctMessages m73.term m76.term (by decide +kernel))
    · exact absurd (e_2863.symm.trans e_2887) (distinctMessages m73.term m61.term (by decide +kernel))
  · rcases rowsA_KeyGen h_2680 with ⟨rfl, e_2891, e_2892⟩ | ⟨rfl, e_2893, e_2894⟩ | ⟨rfl, e_2895, e_2896⟩ | ⟨rfl, e_2897, e_2898⟩ | ⟨rfl, e_2899, e_2900⟩ | ⟨rfl, e_2901, e_2902⟩ | ⟨rfl, e_2903, e_2904⟩ | ⟨rfl, e_2905, e_2906⟩ | ⟨rfl, e_2907, e_2908⟩ | ⟨rfl, e_2909, e_2910⟩ | ⟨rfl, e_2911, e_2912⟩ | ⟨rfl, e_2913, e_2914⟩
    · exact absurd (e_2889.symm.trans e_2891) (distinctMessages m74.term m17.term (by decide +kernel))
    · exact absurd (e_2889.symm.trans e_2893) (distinctMessages m74.term m62.term (by decide +kernel))
    · exact absurd (e_2889.symm.trans e_2895) (distinctMessages m74.term m63.term (by decide +kernel))
    · exact absurd (e_2889.symm.trans e_2897) (distinctMessages m74.term m2.term (by decide +kernel))
    · exact absurd (e_2889.symm.trans e_2899) (distinctMessages m74.term m4.term (by decide +kernel))
    · exact absurd (e_2889.symm.trans e_2901) (distinctMessages m74.term m34.term (by decide +kernel))
    · exact absurd (e_2889.symm.trans e_2903) (distinctMessages m74.term m35.term (by decide +kernel))
    · exact absurd (e_2889.symm.trans e_2905) (distinctMessages m74.term m73.term (by decide +kernel))
    · decide
    · exact absurd (e_2889.symm.trans e_2909) (distinctMessages m74.term m75.term (by decide +kernel))
    · exact absurd (e_2889.symm.trans e_2911) (distinctMessages m74.term m76.term (by decide +kernel))
    · exact absurd (e_2889.symm.trans e_2913) (distinctMessages m74.term m61.term (by decide +kernel))
  · rcases rowsA_KeyGen h_2680 with ⟨rfl, e_2917, e_2918⟩ | ⟨rfl, e_2919, e_2920⟩ | ⟨rfl, e_2921, e_2922⟩ | ⟨rfl, e_2923, e_2924⟩ | ⟨rfl, e_2925, e_2926⟩ | ⟨rfl, e_2927, e_2928⟩ | ⟨rfl, e_2929, e_2930⟩ | ⟨rfl, e_2931, e_2932⟩ | ⟨rfl, e_2933, e_2934⟩ | ⟨rfl, e_2935, e_2936⟩ | ⟨rfl, e_2937, e_2938⟩ | ⟨rfl, e_2939, e_2940⟩
    · exact absurd (e_2915.symm.trans e_2917) (distinctMessages m75.term m17.term (by decide +kernel))
    · exact absurd (e_2915.symm.trans e_2919) (distinctMessages m75.term m62.term (by decide +kernel))
    · exact absurd (e_2915.symm.trans e_2921) (distinctMessages m75.term m63.term (by decide +kernel))
    · exact absurd (e_2915.symm.trans e_2923) (distinctMessages m75.term m2.term (by decide +kernel))
    · exact absurd (e_2915.symm.trans e_2925) (distinctMessages m75.term m4.term (by decide +kernel))
    · exact absurd (e_2915.symm.trans e_2927) (distinctMessages m75.term m34.term (by decide +kernel))
    · exact absurd (e_2915.symm.trans e_2929) (distinctMessages m75.term m35.term (by decide +kernel))
    · exact absurd (e_2915.symm.trans e_2931) (distinctMessages m75.term m73.term (by decide +kernel))
    · exact absurd (e_2915.symm.trans e_2933) (distinctMessages m75.term m74.term (by decide +kernel))
    · decide
    · exact absurd (e_2915.symm.trans e_2937) (distinctMessages m75.term m76.term (by decide +kernel))
    · exact absurd (e_2915.symm.trans e_2939) (distinctMessages m75.term m61.term (by decide +kernel))
  · rcases rowsA_KeyGen h_2680 with ⟨rfl, e_2943, e_2944⟩ | ⟨rfl, e_2945, e_2946⟩ | ⟨rfl, e_2947, e_2948⟩ | ⟨rfl, e_2949, e_2950⟩ | ⟨rfl, e_2951, e_2952⟩ | ⟨rfl, e_2953, e_2954⟩ | ⟨rfl, e_2955, e_2956⟩ | ⟨rfl, e_2957, e_2958⟩ | ⟨rfl, e_2959, e_2960⟩ | ⟨rfl, e_2961, e_2962⟩ | ⟨rfl, e_2963, e_2964⟩ | ⟨rfl, e_2965, e_2966⟩
    · exact absurd (e_2941.symm.trans e_2943) (distinctMessages m76.term m17.term (by decide +kernel))
    · exact absurd (e_2941.symm.trans e_2945) (distinctMessages m76.term m62.term (by decide +kernel))
    · exact absurd (e_2941.symm.trans e_2947) (distinctMessages m76.term m63.term (by decide +kernel))
    · exact absurd (e_2941.symm.trans e_2949) (distinctMessages m76.term m2.term (by decide +kernel))
    · exact absurd (e_2941.symm.trans e_2951) (distinctMessages m76.term m4.term (by decide +kernel))
    · exact absurd (e_2941.symm.trans e_2953) (distinctMessages m76.term m34.term (by decide +kernel))
    · exact absurd (e_2941.symm.trans e_2955) (distinctMessages m76.term m35.term (by decide +kernel))
    · exact absurd (e_2941.symm.trans e_2957) (distinctMessages m76.term m73.term (by decide +kernel))
    · exact absurd (e_2941.symm.trans e_2959) (distinctMessages m76.term m74.term (by decide +kernel))
    · exact absurd (e_2941.symm.trans e_2961) (distinctMessages m76.term m75.term (by decide +kernel))
    · decide
    · exact absurd (e_2941.symm.trans e_2965) (distinctMessages m76.term m61.term (by decide +kernel))
  · rcases rowsA_KeyGen h_2680 with ⟨rfl, e_2969, e_2970⟩ | ⟨rfl, e_2971, e_2972⟩ | ⟨rfl, e_2973, e_2974⟩ | ⟨rfl, e_2975, e_2976⟩ | ⟨rfl, e_2977, e_2978⟩ | ⟨rfl, e_2979, e_2980⟩ | ⟨rfl, e_2981, e_2982⟩ | ⟨rfl, e_2983, e_2984⟩ | ⟨rfl, e_2985, e_2986⟩ | ⟨rfl, e_2987, e_2988⟩ | ⟨rfl, e_2989, e_2990⟩ | ⟨rfl, e_2991, e_2992⟩
    · exact absurd (e_2967.symm.trans e_2969) (distinctMessages m61.term m17.term (by decide +kernel))
    · exact absurd (e_2967.symm.trans e_2971) (distinctMessages m61.term m62.term (by decide +kernel))
    · exact absurd (e_2967.symm.trans e_2973) (distinctMessages m61.term m63.term (by decide +kernel))
    · exact absurd (e_2967.symm.trans e_2975) (distinctMessages m61.term m2.term (by decide +kernel))
    · exact absurd (e_2967.symm.trans e_2977) (distinctMessages m61.term m4.term (by decide +kernel))
    · exact absurd (e_2967.symm.trans e_2979) (distinctMessages m61.term m34.term (by decide +kernel))
    · exact absurd (e_2967.symm.trans e_2981) (distinctMessages m61.term m35.term (by decide +kernel))
    · exact absurd (e_2967.symm.trans e_2983) (distinctMessages m61.term m73.term (by decide +kernel))
    · exact absurd (e_2967.symm.trans e_2985) (distinctMessages m61.term m74.term (by decide +kernel))
    · exact absurd (e_2967.symm.trans e_2987) (distinctMessages m61.term m75.term (by decide +kernel))
    · exact absurd (e_2967.symm.trans e_2989) (distinctMessages m61.term m76.term (by decide +kernel))
    · decide

private theorem law_Naming_Structure : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.Naming_Structure.deep := by
  intro θ _
  change (∀ (msg_zone : Message), InDomain sourceTheory.sig .msg msg_zone → (∀ (msg_name : Message), InDomain sourceTheory.sig .msg msg_name → (∀ (time_i : Rat), ((observed "NameInZone" [cls msg_zone, cls msg_name] time_i) → (((EqE sourceTheory.sig.equations msg_zone m13.term) ∧ (EqE sourceTheory.sig.equations msg_name m233.term)) ∨ ((EqE sourceTheory.sig.equations msg_zone m43.term) ∧ (EqE sourceTheory.sig.equations msg_name m233.term)))))))
  intro x_2993 _ x_2994 _ t_2995
  rintro h_2996
  exact (absent (steps := witness) (f := _) (by rfl) h_2996).elim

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

theorem proof : RHINE_Protocol_NSDI23_Revision.Attack_Fresh_Case_1 := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  change (∃ (msg_epoch : Message), InDomain sourceTheory.sig .msg msg_epoch ∧ (∃ (msg_childzone : Message), InDomain sourceTheory.sig .msg msg_childzone ∧ (∃ (msg_P : Message), InDomain sourceTheory.sig .msg msg_P ∧ (∃ (msg_C_0 : Message), InDomain sourceTheory.sig .msg msg_C_0 ∧ (∃ (msg_C : Message), InDomain sourceTheory.sig .msg msg_C ∧ (∃ (msg_zskC_0 : Message), InDomain sourceTheory.sig .msg msg_zskC_0 ∧ (∃ (msg_zskC : Message), InDomain sourceTheory.sig .msg msg_zskC ∧ (∃ (msg_CA : Message), InDomain sourceTheory.sig .msg msg_CA ∧ (∃ (msg_L1 : Message), InDomain sourceTheory.sig .msg msg_L1 ∧ (∃ (msg_L2 : Message), InDomain sourceTheory.sig .msg msg_L2 ∧ (∃ (time_i1 : Rat), (∃ (time_i2 : Rat), (∃ (time_j : Rat), ((observed "ChildKeyRegistered" [cls msg_epoch, cls msg_childzone, cls msg_P, cls msg_C_0, cls (.app "pk" [msg_zskC_0])] time_i1) ∧ ((observed "ChildZoneDelegated" [cls msg_epoch, cls msg_childzone, cls msg_P, cls msg_C, cls msg_zskC, cls msg_CA, cls msg_L1, cls msg_L2] time_i2) ∧ ((time_i1 < time_i2) ∧ ((¬ (EqE sourceTheory.sig.equations msg_zskC msg_zskC_0)) ∧ ((observed "Compromised" [cls msg_P] time_j) ∧ (¬ (∃ (time_k1 : Rat), (∃ (time_k2 : Rat), (∃ (time_k3 : Rat), ((observed "Compromised" [cls msg_CA] time_k1) ∧ ((observed "Compromised" [cls msg_L1] time_k2) ∧ (observed "Compromised" [cls msg_L2] time_k3)))))))))))))))))))))))))
  refine ⟨m32.term, m32.built, m43.term, m43.built, m4.term, m4.built, m73.term, m73.built, m2.term, m2.built, m44.term, m44.built, m59.term, m59.built, m61.term, m61.built, m62.term, m62.built, m63.term, m63.built, 33, 198, 19, ?_⟩
  refine ⟨?_, ?_⟩
  · exact (hasAction_sound (i := 32) (rep := rep) («as» := witness) (name := "ChildKeyRegistered") (args := [m32.term, m43.term, m4.term, m73.term, (.app "pk" [m44.term])]) (by decide +kernel))
  · refine ⟨?_, ?_⟩
    · exact (hasAction_sound (i := 197) (rep := rep) («as» := witness) (name := "ChildZoneDelegated") (args := [m32.term, m43.term, m4.term, m2.term, m59.term, m61.term, m62.term, m63.term]) (by decide +kernel))
    · refine ⟨?_, ?_⟩
      · decide
      · refine ⟨?_, ?_⟩
        · intro h_2997
          exact absurd (Msg.cls_eq_iff.mpr h_2997) (distinctMessages m59.term m44.term (by decide +kernel))
        · refine ⟨?_, ?_⟩
          · exact (hasAction_sound (i := 18) (rep := rep) («as» := witness) (name := "Compromised") (args := [m4.term]) (by decide +kernel))
          · rintro ⟨t_2999, t_3000, t_3001, ⟨h_3002, ⟨h_3003, h_3004⟩⟩⟩
            rcases rowsA_Compromised h_3002 with ⟨rfl, e_3005⟩ | ⟨rfl, e_3006⟩
            · exact absurd e_3005 (distinctMessages m61.term m4.term (by decide +kernel))
            · exact absurd e_3006 (distinctMessages m61.term m4.term (by decide +kernel))

#tamarin_check_axioms proof

end RHINE_Protocol_NSDI23_Revision.Attack_Fresh_Case_1
