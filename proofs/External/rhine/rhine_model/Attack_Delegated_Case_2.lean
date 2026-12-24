import TamarinDyLean.ProtocolProofs.GroundSingle
import External.rhine.rhine_model.Trace
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace RHINE_Protocol_NSDI23_Revision.Attack_Delegated_Case_2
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
private def m104 : Value sourceTheory.sig := .pub "?zone"
private def m105 : Value sourceTheory.sig := .pub "$L2.2"
private def m106 : Value sourceTheory.sig := .app "pair" [m104, m78] (by decide)
private def m107 : Value sourceTheory.sig := .pub "$L1.2"
private def m108 : Value sourceTheory.sig := .app "pair" [m105, m106] (by decide)
private def m109 : Value sourceTheory.sig := .pub "$CA.2"
private def m110 : Value sourceTheory.sig := .app "pair" [m107, m108] (by decide)
private def m111 : Value sourceTheory.sig := .app "pair" [m109, m110] (by decide)
private def m112 : Value sourceTheory.sig := .app "pair" [m32, m111] (by decide)
private def m113 : Value sourceTheory.sig := .app "pair" [m107, m112] (by decide)
private def m114 : Value sourceTheory.sig := .app "h" [m113] (by decide)
private def m115 : Value sourceTheory.sig := .fresh 30
private def m116 : Value sourceTheory.sig := .app "pair" [m85, m114] (by decide)
private def m117 : Value sourceTheory.sig := .app "pair" [m105, m112] (by decide)
private def m118 : Value sourceTheory.sig := .app "h" [m117] (by decide)
private def m119 : Value sourceTheory.sig := .fresh 35
private def m120 : Value sourceTheory.sig := .app "pair" [m85, m118] (by decide)
private def m121 : Value sourceTheory.sig := .app "sign" [m116, m115] (by decide)
private def m122 : Value sourceTheory.sig := .app "sign" [m120, m119] (by decide)
private def m123 : Value sourceTheory.sig := .app "pair" [m121, m122] (by decide)
private def m124 : Value sourceTheory.sig := .app "pair" [m112, m123] (by decide)
private def m125 : Value sourceTheory.sig := .pub "DTAdd"
private def m126 : Value sourceTheory.sig := .app "pair" [m107, m124] (by decide)
private def m127 : Value sourceTheory.sig := .fresh 25
private def m128 : Value sourceTheory.sig := .app "pair" [m125, m126] (by decide)
private def m129 : Value sourceTheory.sig := .app "sign" [m128, m127] (by decide)
private def m130 : Value sourceTheory.sig := .app "pair" [m128, m129] (by decide)
private def m131 : Value sourceTheory.sig := .app "pair" [m107, m130] (by decide)
private def m132 : Value sourceTheory.sig := .app "pk" [m127] (by decide)
private def m133 : Value sourceTheory.sig := .app "pk" [m115] (by decide)
private def m134 : Value sourceTheory.sig := .app "pk" [m119] (by decide)
private def m135 : Value sourceTheory.sig := .pub "NameQuery"
private def m136 : Value sourceTheory.sig := .fresh 85
private def m137 : Value sourceTheory.sig := .pub "NameX"
private def m138 : Value sourceTheory.sig := .app "name" [m137] (by decide)
private def m139 : Value sourceTheory.sig := .app "pair" [m136, m138] (by decide)
private def m140 : Value sourceTheory.sig := .app "pair" [m135, m139] (by decide)
private def m141 : Value sourceTheory.sig := .pub "T1"
private def m142 : Value sourceTheory.sig := .pub "k"
private def m143 : Value sourceTheory.sig := .app "epoch" [m141] (by decide)
private def m144 : Value sourceTheory.sig := .app "pair" [m43, m138] (by decide)
private def m145 : Value sourceTheory.sig := .app "pair" [m143, m144] (by decide)
private def m146 : Value sourceTheory.sig := .app "pk" [m142] (by decide)
private def m147 : Value sourceTheory.sig := .app "pair" [m146, m55] (by decide)
private def m148 : Value sourceTheory.sig := .app "pair" [m2, m147] (by decide)
private def m149 : Value sourceTheory.sig := .app "pair" [m43, m148] (by decide)
private def m150 : Value sourceTheory.sig := .app "pair" [m14, m149] (by decide)
private def m151 : Value sourceTheory.sig := .app "pair" [m150, m58] (by decide)
private def m152 : Value sourceTheory.sig := .app "h" [m150] (by decide)
private def m153 : Value sourceTheory.sig := .app "pair" [m152, m27] (by decide)
private def m154 : Value sourceTheory.sig := .app "pair" [m43, m153] (by decide)
private def m155 : Value sourceTheory.sig := .app "pair" [m11, m154] (by decide)
private def m156 : Value sourceTheory.sig := .app "pair" [m155, m143] (by decide)
private def m157 : Value sourceTheory.sig := .app "sign" [m145, m142] (by decide)
private def m158 : Value sourceTheory.sig := .app "pair" [m143, m157] (by decide)
private def m159 : Value sourceTheory.sig := .pub "RRecord"
private def m160 : Value sourceTheory.sig := .app "pair" [m43, m158] (by decide)
private def m161 : Value sourceTheory.sig := .app "sign" [m151, m46] (by decide)
private def m162 : Value sourceTheory.sig := .app "pair" [m151, m161] (by decide)
private def m163 : Value sourceTheory.sig := .app "sign" [m156, m48] (by decide)
private def m164 : Value sourceTheory.sig := .app "sign" [m156, m50] (by decide)
private def m165 : Value sourceTheory.sig := .app "pair" [m163, m164] (by decide)
private def m166 : Value sourceTheory.sig := .app "pair" [m155, m165] (by decide)
private def m167 : Value sourceTheory.sig := .pub "DSPSet"
private def m168 : Value sourceTheory.sig := .app "pair" [m143, m166] (by decide)
private def m169 : Value sourceTheory.sig := .app "pair" [m33, m162] (by decide)
private def m170 : Value sourceTheory.sig := .app "pair" [m167, m168] (by decide)
private def m171 : Value sourceTheory.sig := .pub "RoA"
private def m172 : Value sourceTheory.sig := .app "pair" [m169, m170] (by decide)
private def m173 : Value sourceTheory.sig := .app "pair" [m159, m160] (by decide)
private def m174 : Value sourceTheory.sig := .app "pair" [m171, m172] (by decide)
private def m175 : Value sourceTheory.sig := .app "pair" [m173, m174] (by decide)
private def m176 : Value sourceTheory.sig := .pub "NameResponse"
private def m177 : Value sourceTheory.sig := .app "pair" [m136, m175] (by decide)
private def m178 : Value sourceTheory.sig := .app "pair" [m176, m177] (by decide)
private def m179 : Value sourceTheory.sig := .app "verify" [m129, m128, m132] (by decide)
private def m180 : Value sourceTheory.sig := .app "true" [] (by decide)
private def m181 : Value sourceTheory.sig := .app "verify" [m121, m116, m133] (by decide)
private def m182 : Value sourceTheory.sig := .app "verify" [m122, m120, m134] (by decide)
private def m183 : Value sourceTheory.sig := .app "verify" [m75, m74, m47] (by decide)
private def m184 : Value sourceTheory.sig := .app "verify" [m98, m87, m49] (by decide)
private def m185 : Value sourceTheory.sig := .app "verify" [m96, m90, m51] (by decide)
private def m186 : Value sourceTheory.sig := .app "verify" [m95, m94, m49] (by decide)
private def m187 : Value sourceTheory.sig := .app "verify" [m157, m145, m146] (by decide)
private def m188 : Value sourceTheory.sig := .app "verify" [m161, m151, m47] (by decide)
private def m189 : Value sourceTheory.sig := .app "verify" [m163, m156, m49] (by decide)
private def m190 : Value sourceTheory.sig := .app "verify" [m164, m156, m51] (by decide)
private def m191 : Value sourceTheory.sig := .pub "Role_Zone"
private def m192 : Value sourceTheory.sig := .pub "Role_CA"
private def m193 : Value sourceTheory.sig := .pub "Role_Logger"
private def m194 : Value sourceTheory.sig := .pub "$C"
private def m195 : Value sourceTheory.sig := .pub "Child_Init"
private def m196 : Value sourceTheory.sig := .app "pair" [m195, m53] (by decide)
private def m197 : Value sourceTheory.sig := .pub "Parent_Init"
private def m198 : Value sourceTheory.sig := .pub "DT_Global_Init_Log"
private def m199 : Value sourceTheory.sig := .app "pair" [m195, m44] (by decide)
private def m200 : Value sourceTheory.sig := .pub "Child_Key_Registered"
private def m201 : Value sourceTheory.sig := .app "pair" [m200, m43] (by decide)
private def m202 : Value sourceTheory.sig := .pub "Fake_RCert"
private def m203 : Value sourceTheory.sig := .pub "DT_Aggregate_T0"
private def m204 : Value sourceTheory.sig := .pub "Child_Accept"
private def m205 : Value sourceTheory.sig := .app "pair" [m204, m32] (by decide)
private def m206 : Value sourceTheory.sig := .pub "User_Receive_Verify"
private def m207 : Value sourceTheory.sig := .app "pair" [m206, m143] (by decide)
private def m208 : Value sourceTheory.sig := .pub "$U"
private def m209 : Value sourceTheory.sig := .pub "T2"
private def m210 : Value sourceTheory.sig := .app "epoch" [m209] (by decide)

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
    publicName sourceTheory "?zone",
    construct sourceTheory "pair" [m104, m78] (by decide +kernel),
    construct sourceTheory "pair" [m105, m106] (by decide +kernel),
    construct sourceTheory "pair" [m107, m108] (by decide +kernel),
    construct sourceTheory "pair" [m109, m110] (by decide +kernel),
    construct sourceTheory "pair" [m32, m111] (by decide +kernel),
    construct sourceTheory "pair" [m107, m112] (by decide +kernel),
    construct sourceTheory "h" [m113] (by decide +kernel),
    construct sourceTheory "pair" [m85, m114] (by decide +kernel),
    observe sourceTheory m115,
    construct sourceTheory "sign" [m116, m115] (by decide +kernel),
    construct sourceTheory "pair" [m105, m112] (by decide +kernel),
    construct sourceTheory "h" [m117] (by decide +kernel),
    construct sourceTheory "pair" [m85, m118] (by decide +kernel),
    observe sourceTheory m119,
    construct sourceTheory "sign" [m120, m119] (by decide +kernel),
    construct sourceTheory "pair" [m121, m122] (by decide +kernel),
    construct sourceTheory "pair" [m112, m123] (by decide +kernel),
    construct sourceTheory "pair" [m107, m124] (by decide +kernel),
    construct sourceTheory "pair" [m125, m126] (by decide +kernel),
    observe sourceTheory m127,
    construct sourceTheory "sign" [m128, m127] (by decide +kernel),
    construct sourceTheory "pair" [m128, m129] (by decide +kernel),
    construct sourceTheory "pair" [m107, m130] (by decide +kernel),
    send sourceTheory m131,
    -- DT_Aggregate_T0_New
    GroundBindings.protocolStep sourceTheory 34 (by decide) {
        messages := [("att1", m121), ("att2", m122), ("htbs", m78), ("htbsP", m22), ("lreq_sig", m129), ("pkCA", m132), ("pkL1", m133), ("pkL2", m134), ("zone", m104)],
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
    -- User_Query_X
    GroundBindings.protocolStep sourceTheory 41 (by decide) {
        fresh := [("qid", 85)],
        publicNames := [("U", "$U")] },
    observe sourceTheory m140,
    construct sourceTheory "snd" [m140] (by decide +kernel),
    construct sourceTheory "fst" [m140] (by decide +kernel),
    construct sourceTheory "fst" [m139] (by decide +kernel),
    publicName sourceTheory "T1",
    construct sourceTheory "epoch" [m141] (by decide +kernel),
    publicName sourceTheory "NameX",
    construct sourceTheory "name" [m137] (by decide +kernel),
    publicName sourceTheory "nil",
    construct sourceTheory "zone" [m24] (by decide +kernel),
    publicName sourceTheory "k",
    construct sourceTheory "pk" [m142] (by decide +kernel),
    construct sourceTheory "pair" [m43, m138] (by decide +kernel),
    construct sourceTheory "pair" [m143, m144] (by decide +kernel),
    construct sourceTheory "sign" [m145, m142] (by decide +kernel),
    construct sourceTheory "pair" [m146, m55] (by decide +kernel),
    construct sourceTheory "pair" [m2, m147] (by decide +kernel),
    construct sourceTheory "pair" [m43, m148] (by decide +kernel),
    construct sourceTheory "pair" [m14, m149] (by decide +kernel),
    construct sourceTheory "pair" [m150, m58] (by decide +kernel),
    construct sourceTheory "sign" [m151, m46] (by decide +kernel),
    construct sourceTheory "h" [m150] (by decide +kernel),
    publicName sourceTheory "DSum",
    publicName sourceTheory "Delegations",
    construct sourceTheory "pair" [m25, m25] (by decide +kernel),
    construct sourceTheory "pair" [m23, m26] (by decide +kernel),
    construct sourceTheory "pair" [m152, m27] (by decide +kernel),
    construct sourceTheory "pair" [m43, m153] (by decide +kernel),
    construct sourceTheory "pair" [m11, m154] (by decide +kernel),
    construct sourceTheory "pair" [m155, m143] (by decide +kernel),
    construct sourceTheory "sign" [m156, m48] (by decide +kernel),
    construct sourceTheory "sign" [m156, m50] (by decide +kernel),
    publicName sourceTheory "RRecord",
    construct sourceTheory "pair" [m143, m157] (by decide +kernel),
    construct sourceTheory "pair" [m43, m158] (by decide +kernel),
    construct sourceTheory "pair" [m159, m160] (by decide +kernel),
    publicName sourceTheory "RoA",
    construct sourceTheory "pair" [m151, m161] (by decide +kernel),
    construct sourceTheory "pair" [m33, m162] (by decide +kernel),
    publicName sourceTheory "DSPSet",
    construct sourceTheory "pair" [m163, m164] (by decide +kernel),
    construct sourceTheory "pair" [m155, m165] (by decide +kernel),
    construct sourceTheory "pair" [m143, m166] (by decide +kernel),
    construct sourceTheory "pair" [m167, m168] (by decide +kernel),
    construct sourceTheory "pair" [m169, m170] (by decide +kernel),
    construct sourceTheory "pair" [m171, m172] (by decide +kernel),
    publicName sourceTheory "NameResponse",
    construct sourceTheory "pair" [m173, m174] (by decide +kernel),
    construct sourceTheory "pair" [m136, m175] (by decide +kernel),
    construct sourceTheory "pair" [m176, m177] (by decide +kernel),
    send sourceTheory m178,
    construct sourceTheory "pk" [m46] (by decide +kernel),
    construct sourceTheory "pk" [m48] (by decide +kernel),
    construct sourceTheory "pk" [m50] (by decide +kernel),
    -- User_Receive_Verify
    GroundBindings.protocolStep sourceTheory 42 (by decide) {
        fresh := [("qid", 85)],
        messages := [("dlgt1", m25), ("dlgt2", m25), ("dsp_sig1", m163), ("dsp_sig2", m164), ("epoch", m143), ("htbs", m152), ("pkCA", m47), ("pkL1", m49), ("pkL2", m51), ("qname", m138), ("rcert_sig", m161), ("rsig", m157), ("zone", m43), ("zpk", m146)],
        publicNames := [("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("U", "$U"), ("Z", "$C.1")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_ChildZoneDelegated {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ChildZoneDelegated" xs q) :
    (q = 134 ∧ xs = [cls m32.term, cls m43.term, cls m4.term, cls m2.term, cls m53.term, cls m55.term, cls m56.term, cls m57.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(134, [m32.term, m43.term, m4.term, m2.term, m53.term, m55.term, m56.term, m57.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Compromised {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Compromised" xs q) :
    (q = 13 ∧ xs = [cls m56.term]) ∨
    (q = 16 ∧ xs = [cls m57.term]) ∨
    (q = 27 ∧ xs = [cls m107.term]) ∨
    (q = 28 ∧ xs = [cls m105.term]) ∨
    (q = 29 ∧ xs = [cls m109.term]) ∨
    (q = 30 ∧ xs = [cls m56.term]) ∨
    (q = 31 ∧ xs = [cls m57.term]) ∨
    (q = 44 ∧ xs = [cls m55.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(13, [m56.term]), (16, [m57.term]), (27, [m107.term]), (28, [m105.term]), (29, [m109.term]), (30, [m56.term]), (31, [m57.term]), (44, [m55.term])] at hr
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
    (q = 132 ∧ xs = [cls m179.term, cls m180.term]) ∨
    (q = 132 ∧ xs = [cls m181.term, cls m180.term]) ∨
    (q = 132 ∧ xs = [cls m182.term, cls m180.term]) ∨
    (q = 134 ∧ xs = [cls m183.term, cls m180.term]) ∨
    (q = 134 ∧ xs = [cls m184.term, cls m180.term]) ∨
    (q = 134 ∧ xs = [cls m185.term, cls m180.term]) ∨
    (q = 134 ∧ xs = [cls m186.term, cls m180.term]) ∨
    (q = 134 ∧ xs = [cls m91.term, cls m91.term]) ∨
    (q = 134 ∧ xs = [cls m78.term, cls m78.term]) ∨
    (q = 192 ∧ xs = [cls m187.term, cls m180.term]) ∨
    (q = 192 ∧ xs = [cls m188.term, cls m180.term]) ∨
    (q = 192 ∧ xs = [cls m189.term, cls m180.term]) ∨
    (q = 192 ∧ xs = [cls m190.term, cls m180.term]) ∨
    (q = 192 ∧ xs = [cls m152.term, cls m152.term]) ∨
    (q = 192 ∧ xs = [cls m25.term, cls m25.term]) ∨
    (q = 192 ∧ xs = [cls m25.term, cls m25.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(132, [m179.term, m180.term]), (132, [m181.term, m180.term]), (132, [m182.term, m180.term]), (134, [m183.term, m180.term]), (134, [m184.term, m180.term]), (134, [m185.term, m180.term]), (134, [m186.term, m180.term]), (134, [m91.term, m91.term]), (134, [m78.term, m78.term]), (192, [m187.term, m180.term]), (192, [m188.term, m180.term]), (192, [m189.term, m180.term]), (192, [m190.term, m180.term]), (192, [m152.term, m152.term]), (192, [m25.term, m25.term]), (192, [m25.term, m25.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))))))))))))

private theorem possibilities_IsType {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "IsType" xs q) :
    (q = 18 ∧ xs = [cls m191.term, cls m2.term]) ∨
    (q = 35 ∧ xs = [cls m191.term, cls m4.term]) ∨
    (q = 35 ∧ xs = [cls m192.term, cls m17.term]) ∨
    (q = 35 ∧ xs = [cls m193.term, cls m34.term]) ∨
    (q = 35 ∧ xs = [cls m193.term, cls m35.term]) ∨
    (q = 38 ∧ xs = [cls m191.term, cls m194.term]) ∨
    (q = 45 ∧ xs = [cls m192.term, cls m55.term]) ∨
    (q = 45 ∧ xs = [cls m193.term, cls m56.term]) ∨
    (q = 45 ∧ xs = [cls m193.term, cls m57.term]) ∨
    (q = 46 ∧ xs = [cls m192.term, cls m55.term]) ∨
    (q = 46 ∧ xs = [cls m193.term, cls m56.term]) ∨
    (q = 46 ∧ xs = [cls m193.term, cls m57.term]) ∨
    (q = 132 ∧ xs = [cls m192.term, cls m109.term]) ∨
    (q = 132 ∧ xs = [cls m193.term, cls m107.term]) ∨
    (q = 132 ∧ xs = [cls m193.term, cls m105.term]) ∨
    (q = 192 ∧ xs = [cls m191.term, cls m2.term]) ∨
    (q = 192 ∧ xs = [cls m192.term, cls m55.term]) ∨
    (q = 192 ∧ xs = [cls m193.term, cls m56.term]) ∨
    (q = 192 ∧ xs = [cls m193.term, cls m57.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(18, [m191.term, m2.term]), (35, [m191.term, m4.term]), (35, [m192.term, m17.term]), (35, [m193.term, m34.term]), (35, [m193.term, m35.term]), (38, [m191.term, m194.term]), (45, [m192.term, m55.term]), (45, [m193.term, m56.term]), (45, [m193.term, m57.term]), (46, [m192.term, m55.term]), (46, [m193.term, m56.term]), (46, [m193.term, m57.term]), (132, [m192.term, m109.term]), (132, [m193.term, m107.term]), (132, [m193.term, m105.term]), (192, [m191.term, m2.term]), (192, [m192.term, m55.term]), (192, [m193.term, m56.term]), (192, [m193.term, m57.term])] at hr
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

private theorem possibilities_KeyGen {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "KeyGen" xs q) :
    (q = 10 ∧ xs = [cls m17.term, cls m38.term]) ∨
    (q = 12 ∧ xs = [cls m56.term, cls m48.term]) ∨
    (q = 15 ∧ xs = [cls m57.term, cls m50.term]) ∨
    (q = 18 ∧ xs = [cls m2.term, cls m53.term]) ∨
    (q = 20 ∧ xs = [cls m109.term, cls m127.term]) ∨
    (q = 22 ∧ xs = [cls m107.term, cls m115.term]) ∨
    (q = 24 ∧ xs = [cls m105.term, cls m119.term]) ∨
    (q = 26 ∧ xs = [cls m34.term, cls m7.term]) ∨
    (q = 33 ∧ xs = [cls m35.term, cls m9.term]) ∨
    (q = 38 ∧ xs = [cls m194.term, cls m44.term]) ∨
    (q = 43 ∧ xs = [cls m55.term, cls m46.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(10, [m17.term, m38.term]), (12, [m56.term, m48.term]), (15, [m57.term, m50.term]), (18, [m2.term, m53.term]), (20, [m109.term, m127.term]), (22, [m107.term, m115.term]), (24, [m105.term, m119.term]), (26, [m34.term, m7.term]), (33, [m35.term, m9.term]), (38, [m194.term, m44.term]), (43, [m55.term, m46.term])] at hr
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
    (q = 192 ∧ xs = [cls m43.term, cls m138.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(192, [m43.term, m138.term])] at hr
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
    (q = 132 ∧ xs = [cls m109.term, cls m107.term]) ∨
    (q = 132 ∧ xs = [cls m109.term, cls m105.term]) ∨
    (q = 132 ∧ xs = [cls m107.term, cls m105.term]) ∨
    (q = 192 ∧ xs = [cls m55.term, cls m56.term]) ∨
    (q = 192 ∧ xs = [cls m55.term, cls m57.term]) ∨
    (q = 192 ∧ xs = [cls m56.term, cls m57.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(35, [m17.term, m34.term]), (35, [m17.term, m35.term]), (35, [m34.term, m35.term]), (46, [m55.term, m56.term]), (46, [m55.term, m57.term]), (46, [m56.term, m57.term]), (132, [m109.term, m107.term]), (132, [m109.term, m105.term]), (132, [m107.term, m105.term]), (192, [m55.term, m56.term]), (192, [m55.term, m57.term]), (192, [m56.term, m57.term])] at hr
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

private theorem possibilities_OnlyOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyOnce" xs q) :
    (q = 18 ∧ xs = [cls m196.term]) ∨
    (q = 35 ∧ xs = [cls m197.term]) ∨
    (q = 36 ∧ xs = [cls m198.term]) ∨
    (q = 38 ∧ xs = [cls m199.term]) ∨
    (q = 40 ∧ xs = [cls m201.term]) ∨
    (q = 45 ∧ xs = [cls m202.term]) ∨
    (q = 132 ∧ xs = [cls m203.term]) ∨
    (q = 134 ∧ xs = [cls m205.term]) ∨
    (q = 192 ∧ xs = [cls m207.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(18, [m196.term]), (35, [m197.term]), (36, [m198.term]), (38, [m199.term]), (40, [m201.term]), (45, [m202.term]), (132, [m203.term]), (134, [m205.term]), (192, [m207.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))))))

private theorem possibilities_UserAcceptAnswer {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UserAcceptAnswer" xs q) :
    (q = 192 ∧ xs = [cls m143.term, cls m43.term, cls m208.term, cls m138.term, cls m146.term, cls m55.term, cls m56.term, cls m57.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(192, [m143.term, m43.term, m208.term, m138.term, m146.term, m55.term, m56.term, m57.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem rowsA_Compromised {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Compromised" [a0] q) :
    (q = 13 ∧ a0 = cls m56.term) ∨
    (q = 16 ∧ a0 = cls m57.term) ∨
    (q = 27 ∧ a0 = cls m107.term) ∨
    (q = 28 ∧ a0 = cls m105.term) ∨
    (q = 29 ∧ a0 = cls m109.term) ∨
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
    (q = 132 ∧ a0 = cls m179.term ∧ a1 = cls m180.term) ∨
    (q = 132 ∧ a0 = cls m181.term ∧ a1 = cls m180.term) ∨
    (q = 132 ∧ a0 = cls m182.term ∧ a1 = cls m180.term) ∨
    (q = 134 ∧ a0 = cls m183.term ∧ a1 = cls m180.term) ∨
    (q = 134 ∧ a0 = cls m184.term ∧ a1 = cls m180.term) ∨
    (q = 134 ∧ a0 = cls m185.term ∧ a1 = cls m180.term) ∨
    (q = 134 ∧ a0 = cls m186.term ∧ a1 = cls m180.term) ∨
    (q = 134 ∧ a0 = cls m91.term ∧ a1 = cls m91.term) ∨
    (q = 134 ∧ a0 = cls m78.term ∧ a1 = cls m78.term) ∨
    (q = 192 ∧ a0 = cls m187.term ∧ a1 = cls m180.term) ∨
    (q = 192 ∧ a0 = cls m188.term ∧ a1 = cls m180.term) ∨
    (q = 192 ∧ a0 = cls m189.term ∧ a1 = cls m180.term) ∨
    (q = 192 ∧ a0 = cls m190.term ∧ a1 = cls m180.term) ∨
    (q = 192 ∧ a0 = cls m152.term ∧ a1 = cls m152.term) ∨
    (q = 192 ∧ a0 = cls m25.term ∧ a1 = cls m25.term) ∨
    (q = 192 ∧ a0 = cls m25.term ∧ a1 = cls m25.term) := by
  rcases possibilities_Eq h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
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
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0, e1⟩)))))))))))))))

private theorem rowsA_IsType {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "IsType" [a0, a1] q) :
    (q = 18 ∧ a0 = cls m191.term ∧ a1 = cls m2.term) ∨
    (q = 35 ∧ a0 = cls m191.term ∧ a1 = cls m4.term) ∨
    (q = 35 ∧ a0 = cls m192.term ∧ a1 = cls m17.term) ∨
    (q = 35 ∧ a0 = cls m193.term ∧ a1 = cls m34.term) ∨
    (q = 35 ∧ a0 = cls m193.term ∧ a1 = cls m35.term) ∨
    (q = 38 ∧ a0 = cls m191.term ∧ a1 = cls m194.term) ∨
    (q = 45 ∧ a0 = cls m192.term ∧ a1 = cls m55.term) ∨
    (q = 45 ∧ a0 = cls m193.term ∧ a1 = cls m56.term) ∨
    (q = 45 ∧ a0 = cls m193.term ∧ a1 = cls m57.term) ∨
    (q = 46 ∧ a0 = cls m192.term ∧ a1 = cls m55.term) ∨
    (q = 46 ∧ a0 = cls m193.term ∧ a1 = cls m56.term) ∨
    (q = 46 ∧ a0 = cls m193.term ∧ a1 = cls m57.term) ∨
    (q = 132 ∧ a0 = cls m192.term ∧ a1 = cls m109.term) ∨
    (q = 132 ∧ a0 = cls m193.term ∧ a1 = cls m107.term) ∨
    (q = 132 ∧ a0 = cls m193.term ∧ a1 = cls m105.term) ∨
    (q = 192 ∧ a0 = cls m191.term ∧ a1 = cls m2.term) ∨
    (q = 192 ∧ a0 = cls m192.term ∧ a1 = cls m55.term) ∨
    (q = 192 ∧ a0 = cls m193.term ∧ a1 = cls m56.term) ∨
    (q = 192 ∧ a0 = cls m193.term ∧ a1 = cls m57.term) := by
  rcases possibilities_IsType h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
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
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0, e1⟩))))))))))))))))))

private theorem rowsA_KeyGen {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "KeyGen" [a0, a1] q) :
    (q = 10 ∧ a0 = cls m17.term ∧ a1 = cls m38.term) ∨
    (q = 12 ∧ a0 = cls m56.term ∧ a1 = cls m48.term) ∨
    (q = 15 ∧ a0 = cls m57.term ∧ a1 = cls m50.term) ∨
    (q = 18 ∧ a0 = cls m2.term ∧ a1 = cls m53.term) ∨
    (q = 20 ∧ a0 = cls m109.term ∧ a1 = cls m127.term) ∨
    (q = 22 ∧ a0 = cls m107.term ∧ a1 = cls m115.term) ∨
    (q = 24 ∧ a0 = cls m105.term ∧ a1 = cls m119.term) ∨
    (q = 26 ∧ a0 = cls m34.term ∧ a1 = cls m7.term) ∨
    (q = 33 ∧ a0 = cls m35.term ∧ a1 = cls m9.term) ∨
    (q = 38 ∧ a0 = cls m194.term ∧ a1 = cls m44.term) ∨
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
    (q = 192 ∧ a0 = cls m43.term ∧ a1 = cls m138.term) := by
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
    (q = 132 ∧ a0 = cls m109.term ∧ a1 = cls m107.term) ∨
    (q = 132 ∧ a0 = cls m109.term ∧ a1 = cls m105.term) ∨
    (q = 132 ∧ a0 = cls m107.term ∧ a1 = cls m105.term) ∨
    (q = 192 ∧ a0 = cls m55.term ∧ a1 = cls m56.term) ∨
    (q = 192 ∧ a0 = cls m55.term ∧ a1 = cls m57.term) ∨
    (q = 192 ∧ a0 = cls m56.term ∧ a1 = cls m57.term) := by
  rcases possibilities_NotEq h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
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

private theorem rowsA_OnlyOnce {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "OnlyOnce" [a0] q) :
    (q = 18 ∧ a0 = cls m196.term) ∨
    (q = 35 ∧ a0 = cls m197.term) ∨
    (q = 36 ∧ a0 = cls m198.term) ∨
    (q = 38 ∧ a0 = cls m199.term) ∨
    (q = 40 ∧ a0 = cls m201.term) ∨
    (q = 45 ∧ a0 = cls m202.term) ∨
    (q = 132 ∧ a0 = cls m203.term) ∨
    (q = 134 ∧ a0 = cls m205.term) ∨
    (q = 192 ∧ a0 = cls m207.term) := by
  rcases possibilities_OnlyOnce h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; exact Or.inl ⟨hq, e0⟩
  · injection hx with e0 hx; exact Or.inr (Or.inl ⟨hq, e0⟩)
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0⟩))))))))

private theorem law_Equality : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.Equality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Eq" [cls msg_x, cls msg_y] time_i) → (EqE sourceTheory.sig.equations msg_x msg_y)))))
  intro x_0 _ x_1 _ t_2
  rintro h_3
  rcases rowsA_Eq h_3 with ⟨rfl, e_4, e_5⟩ | ⟨rfl, e_6, e_7⟩ | ⟨rfl, e_8, e_9⟩ | ⟨rfl, e_10, e_11⟩ | ⟨rfl, e_12, e_13⟩ | ⟨rfl, e_14, e_15⟩ | ⟨rfl, e_16, e_17⟩ | ⟨rfl, e_18, e_19⟩ | ⟨rfl, e_20, e_21⟩ | ⟨rfl, e_22, e_23⟩ | ⟨rfl, e_24, e_25⟩ | ⟨rfl, e_26, e_27⟩ | ⟨rfl, e_28, e_29⟩ | ⟨rfl, e_30, e_31⟩ | ⟨rfl, e_32, e_33⟩ | ⟨rfl, e_34, e_35⟩
  · exact Msg.cls_eq_iff.mp ((e_4.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m179.term = rep.repr m180.term)).trans (rep.sound _)))).trans e_5.symm)
  · exact Msg.cls_eq_iff.mp ((e_6.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m181.term = rep.repr m180.term)).trans (rep.sound _)))).trans e_7.symm)
  · exact Msg.cls_eq_iff.mp ((e_8.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m182.term = rep.repr m180.term)).trans (rep.sound _)))).trans e_9.symm)
  · exact Msg.cls_eq_iff.mp ((e_10.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m183.term = rep.repr m180.term)).trans (rep.sound _)))).trans e_11.symm)
  · exact Msg.cls_eq_iff.mp ((e_12.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m184.term = rep.repr m180.term)).trans (rep.sound _)))).trans e_13.symm)
  · exact Msg.cls_eq_iff.mp ((e_14.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m185.term = rep.repr m180.term)).trans (rep.sound _)))).trans e_15.symm)
  · exact Msg.cls_eq_iff.mp ((e_16.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m186.term = rep.repr m180.term)).trans (rep.sound _)))).trans e_17.symm)
  · exact Msg.cls_eq_iff.mp (e_18.trans e_19.symm)
  · exact Msg.cls_eq_iff.mp (e_20.trans e_21.symm)
  · exact Msg.cls_eq_iff.mp ((e_22.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m187.term = rep.repr m180.term)).trans (rep.sound _)))).trans e_23.symm)
  · exact Msg.cls_eq_iff.mp ((e_24.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m188.term = rep.repr m180.term)).trans (rep.sound _)))).trans e_25.symm)
  · exact Msg.cls_eq_iff.mp ((e_26.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m189.term = rep.repr m180.term)).trans (rep.sound _)))).trans e_27.symm)
  · exact Msg.cls_eq_iff.mp ((e_28.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m190.term = rep.repr m180.term)).trans (rep.sound _)))).trans e_29.symm)
  · exact Msg.cls_eq_iff.mp (e_30.trans e_31.symm)
  · exact Msg.cls_eq_iff.mp (e_32.trans e_33.symm)
  · exact Msg.cls_eq_iff.mp (e_34.trans e_35.symm)

private theorem law_Inequality : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.Inequality.deep := by
  intro θ _
  change (¬ (∃ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x ∧ (∃ (time_i : Rat), (observed "NotEq" [cls msg_x, cls msg_x] time_i))))
  rintro ⟨x_37, _, t_38, h_39⟩
  rcases rowsA_NotEq h_39 with ⟨rfl, e_40, e_41⟩ | ⟨rfl, e_42, e_43⟩ | ⟨rfl, e_44, e_45⟩ | ⟨rfl, e_46, e_47⟩ | ⟨rfl, e_48, e_49⟩ | ⟨rfl, e_50, e_51⟩ | ⟨rfl, e_52, e_53⟩ | ⟨rfl, e_54, e_55⟩ | ⟨rfl, e_56, e_57⟩ | ⟨rfl, e_58, e_59⟩ | ⟨rfl, e_60, e_61⟩ | ⟨rfl, e_62, e_63⟩
  · exact absurd (e_40.symm.trans e_41) (distinctMessages m17.term m34.term (by decide +kernel))
  · exact absurd (e_42.symm.trans e_43) (distinctMessages m17.term m35.term (by decide +kernel))
  · exact absurd (e_44.symm.trans e_45) (distinctMessages m34.term m35.term (by decide +kernel))
  · exact absurd (e_46.symm.trans e_47) (distinctMessages m55.term m56.term (by decide +kernel))
  · exact absurd (e_48.symm.trans e_49) (distinctMessages m55.term m57.term (by decide +kernel))
  · exact absurd (e_50.symm.trans e_51) (distinctMessages m56.term m57.term (by decide +kernel))
  · exact absurd (e_52.symm.trans e_53) (distinctMessages m109.term m107.term (by decide +kernel))
  · exact absurd (e_54.symm.trans e_55) (distinctMessages m109.term m105.term (by decide +kernel))
  · exact absurd (e_56.symm.trans e_57) (distinctMessages m107.term m105.term (by decide +kernel))
  · exact absurd (e_58.symm.trans e_59) (distinctMessages m55.term m56.term (by decide +kernel))
  · exact absurd (e_60.symm.trans e_61) (distinctMessages m55.term m57.term (by decide +kernel))
  · exact absurd (e_62.symm.trans e_63) (distinctMessages m56.term m57.term (by decide +kernel))

private theorem law_OnlyOnce : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.OnlyOnce.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyOnce" [cls msg_x] time_i) ∧ (observed "OnlyOnce" [cls msg_x] time_j)) → (time_i = time_j)))))
  intro x_64 _ t_65 t_66
  rintro ⟨h_67, h_68⟩
  rcases rowsA_OnlyOnce h_67 with ⟨rfl, e_69⟩ | ⟨rfl, e_79⟩ | ⟨rfl, e_89⟩ | ⟨rfl, e_99⟩ | ⟨rfl, e_109⟩ | ⟨rfl, e_119⟩ | ⟨rfl, e_129⟩ | ⟨rfl, e_139⟩ | ⟨rfl, e_149⟩
  · rcases rowsA_OnlyOnce h_68 with ⟨rfl, e_70⟩ | ⟨rfl, e_71⟩ | ⟨rfl, e_72⟩ | ⟨rfl, e_73⟩ | ⟨rfl, e_74⟩ | ⟨rfl, e_75⟩ | ⟨rfl, e_76⟩ | ⟨rfl, e_77⟩ | ⟨rfl, e_78⟩
    · decide
    · exact absurd (e_69.symm.trans e_71) (distinctMessages m196.term m197.term (by decide +kernel))
    · exact absurd (e_69.symm.trans e_72) (distinctMessages m196.term m198.term (by decide +kernel))
    · exact absurd (e_69.symm.trans e_73) (distinctMessages m196.term m199.term (by decide +kernel))
    · exact absurd (e_69.symm.trans e_74) (distinctMessages m196.term m201.term (by decide +kernel))
    · exact absurd (e_69.symm.trans e_75) (distinctMessages m196.term m202.term (by decide +kernel))
    · exact absurd (e_69.symm.trans e_76) (distinctMessages m196.term m203.term (by decide +kernel))
    · exact absurd (e_69.symm.trans e_77) (distinctMessages m196.term m205.term (by decide +kernel))
    · exact absurd (e_69.symm.trans e_78) (distinctMessages m196.term m207.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_68 with ⟨rfl, e_80⟩ | ⟨rfl, e_81⟩ | ⟨rfl, e_82⟩ | ⟨rfl, e_83⟩ | ⟨rfl, e_84⟩ | ⟨rfl, e_85⟩ | ⟨rfl, e_86⟩ | ⟨rfl, e_87⟩ | ⟨rfl, e_88⟩
    · exact absurd (e_79.symm.trans e_80) (distinctMessages m197.term m196.term (by decide +kernel))
    · decide
    · exact absurd (e_79.symm.trans e_82) (distinctMessages m197.term m198.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_83) (distinctMessages m197.term m199.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_84) (distinctMessages m197.term m201.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_85) (distinctMessages m197.term m202.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_86) (distinctMessages m197.term m203.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_87) (distinctMessages m197.term m205.term (by decide +kernel))
    · exact absurd (e_79.symm.trans e_88) (distinctMessages m197.term m207.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_68 with ⟨rfl, e_90⟩ | ⟨rfl, e_91⟩ | ⟨rfl, e_92⟩ | ⟨rfl, e_93⟩ | ⟨rfl, e_94⟩ | ⟨rfl, e_95⟩ | ⟨rfl, e_96⟩ | ⟨rfl, e_97⟩ | ⟨rfl, e_98⟩
    · exact absurd (e_89.symm.trans e_90) (distinctMessages m198.term m196.term (by decide +kernel))
    · exact absurd (e_89.symm.trans e_91) (distinctMessages m198.term m197.term (by decide +kernel))
    · decide
    · exact absurd (e_89.symm.trans e_93) (distinctMessages m198.term m199.term (by decide +kernel))
    · exact absurd (e_89.symm.trans e_94) (distinctMessages m198.term m201.term (by decide +kernel))
    · exact absurd (e_89.symm.trans e_95) (distinctMessages m198.term m202.term (by decide +kernel))
    · exact absurd (e_89.symm.trans e_96) (distinctMessages m198.term m203.term (by decide +kernel))
    · exact absurd (e_89.symm.trans e_97) (distinctMessages m198.term m205.term (by decide +kernel))
    · exact absurd (e_89.symm.trans e_98) (distinctMessages m198.term m207.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_68 with ⟨rfl, e_100⟩ | ⟨rfl, e_101⟩ | ⟨rfl, e_102⟩ | ⟨rfl, e_103⟩ | ⟨rfl, e_104⟩ | ⟨rfl, e_105⟩ | ⟨rfl, e_106⟩ | ⟨rfl, e_107⟩ | ⟨rfl, e_108⟩
    · exact absurd (e_99.symm.trans e_100) (distinctMessages m199.term m196.term (by decide +kernel))
    · exact absurd (e_99.symm.trans e_101) (distinctMessages m199.term m197.term (by decide +kernel))
    · exact absurd (e_99.symm.trans e_102) (distinctMessages m199.term m198.term (by decide +kernel))
    · decide
    · exact absurd (e_99.symm.trans e_104) (distinctMessages m199.term m201.term (by decide +kernel))
    · exact absurd (e_99.symm.trans e_105) (distinctMessages m199.term m202.term (by decide +kernel))
    · exact absurd (e_99.symm.trans e_106) (distinctMessages m199.term m203.term (by decide +kernel))
    · exact absurd (e_99.symm.trans e_107) (distinctMessages m199.term m205.term (by decide +kernel))
    · exact absurd (e_99.symm.trans e_108) (distinctMessages m199.term m207.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_68 with ⟨rfl, e_110⟩ | ⟨rfl, e_111⟩ | ⟨rfl, e_112⟩ | ⟨rfl, e_113⟩ | ⟨rfl, e_114⟩ | ⟨rfl, e_115⟩ | ⟨rfl, e_116⟩ | ⟨rfl, e_117⟩ | ⟨rfl, e_118⟩
    · exact absurd (e_109.symm.trans e_110) (distinctMessages m201.term m196.term (by decide +kernel))
    · exact absurd (e_109.symm.trans e_111) (distinctMessages m201.term m197.term (by decide +kernel))
    · exact absurd (e_109.symm.trans e_112) (distinctMessages m201.term m198.term (by decide +kernel))
    · exact absurd (e_109.symm.trans e_113) (distinctMessages m201.term m199.term (by decide +kernel))
    · decide
    · exact absurd (e_109.symm.trans e_115) (distinctMessages m201.term m202.term (by decide +kernel))
    · exact absurd (e_109.symm.trans e_116) (distinctMessages m201.term m203.term (by decide +kernel))
    · exact absurd (e_109.symm.trans e_117) (distinctMessages m201.term m205.term (by decide +kernel))
    · exact absurd (e_109.symm.trans e_118) (distinctMessages m201.term m207.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_68 with ⟨rfl, e_120⟩ | ⟨rfl, e_121⟩ | ⟨rfl, e_122⟩ | ⟨rfl, e_123⟩ | ⟨rfl, e_124⟩ | ⟨rfl, e_125⟩ | ⟨rfl, e_126⟩ | ⟨rfl, e_127⟩ | ⟨rfl, e_128⟩
    · exact absurd (e_119.symm.trans e_120) (distinctMessages m202.term m196.term (by decide +kernel))
    · exact absurd (e_119.symm.trans e_121) (distinctMessages m202.term m197.term (by decide +kernel))
    · exact absurd (e_119.symm.trans e_122) (distinctMessages m202.term m198.term (by decide +kernel))
    · exact absurd (e_119.symm.trans e_123) (distinctMessages m202.term m199.term (by decide +kernel))
    · exact absurd (e_119.symm.trans e_124) (distinctMessages m202.term m201.term (by decide +kernel))
    · decide
    · exact absurd (e_119.symm.trans e_126) (distinctMessages m202.term m203.term (by decide +kernel))
    · exact absurd (e_119.symm.trans e_127) (distinctMessages m202.term m205.term (by decide +kernel))
    · exact absurd (e_119.symm.trans e_128) (distinctMessages m202.term m207.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_68 with ⟨rfl, e_130⟩ | ⟨rfl, e_131⟩ | ⟨rfl, e_132⟩ | ⟨rfl, e_133⟩ | ⟨rfl, e_134⟩ | ⟨rfl, e_135⟩ | ⟨rfl, e_136⟩ | ⟨rfl, e_137⟩ | ⟨rfl, e_138⟩
    · exact absurd (e_129.symm.trans e_130) (distinctMessages m203.term m196.term (by decide +kernel))
    · exact absurd (e_129.symm.trans e_131) (distinctMessages m203.term m197.term (by decide +kernel))
    · exact absurd (e_129.symm.trans e_132) (distinctMessages m203.term m198.term (by decide +kernel))
    · exact absurd (e_129.symm.trans e_133) (distinctMessages m203.term m199.term (by decide +kernel))
    · exact absurd (e_129.symm.trans e_134) (distinctMessages m203.term m201.term (by decide +kernel))
    · exact absurd (e_129.symm.trans e_135) (distinctMessages m203.term m202.term (by decide +kernel))
    · decide
    · exact absurd (e_129.symm.trans e_137) (distinctMessages m203.term m205.term (by decide +kernel))
    · exact absurd (e_129.symm.trans e_138) (distinctMessages m203.term m207.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_68 with ⟨rfl, e_140⟩ | ⟨rfl, e_141⟩ | ⟨rfl, e_142⟩ | ⟨rfl, e_143⟩ | ⟨rfl, e_144⟩ | ⟨rfl, e_145⟩ | ⟨rfl, e_146⟩ | ⟨rfl, e_147⟩ | ⟨rfl, e_148⟩
    · exact absurd (e_139.symm.trans e_140) (distinctMessages m205.term m196.term (by decide +kernel))
    · exact absurd (e_139.symm.trans e_141) (distinctMessages m205.term m197.term (by decide +kernel))
    · exact absurd (e_139.symm.trans e_142) (distinctMessages m205.term m198.term (by decide +kernel))
    · exact absurd (e_139.symm.trans e_143) (distinctMessages m205.term m199.term (by decide +kernel))
    · exact absurd (e_139.symm.trans e_144) (distinctMessages m205.term m201.term (by decide +kernel))
    · exact absurd (e_139.symm.trans e_145) (distinctMessages m205.term m202.term (by decide +kernel))
    · exact absurd (e_139.symm.trans e_146) (distinctMessages m205.term m203.term (by decide +kernel))
    · decide
    · exact absurd (e_139.symm.trans e_148) (distinctMessages m205.term m207.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_68 with ⟨rfl, e_150⟩ | ⟨rfl, e_151⟩ | ⟨rfl, e_152⟩ | ⟨rfl, e_153⟩ | ⟨rfl, e_154⟩ | ⟨rfl, e_155⟩ | ⟨rfl, e_156⟩ | ⟨rfl, e_157⟩ | ⟨rfl, e_158⟩
    · exact absurd (e_149.symm.trans e_150) (distinctMessages m207.term m196.term (by decide +kernel))
    · exact absurd (e_149.symm.trans e_151) (distinctMessages m207.term m197.term (by decide +kernel))
    · exact absurd (e_149.symm.trans e_152) (distinctMessages m207.term m198.term (by decide +kernel))
    · exact absurd (e_149.symm.trans e_153) (distinctMessages m207.term m199.term (by decide +kernel))
    · exact absurd (e_149.symm.trans e_154) (distinctMessages m207.term m201.term (by decide +kernel))
    · exact absurd (e_149.symm.trans e_155) (distinctMessages m207.term m202.term (by decide +kernel))
    · exact absurd (e_149.symm.trans e_156) (distinctMessages m207.term m203.term (by decide +kernel))
    · exact absurd (e_149.symm.trans e_157) (distinctMessages m207.term m205.term (by decide +kernel))
    · decide

private theorem law_TypesDistinct : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.TypesDistinct.deep := by
  intro θ _
  change (∀ (msg_type1 : Message), InDomain sourceTheory.sig .msg msg_type1 → (∀ (msg_type2 : Message), InDomain sourceTheory.sig .msg msg_type2 → (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "IsType" [cls msg_type1, cls msg_A] time_i) ∧ (observed "IsType" [cls msg_type2, cls msg_A] time_j)) → (EqE sourceTheory.sig.equations msg_type1 msg_type2)))))))
  intro x_159 _ x_160 _ x_161 _ t_162 t_163
  rintro ⟨h_164, h_165⟩
  rcases rowsA_IsType h_164 with ⟨rfl, e_166, e_167⟩ | ⟨rfl, e_206, e_207⟩ | ⟨rfl, e_246, e_247⟩ | ⟨rfl, e_286, e_287⟩ | ⟨rfl, e_326, e_327⟩ | ⟨rfl, e_366, e_367⟩ | ⟨rfl, e_406, e_407⟩ | ⟨rfl, e_446, e_447⟩ | ⟨rfl, e_486, e_487⟩ | ⟨rfl, e_526, e_527⟩ | ⟨rfl, e_566, e_567⟩ | ⟨rfl, e_606, e_607⟩ | ⟨rfl, e_646, e_647⟩ | ⟨rfl, e_686, e_687⟩ | ⟨rfl, e_726, e_727⟩ | ⟨rfl, e_766, e_767⟩ | ⟨rfl, e_806, e_807⟩ | ⟨rfl, e_846, e_847⟩ | ⟨rfl, e_886, e_887⟩
  · rcases rowsA_IsType h_165 with ⟨rfl, e_168, e_169⟩ | ⟨rfl, e_170, e_171⟩ | ⟨rfl, e_172, e_173⟩ | ⟨rfl, e_174, e_175⟩ | ⟨rfl, e_176, e_177⟩ | ⟨rfl, e_178, e_179⟩ | ⟨rfl, e_180, e_181⟩ | ⟨rfl, e_182, e_183⟩ | ⟨rfl, e_184, e_185⟩ | ⟨rfl, e_186, e_187⟩ | ⟨rfl, e_188, e_189⟩ | ⟨rfl, e_190, e_191⟩ | ⟨rfl, e_192, e_193⟩ | ⟨rfl, e_194, e_195⟩ | ⟨rfl, e_196, e_197⟩ | ⟨rfl, e_198, e_199⟩ | ⟨rfl, e_200, e_201⟩ | ⟨rfl, e_202, e_203⟩ | ⟨rfl, e_204, e_205⟩
    · exact Msg.cls_eq_iff.mp (e_166.trans e_168.symm)
    · exact absurd (e_167.symm.trans e_171) (distinctMessages m2.term m4.term (by decide +kernel))
    · exact absurd (e_167.symm.trans e_173) (distinctMessages m2.term m17.term (by decide +kernel))
    · exact absurd (e_167.symm.trans e_175) (distinctMessages m2.term m34.term (by decide +kernel))
    · exact absurd (e_167.symm.trans e_177) (distinctMessages m2.term m35.term (by decide +kernel))
    · exact absurd (e_167.symm.trans e_179) (distinctMessages m2.term m194.term (by decide +kernel))
    · exact absurd (e_167.symm.trans e_181) (distinctMessages m2.term m55.term (by decide +kernel))
    · exact absurd (e_167.symm.trans e_183) (distinctMessages m2.term m56.term (by decide +kernel))
    · exact absurd (e_167.symm.trans e_185) (distinctMessages m2.term m57.term (by decide +kernel))
    · exact absurd (e_167.symm.trans e_187) (distinctMessages m2.term m55.term (by decide +kernel))
    · exact absurd (e_167.symm.trans e_189) (distinctMessages m2.term m56.term (by decide +kernel))
    · exact absurd (e_167.symm.trans e_191) (distinctMessages m2.term m57.term (by decide +kernel))
    · exact absurd (e_167.symm.trans e_193) (distinctMessages m2.term m109.term (by decide +kernel))
    · exact absurd (e_167.symm.trans e_195) (distinctMessages m2.term m107.term (by decide +kernel))
    · exact absurd (e_167.symm.trans e_197) (distinctMessages m2.term m105.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_166.trans e_198.symm)
    · exact absurd (e_167.symm.trans e_201) (distinctMessages m2.term m55.term (by decide +kernel))
    · exact absurd (e_167.symm.trans e_203) (distinctMessages m2.term m56.term (by decide +kernel))
    · exact absurd (e_167.symm.trans e_205) (distinctMessages m2.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_165 with ⟨rfl, e_208, e_209⟩ | ⟨rfl, e_210, e_211⟩ | ⟨rfl, e_212, e_213⟩ | ⟨rfl, e_214, e_215⟩ | ⟨rfl, e_216, e_217⟩ | ⟨rfl, e_218, e_219⟩ | ⟨rfl, e_220, e_221⟩ | ⟨rfl, e_222, e_223⟩ | ⟨rfl, e_224, e_225⟩ | ⟨rfl, e_226, e_227⟩ | ⟨rfl, e_228, e_229⟩ | ⟨rfl, e_230, e_231⟩ | ⟨rfl, e_232, e_233⟩ | ⟨rfl, e_234, e_235⟩ | ⟨rfl, e_236, e_237⟩ | ⟨rfl, e_238, e_239⟩ | ⟨rfl, e_240, e_241⟩ | ⟨rfl, e_242, e_243⟩ | ⟨rfl, e_244, e_245⟩
    · exact absurd (e_207.symm.trans e_209) (distinctMessages m4.term m2.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_206.trans e_210.symm)
    · exact absurd (e_207.symm.trans e_213) (distinctMessages m4.term m17.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_215) (distinctMessages m4.term m34.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_217) (distinctMessages m4.term m35.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_219) (distinctMessages m4.term m194.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_221) (distinctMessages m4.term m55.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_223) (distinctMessages m4.term m56.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_225) (distinctMessages m4.term m57.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_227) (distinctMessages m4.term m55.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_229) (distinctMessages m4.term m56.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_231) (distinctMessages m4.term m57.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_233) (distinctMessages m4.term m109.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_235) (distinctMessages m4.term m107.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_237) (distinctMessages m4.term m105.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_239) (distinctMessages m4.term m2.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_241) (distinctMessages m4.term m55.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_243) (distinctMessages m4.term m56.term (by decide +kernel))
    · exact absurd (e_207.symm.trans e_245) (distinctMessages m4.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_165 with ⟨rfl, e_248, e_249⟩ | ⟨rfl, e_250, e_251⟩ | ⟨rfl, e_252, e_253⟩ | ⟨rfl, e_254, e_255⟩ | ⟨rfl, e_256, e_257⟩ | ⟨rfl, e_258, e_259⟩ | ⟨rfl, e_260, e_261⟩ | ⟨rfl, e_262, e_263⟩ | ⟨rfl, e_264, e_265⟩ | ⟨rfl, e_266, e_267⟩ | ⟨rfl, e_268, e_269⟩ | ⟨rfl, e_270, e_271⟩ | ⟨rfl, e_272, e_273⟩ | ⟨rfl, e_274, e_275⟩ | ⟨rfl, e_276, e_277⟩ | ⟨rfl, e_278, e_279⟩ | ⟨rfl, e_280, e_281⟩ | ⟨rfl, e_282, e_283⟩ | ⟨rfl, e_284, e_285⟩
    · exact absurd (e_247.symm.trans e_249) (distinctMessages m17.term m2.term (by decide +kernel))
    · exact absurd (e_247.symm.trans e_251) (distinctMessages m17.term m4.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_246.trans e_252.symm)
    · exact absurd (e_247.symm.trans e_255) (distinctMessages m17.term m34.term (by decide +kernel))
    · exact absurd (e_247.symm.trans e_257) (distinctMessages m17.term m35.term (by decide +kernel))
    · exact absurd (e_247.symm.trans e_259) (distinctMessages m17.term m194.term (by decide +kernel))
    · exact absurd (e_247.symm.trans e_261) (distinctMessages m17.term m55.term (by decide +kernel))
    · exact absurd (e_247.symm.trans e_263) (distinctMessages m17.term m56.term (by decide +kernel))
    · exact absurd (e_247.symm.trans e_265) (distinctMessages m17.term m57.term (by decide +kernel))
    · exact absurd (e_247.symm.trans e_267) (distinctMessages m17.term m55.term (by decide +kernel))
    · exact absurd (e_247.symm.trans e_269) (distinctMessages m17.term m56.term (by decide +kernel))
    · exact absurd (e_247.symm.trans e_271) (distinctMessages m17.term m57.term (by decide +kernel))
    · exact absurd (e_247.symm.trans e_273) (distinctMessages m17.term m109.term (by decide +kernel))
    · exact absurd (e_247.symm.trans e_275) (distinctMessages m17.term m107.term (by decide +kernel))
    · exact absurd (e_247.symm.trans e_277) (distinctMessages m17.term m105.term (by decide +kernel))
    · exact absurd (e_247.symm.trans e_279) (distinctMessages m17.term m2.term (by decide +kernel))
    · exact absurd (e_247.symm.trans e_281) (distinctMessages m17.term m55.term (by decide +kernel))
    · exact absurd (e_247.symm.trans e_283) (distinctMessages m17.term m56.term (by decide +kernel))
    · exact absurd (e_247.symm.trans e_285) (distinctMessages m17.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_165 with ⟨rfl, e_288, e_289⟩ | ⟨rfl, e_290, e_291⟩ | ⟨rfl, e_292, e_293⟩ | ⟨rfl, e_294, e_295⟩ | ⟨rfl, e_296, e_297⟩ | ⟨rfl, e_298, e_299⟩ | ⟨rfl, e_300, e_301⟩ | ⟨rfl, e_302, e_303⟩ | ⟨rfl, e_304, e_305⟩ | ⟨rfl, e_306, e_307⟩ | ⟨rfl, e_308, e_309⟩ | ⟨rfl, e_310, e_311⟩ | ⟨rfl, e_312, e_313⟩ | ⟨rfl, e_314, e_315⟩ | ⟨rfl, e_316, e_317⟩ | ⟨rfl, e_318, e_319⟩ | ⟨rfl, e_320, e_321⟩ | ⟨rfl, e_322, e_323⟩ | ⟨rfl, e_324, e_325⟩
    · exact absurd (e_287.symm.trans e_289) (distinctMessages m34.term m2.term (by decide +kernel))
    · exact absurd (e_287.symm.trans e_291) (distinctMessages m34.term m4.term (by decide +kernel))
    · exact absurd (e_287.symm.trans e_293) (distinctMessages m34.term m17.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_286.trans e_294.symm)
    · exact absurd (e_287.symm.trans e_297) (distinctMessages m34.term m35.term (by decide +kernel))
    · exact absurd (e_287.symm.trans e_299) (distinctMessages m34.term m194.term (by decide +kernel))
    · exact absurd (e_287.symm.trans e_301) (distinctMessages m34.term m55.term (by decide +kernel))
    · exact absurd (e_287.symm.trans e_303) (distinctMessages m34.term m56.term (by decide +kernel))
    · exact absurd (e_287.symm.trans e_305) (distinctMessages m34.term m57.term (by decide +kernel))
    · exact absurd (e_287.symm.trans e_307) (distinctMessages m34.term m55.term (by decide +kernel))
    · exact absurd (e_287.symm.trans e_309) (distinctMessages m34.term m56.term (by decide +kernel))
    · exact absurd (e_287.symm.trans e_311) (distinctMessages m34.term m57.term (by decide +kernel))
    · exact absurd (e_287.symm.trans e_313) (distinctMessages m34.term m109.term (by decide +kernel))
    · exact absurd (e_287.symm.trans e_315) (distinctMessages m34.term m107.term (by decide +kernel))
    · exact absurd (e_287.symm.trans e_317) (distinctMessages m34.term m105.term (by decide +kernel))
    · exact absurd (e_287.symm.trans e_319) (distinctMessages m34.term m2.term (by decide +kernel))
    · exact absurd (e_287.symm.trans e_321) (distinctMessages m34.term m55.term (by decide +kernel))
    · exact absurd (e_287.symm.trans e_323) (distinctMessages m34.term m56.term (by decide +kernel))
    · exact absurd (e_287.symm.trans e_325) (distinctMessages m34.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_165 with ⟨rfl, e_328, e_329⟩ | ⟨rfl, e_330, e_331⟩ | ⟨rfl, e_332, e_333⟩ | ⟨rfl, e_334, e_335⟩ | ⟨rfl, e_336, e_337⟩ | ⟨rfl, e_338, e_339⟩ | ⟨rfl, e_340, e_341⟩ | ⟨rfl, e_342, e_343⟩ | ⟨rfl, e_344, e_345⟩ | ⟨rfl, e_346, e_347⟩ | ⟨rfl, e_348, e_349⟩ | ⟨rfl, e_350, e_351⟩ | ⟨rfl, e_352, e_353⟩ | ⟨rfl, e_354, e_355⟩ | ⟨rfl, e_356, e_357⟩ | ⟨rfl, e_358, e_359⟩ | ⟨rfl, e_360, e_361⟩ | ⟨rfl, e_362, e_363⟩ | ⟨rfl, e_364, e_365⟩
    · exact absurd (e_327.symm.trans e_329) (distinctMessages m35.term m2.term (by decide +kernel))
    · exact absurd (e_327.symm.trans e_331) (distinctMessages m35.term m4.term (by decide +kernel))
    · exact absurd (e_327.symm.trans e_333) (distinctMessages m35.term m17.term (by decide +kernel))
    · exact absurd (e_327.symm.trans e_335) (distinctMessages m35.term m34.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_326.trans e_336.symm)
    · exact absurd (e_327.symm.trans e_339) (distinctMessages m35.term m194.term (by decide +kernel))
    · exact absurd (e_327.symm.trans e_341) (distinctMessages m35.term m55.term (by decide +kernel))
    · exact absurd (e_327.symm.trans e_343) (distinctMessages m35.term m56.term (by decide +kernel))
    · exact absurd (e_327.symm.trans e_345) (distinctMessages m35.term m57.term (by decide +kernel))
    · exact absurd (e_327.symm.trans e_347) (distinctMessages m35.term m55.term (by decide +kernel))
    · exact absurd (e_327.symm.trans e_349) (distinctMessages m35.term m56.term (by decide +kernel))
    · exact absurd (e_327.symm.trans e_351) (distinctMessages m35.term m57.term (by decide +kernel))
    · exact absurd (e_327.symm.trans e_353) (distinctMessages m35.term m109.term (by decide +kernel))
    · exact absurd (e_327.symm.trans e_355) (distinctMessages m35.term m107.term (by decide +kernel))
    · exact absurd (e_327.symm.trans e_357) (distinctMessages m35.term m105.term (by decide +kernel))
    · exact absurd (e_327.symm.trans e_359) (distinctMessages m35.term m2.term (by decide +kernel))
    · exact absurd (e_327.symm.trans e_361) (distinctMessages m35.term m55.term (by decide +kernel))
    · exact absurd (e_327.symm.trans e_363) (distinctMessages m35.term m56.term (by decide +kernel))
    · exact absurd (e_327.symm.trans e_365) (distinctMessages m35.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_165 with ⟨rfl, e_368, e_369⟩ | ⟨rfl, e_370, e_371⟩ | ⟨rfl, e_372, e_373⟩ | ⟨rfl, e_374, e_375⟩ | ⟨rfl, e_376, e_377⟩ | ⟨rfl, e_378, e_379⟩ | ⟨rfl, e_380, e_381⟩ | ⟨rfl, e_382, e_383⟩ | ⟨rfl, e_384, e_385⟩ | ⟨rfl, e_386, e_387⟩ | ⟨rfl, e_388, e_389⟩ | ⟨rfl, e_390, e_391⟩ | ⟨rfl, e_392, e_393⟩ | ⟨rfl, e_394, e_395⟩ | ⟨rfl, e_396, e_397⟩ | ⟨rfl, e_398, e_399⟩ | ⟨rfl, e_400, e_401⟩ | ⟨rfl, e_402, e_403⟩ | ⟨rfl, e_404, e_405⟩
    · exact absurd (e_367.symm.trans e_369) (distinctMessages m194.term m2.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_371) (distinctMessages m194.term m4.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_373) (distinctMessages m194.term m17.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_375) (distinctMessages m194.term m34.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_377) (distinctMessages m194.term m35.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_366.trans e_378.symm)
    · exact absurd (e_367.symm.trans e_381) (distinctMessages m194.term m55.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_383) (distinctMessages m194.term m56.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_385) (distinctMessages m194.term m57.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_387) (distinctMessages m194.term m55.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_389) (distinctMessages m194.term m56.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_391) (distinctMessages m194.term m57.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_393) (distinctMessages m194.term m109.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_395) (distinctMessages m194.term m107.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_397) (distinctMessages m194.term m105.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_399) (distinctMessages m194.term m2.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_401) (distinctMessages m194.term m55.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_403) (distinctMessages m194.term m56.term (by decide +kernel))
    · exact absurd (e_367.symm.trans e_405) (distinctMessages m194.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_165 with ⟨rfl, e_408, e_409⟩ | ⟨rfl, e_410, e_411⟩ | ⟨rfl, e_412, e_413⟩ | ⟨rfl, e_414, e_415⟩ | ⟨rfl, e_416, e_417⟩ | ⟨rfl, e_418, e_419⟩ | ⟨rfl, e_420, e_421⟩ | ⟨rfl, e_422, e_423⟩ | ⟨rfl, e_424, e_425⟩ | ⟨rfl, e_426, e_427⟩ | ⟨rfl, e_428, e_429⟩ | ⟨rfl, e_430, e_431⟩ | ⟨rfl, e_432, e_433⟩ | ⟨rfl, e_434, e_435⟩ | ⟨rfl, e_436, e_437⟩ | ⟨rfl, e_438, e_439⟩ | ⟨rfl, e_440, e_441⟩ | ⟨rfl, e_442, e_443⟩ | ⟨rfl, e_444, e_445⟩
    · exact absurd (e_407.symm.trans e_409) (distinctMessages m55.term m2.term (by decide +kernel))
    · exact absurd (e_407.symm.trans e_411) (distinctMessages m55.term m4.term (by decide +kernel))
    · exact absurd (e_407.symm.trans e_413) (distinctMessages m55.term m17.term (by decide +kernel))
    · exact absurd (e_407.symm.trans e_415) (distinctMessages m55.term m34.term (by decide +kernel))
    · exact absurd (e_407.symm.trans e_417) (distinctMessages m55.term m35.term (by decide +kernel))
    · exact absurd (e_407.symm.trans e_419) (distinctMessages m55.term m194.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_406.trans e_420.symm)
    · exact absurd (e_407.symm.trans e_423) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_407.symm.trans e_425) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_406.trans e_426.symm)
    · exact absurd (e_407.symm.trans e_429) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_407.symm.trans e_431) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact absurd (e_407.symm.trans e_433) (distinctMessages m55.term m109.term (by decide +kernel))
    · exact absurd (e_407.symm.trans e_435) (distinctMessages m55.term m107.term (by decide +kernel))
    · exact absurd (e_407.symm.trans e_437) (distinctMessages m55.term m105.term (by decide +kernel))
    · exact absurd (e_407.symm.trans e_439) (distinctMessages m55.term m2.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_406.trans e_440.symm)
    · exact absurd (e_407.symm.trans e_443) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_407.symm.trans e_445) (distinctMessages m55.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_165 with ⟨rfl, e_448, e_449⟩ | ⟨rfl, e_450, e_451⟩ | ⟨rfl, e_452, e_453⟩ | ⟨rfl, e_454, e_455⟩ | ⟨rfl, e_456, e_457⟩ | ⟨rfl, e_458, e_459⟩ | ⟨rfl, e_460, e_461⟩ | ⟨rfl, e_462, e_463⟩ | ⟨rfl, e_464, e_465⟩ | ⟨rfl, e_466, e_467⟩ | ⟨rfl, e_468, e_469⟩ | ⟨rfl, e_470, e_471⟩ | ⟨rfl, e_472, e_473⟩ | ⟨rfl, e_474, e_475⟩ | ⟨rfl, e_476, e_477⟩ | ⟨rfl, e_478, e_479⟩ | ⟨rfl, e_480, e_481⟩ | ⟨rfl, e_482, e_483⟩ | ⟨rfl, e_484, e_485⟩
    · exact absurd (e_447.symm.trans e_449) (distinctMessages m56.term m2.term (by decide +kernel))
    · exact absurd (e_447.symm.trans e_451) (distinctMessages m56.term m4.term (by decide +kernel))
    · exact absurd (e_447.symm.trans e_453) (distinctMessages m56.term m17.term (by decide +kernel))
    · exact absurd (e_447.symm.trans e_455) (distinctMessages m56.term m34.term (by decide +kernel))
    · exact absurd (e_447.symm.trans e_457) (distinctMessages m56.term m35.term (by decide +kernel))
    · exact absurd (e_447.symm.trans e_459) (distinctMessages m56.term m194.term (by decide +kernel))
    · exact absurd (e_447.symm.trans e_461) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_446.trans e_462.symm)
    · exact absurd (e_447.symm.trans e_465) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_447.symm.trans e_467) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_446.trans e_468.symm)
    · exact absurd (e_447.symm.trans e_471) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_447.symm.trans e_473) (distinctMessages m56.term m109.term (by decide +kernel))
    · exact absurd (e_447.symm.trans e_475) (distinctMessages m56.term m107.term (by decide +kernel))
    · exact absurd (e_447.symm.trans e_477) (distinctMessages m56.term m105.term (by decide +kernel))
    · exact absurd (e_447.symm.trans e_479) (distinctMessages m56.term m2.term (by decide +kernel))
    · exact absurd (e_447.symm.trans e_481) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_446.trans e_482.symm)
    · exact absurd (e_447.symm.trans e_485) (distinctMessages m56.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_165 with ⟨rfl, e_488, e_489⟩ | ⟨rfl, e_490, e_491⟩ | ⟨rfl, e_492, e_493⟩ | ⟨rfl, e_494, e_495⟩ | ⟨rfl, e_496, e_497⟩ | ⟨rfl, e_498, e_499⟩ | ⟨rfl, e_500, e_501⟩ | ⟨rfl, e_502, e_503⟩ | ⟨rfl, e_504, e_505⟩ | ⟨rfl, e_506, e_507⟩ | ⟨rfl, e_508, e_509⟩ | ⟨rfl, e_510, e_511⟩ | ⟨rfl, e_512, e_513⟩ | ⟨rfl, e_514, e_515⟩ | ⟨rfl, e_516, e_517⟩ | ⟨rfl, e_518, e_519⟩ | ⟨rfl, e_520, e_521⟩ | ⟨rfl, e_522, e_523⟩ | ⟨rfl, e_524, e_525⟩
    · exact absurd (e_487.symm.trans e_489) (distinctMessages m57.term m2.term (by decide +kernel))
    · exact absurd (e_487.symm.trans e_491) (distinctMessages m57.term m4.term (by decide +kernel))
    · exact absurd (e_487.symm.trans e_493) (distinctMessages m57.term m17.term (by decide +kernel))
    · exact absurd (e_487.symm.trans e_495) (distinctMessages m57.term m34.term (by decide +kernel))
    · exact absurd (e_487.symm.trans e_497) (distinctMessages m57.term m35.term (by decide +kernel))
    · exact absurd (e_487.symm.trans e_499) (distinctMessages m57.term m194.term (by decide +kernel))
    · exact absurd (e_487.symm.trans e_501) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_487.symm.trans e_503) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_486.trans e_504.symm)
    · exact absurd (e_487.symm.trans e_507) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_487.symm.trans e_509) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_486.trans e_510.symm)
    · exact absurd (e_487.symm.trans e_513) (distinctMessages m57.term m109.term (by decide +kernel))
    · exact absurd (e_487.symm.trans e_515) (distinctMessages m57.term m107.term (by decide +kernel))
    · exact absurd (e_487.symm.trans e_517) (distinctMessages m57.term m105.term (by decide +kernel))
    · exact absurd (e_487.symm.trans e_519) (distinctMessages m57.term m2.term (by decide +kernel))
    · exact absurd (e_487.symm.trans e_521) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_487.symm.trans e_523) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_486.trans e_524.symm)
  · rcases rowsA_IsType h_165 with ⟨rfl, e_528, e_529⟩ | ⟨rfl, e_530, e_531⟩ | ⟨rfl, e_532, e_533⟩ | ⟨rfl, e_534, e_535⟩ | ⟨rfl, e_536, e_537⟩ | ⟨rfl, e_538, e_539⟩ | ⟨rfl, e_540, e_541⟩ | ⟨rfl, e_542, e_543⟩ | ⟨rfl, e_544, e_545⟩ | ⟨rfl, e_546, e_547⟩ | ⟨rfl, e_548, e_549⟩ | ⟨rfl, e_550, e_551⟩ | ⟨rfl, e_552, e_553⟩ | ⟨rfl, e_554, e_555⟩ | ⟨rfl, e_556, e_557⟩ | ⟨rfl, e_558, e_559⟩ | ⟨rfl, e_560, e_561⟩ | ⟨rfl, e_562, e_563⟩ | ⟨rfl, e_564, e_565⟩
    · exact absurd (e_527.symm.trans e_529) (distinctMessages m55.term m2.term (by decide +kernel))
    · exact absurd (e_527.symm.trans e_531) (distinctMessages m55.term m4.term (by decide +kernel))
    · exact absurd (e_527.symm.trans e_533) (distinctMessages m55.term m17.term (by decide +kernel))
    · exact absurd (e_527.symm.trans e_535) (distinctMessages m55.term m34.term (by decide +kernel))
    · exact absurd (e_527.symm.trans e_537) (distinctMessages m55.term m35.term (by decide +kernel))
    · exact absurd (e_527.symm.trans e_539) (distinctMessages m55.term m194.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_526.trans e_540.symm)
    · exact absurd (e_527.symm.trans e_543) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_527.symm.trans e_545) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_526.trans e_546.symm)
    · exact absurd (e_527.symm.trans e_549) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_527.symm.trans e_551) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact absurd (e_527.symm.trans e_553) (distinctMessages m55.term m109.term (by decide +kernel))
    · exact absurd (e_527.symm.trans e_555) (distinctMessages m55.term m107.term (by decide +kernel))
    · exact absurd (e_527.symm.trans e_557) (distinctMessages m55.term m105.term (by decide +kernel))
    · exact absurd (e_527.symm.trans e_559) (distinctMessages m55.term m2.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_526.trans e_560.symm)
    · exact absurd (e_527.symm.trans e_563) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_527.symm.trans e_565) (distinctMessages m55.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_165 with ⟨rfl, e_568, e_569⟩ | ⟨rfl, e_570, e_571⟩ | ⟨rfl, e_572, e_573⟩ | ⟨rfl, e_574, e_575⟩ | ⟨rfl, e_576, e_577⟩ | ⟨rfl, e_578, e_579⟩ | ⟨rfl, e_580, e_581⟩ | ⟨rfl, e_582, e_583⟩ | ⟨rfl, e_584, e_585⟩ | ⟨rfl, e_586, e_587⟩ | ⟨rfl, e_588, e_589⟩ | ⟨rfl, e_590, e_591⟩ | ⟨rfl, e_592, e_593⟩ | ⟨rfl, e_594, e_595⟩ | ⟨rfl, e_596, e_597⟩ | ⟨rfl, e_598, e_599⟩ | ⟨rfl, e_600, e_601⟩ | ⟨rfl, e_602, e_603⟩ | ⟨rfl, e_604, e_605⟩
    · exact absurd (e_567.symm.trans e_569) (distinctMessages m56.term m2.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_571) (distinctMessages m56.term m4.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_573) (distinctMessages m56.term m17.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_575) (distinctMessages m56.term m34.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_577) (distinctMessages m56.term m35.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_579) (distinctMessages m56.term m194.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_581) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_566.trans e_582.symm)
    · exact absurd (e_567.symm.trans e_585) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_587) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_566.trans e_588.symm)
    · exact absurd (e_567.symm.trans e_591) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_593) (distinctMessages m56.term m109.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_595) (distinctMessages m56.term m107.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_597) (distinctMessages m56.term m105.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_599) (distinctMessages m56.term m2.term (by decide +kernel))
    · exact absurd (e_567.symm.trans e_601) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_566.trans e_602.symm)
    · exact absurd (e_567.symm.trans e_605) (distinctMessages m56.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_165 with ⟨rfl, e_608, e_609⟩ | ⟨rfl, e_610, e_611⟩ | ⟨rfl, e_612, e_613⟩ | ⟨rfl, e_614, e_615⟩ | ⟨rfl, e_616, e_617⟩ | ⟨rfl, e_618, e_619⟩ | ⟨rfl, e_620, e_621⟩ | ⟨rfl, e_622, e_623⟩ | ⟨rfl, e_624, e_625⟩ | ⟨rfl, e_626, e_627⟩ | ⟨rfl, e_628, e_629⟩ | ⟨rfl, e_630, e_631⟩ | ⟨rfl, e_632, e_633⟩ | ⟨rfl, e_634, e_635⟩ | ⟨rfl, e_636, e_637⟩ | ⟨rfl, e_638, e_639⟩ | ⟨rfl, e_640, e_641⟩ | ⟨rfl, e_642, e_643⟩ | ⟨rfl, e_644, e_645⟩
    · exact absurd (e_607.symm.trans e_609) (distinctMessages m57.term m2.term (by decide +kernel))
    · exact absurd (e_607.symm.trans e_611) (distinctMessages m57.term m4.term (by decide +kernel))
    · exact absurd (e_607.symm.trans e_613) (distinctMessages m57.term m17.term (by decide +kernel))
    · exact absurd (e_607.symm.trans e_615) (distinctMessages m57.term m34.term (by decide +kernel))
    · exact absurd (e_607.symm.trans e_617) (distinctMessages m57.term m35.term (by decide +kernel))
    · exact absurd (e_607.symm.trans e_619) (distinctMessages m57.term m194.term (by decide +kernel))
    · exact absurd (e_607.symm.trans e_621) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_607.symm.trans e_623) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_606.trans e_624.symm)
    · exact absurd (e_607.symm.trans e_627) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_607.symm.trans e_629) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_606.trans e_630.symm)
    · exact absurd (e_607.symm.trans e_633) (distinctMessages m57.term m109.term (by decide +kernel))
    · exact absurd (e_607.symm.trans e_635) (distinctMessages m57.term m107.term (by decide +kernel))
    · exact absurd (e_607.symm.trans e_637) (distinctMessages m57.term m105.term (by decide +kernel))
    · exact absurd (e_607.symm.trans e_639) (distinctMessages m57.term m2.term (by decide +kernel))
    · exact absurd (e_607.symm.trans e_641) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_607.symm.trans e_643) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_606.trans e_644.symm)
  · rcases rowsA_IsType h_165 with ⟨rfl, e_648, e_649⟩ | ⟨rfl, e_650, e_651⟩ | ⟨rfl, e_652, e_653⟩ | ⟨rfl, e_654, e_655⟩ | ⟨rfl, e_656, e_657⟩ | ⟨rfl, e_658, e_659⟩ | ⟨rfl, e_660, e_661⟩ | ⟨rfl, e_662, e_663⟩ | ⟨rfl, e_664, e_665⟩ | ⟨rfl, e_666, e_667⟩ | ⟨rfl, e_668, e_669⟩ | ⟨rfl, e_670, e_671⟩ | ⟨rfl, e_672, e_673⟩ | ⟨rfl, e_674, e_675⟩ | ⟨rfl, e_676, e_677⟩ | ⟨rfl, e_678, e_679⟩ | ⟨rfl, e_680, e_681⟩ | ⟨rfl, e_682, e_683⟩ | ⟨rfl, e_684, e_685⟩
    · exact absurd (e_647.symm.trans e_649) (distinctMessages m109.term m2.term (by decide +kernel))
    · exact absurd (e_647.symm.trans e_651) (distinctMessages m109.term m4.term (by decide +kernel))
    · exact absurd (e_647.symm.trans e_653) (distinctMessages m109.term m17.term (by decide +kernel))
    · exact absurd (e_647.symm.trans e_655) (distinctMessages m109.term m34.term (by decide +kernel))
    · exact absurd (e_647.symm.trans e_657) (distinctMessages m109.term m35.term (by decide +kernel))
    · exact absurd (e_647.symm.trans e_659) (distinctMessages m109.term m194.term (by decide +kernel))
    · exact absurd (e_647.symm.trans e_661) (distinctMessages m109.term m55.term (by decide +kernel))
    · exact absurd (e_647.symm.trans e_663) (distinctMessages m109.term m56.term (by decide +kernel))
    · exact absurd (e_647.symm.trans e_665) (distinctMessages m109.term m57.term (by decide +kernel))
    · exact absurd (e_647.symm.trans e_667) (distinctMessages m109.term m55.term (by decide +kernel))
    · exact absurd (e_647.symm.trans e_669) (distinctMessages m109.term m56.term (by decide +kernel))
    · exact absurd (e_647.symm.trans e_671) (distinctMessages m109.term m57.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_646.trans e_672.symm)
    · exact absurd (e_647.symm.trans e_675) (distinctMessages m109.term m107.term (by decide +kernel))
    · exact absurd (e_647.symm.trans e_677) (distinctMessages m109.term m105.term (by decide +kernel))
    · exact absurd (e_647.symm.trans e_679) (distinctMessages m109.term m2.term (by decide +kernel))
    · exact absurd (e_647.symm.trans e_681) (distinctMessages m109.term m55.term (by decide +kernel))
    · exact absurd (e_647.symm.trans e_683) (distinctMessages m109.term m56.term (by decide +kernel))
    · exact absurd (e_647.symm.trans e_685) (distinctMessages m109.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_165 with ⟨rfl, e_688, e_689⟩ | ⟨rfl, e_690, e_691⟩ | ⟨rfl, e_692, e_693⟩ | ⟨rfl, e_694, e_695⟩ | ⟨rfl, e_696, e_697⟩ | ⟨rfl, e_698, e_699⟩ | ⟨rfl, e_700, e_701⟩ | ⟨rfl, e_702, e_703⟩ | ⟨rfl, e_704, e_705⟩ | ⟨rfl, e_706, e_707⟩ | ⟨rfl, e_708, e_709⟩ | ⟨rfl, e_710, e_711⟩ | ⟨rfl, e_712, e_713⟩ | ⟨rfl, e_714, e_715⟩ | ⟨rfl, e_716, e_717⟩ | ⟨rfl, e_718, e_719⟩ | ⟨rfl, e_720, e_721⟩ | ⟨rfl, e_722, e_723⟩ | ⟨rfl, e_724, e_725⟩
    · exact absurd (e_687.symm.trans e_689) (distinctMessages m107.term m2.term (by decide +kernel))
    · exact absurd (e_687.symm.trans e_691) (distinctMessages m107.term m4.term (by decide +kernel))
    · exact absurd (e_687.symm.trans e_693) (distinctMessages m107.term m17.term (by decide +kernel))
    · exact absurd (e_687.symm.trans e_695) (distinctMessages m107.term m34.term (by decide +kernel))
    · exact absurd (e_687.symm.trans e_697) (distinctMessages m107.term m35.term (by decide +kernel))
    · exact absurd (e_687.symm.trans e_699) (distinctMessages m107.term m194.term (by decide +kernel))
    · exact absurd (e_687.symm.trans e_701) (distinctMessages m107.term m55.term (by decide +kernel))
    · exact absurd (e_687.symm.trans e_703) (distinctMessages m107.term m56.term (by decide +kernel))
    · exact absurd (e_687.symm.trans e_705) (distinctMessages m107.term m57.term (by decide +kernel))
    · exact absurd (e_687.symm.trans e_707) (distinctMessages m107.term m55.term (by decide +kernel))
    · exact absurd (e_687.symm.trans e_709) (distinctMessages m107.term m56.term (by decide +kernel))
    · exact absurd (e_687.symm.trans e_711) (distinctMessages m107.term m57.term (by decide +kernel))
    · exact absurd (e_687.symm.trans e_713) (distinctMessages m107.term m109.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_686.trans e_714.symm)
    · exact absurd (e_687.symm.trans e_717) (distinctMessages m107.term m105.term (by decide +kernel))
    · exact absurd (e_687.symm.trans e_719) (distinctMessages m107.term m2.term (by decide +kernel))
    · exact absurd (e_687.symm.trans e_721) (distinctMessages m107.term m55.term (by decide +kernel))
    · exact absurd (e_687.symm.trans e_723) (distinctMessages m107.term m56.term (by decide +kernel))
    · exact absurd (e_687.symm.trans e_725) (distinctMessages m107.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_165 with ⟨rfl, e_728, e_729⟩ | ⟨rfl, e_730, e_731⟩ | ⟨rfl, e_732, e_733⟩ | ⟨rfl, e_734, e_735⟩ | ⟨rfl, e_736, e_737⟩ | ⟨rfl, e_738, e_739⟩ | ⟨rfl, e_740, e_741⟩ | ⟨rfl, e_742, e_743⟩ | ⟨rfl, e_744, e_745⟩ | ⟨rfl, e_746, e_747⟩ | ⟨rfl, e_748, e_749⟩ | ⟨rfl, e_750, e_751⟩ | ⟨rfl, e_752, e_753⟩ | ⟨rfl, e_754, e_755⟩ | ⟨rfl, e_756, e_757⟩ | ⟨rfl, e_758, e_759⟩ | ⟨rfl, e_760, e_761⟩ | ⟨rfl, e_762, e_763⟩ | ⟨rfl, e_764, e_765⟩
    · exact absurd (e_727.symm.trans e_729) (distinctMessages m105.term m2.term (by decide +kernel))
    · exact absurd (e_727.symm.trans e_731) (distinctMessages m105.term m4.term (by decide +kernel))
    · exact absurd (e_727.symm.trans e_733) (distinctMessages m105.term m17.term (by decide +kernel))
    · exact absurd (e_727.symm.trans e_735) (distinctMessages m105.term m34.term (by decide +kernel))
    · exact absurd (e_727.symm.trans e_737) (distinctMessages m105.term m35.term (by decide +kernel))
    · exact absurd (e_727.symm.trans e_739) (distinctMessages m105.term m194.term (by decide +kernel))
    · exact absurd (e_727.symm.trans e_741) (distinctMessages m105.term m55.term (by decide +kernel))
    · exact absurd (e_727.symm.trans e_743) (distinctMessages m105.term m56.term (by decide +kernel))
    · exact absurd (e_727.symm.trans e_745) (distinctMessages m105.term m57.term (by decide +kernel))
    · exact absurd (e_727.symm.trans e_747) (distinctMessages m105.term m55.term (by decide +kernel))
    · exact absurd (e_727.symm.trans e_749) (distinctMessages m105.term m56.term (by decide +kernel))
    · exact absurd (e_727.symm.trans e_751) (distinctMessages m105.term m57.term (by decide +kernel))
    · exact absurd (e_727.symm.trans e_753) (distinctMessages m105.term m109.term (by decide +kernel))
    · exact absurd (e_727.symm.trans e_755) (distinctMessages m105.term m107.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_726.trans e_756.symm)
    · exact absurd (e_727.symm.trans e_759) (distinctMessages m105.term m2.term (by decide +kernel))
    · exact absurd (e_727.symm.trans e_761) (distinctMessages m105.term m55.term (by decide +kernel))
    · exact absurd (e_727.symm.trans e_763) (distinctMessages m105.term m56.term (by decide +kernel))
    · exact absurd (e_727.symm.trans e_765) (distinctMessages m105.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_165 with ⟨rfl, e_768, e_769⟩ | ⟨rfl, e_770, e_771⟩ | ⟨rfl, e_772, e_773⟩ | ⟨rfl, e_774, e_775⟩ | ⟨rfl, e_776, e_777⟩ | ⟨rfl, e_778, e_779⟩ | ⟨rfl, e_780, e_781⟩ | ⟨rfl, e_782, e_783⟩ | ⟨rfl, e_784, e_785⟩ | ⟨rfl, e_786, e_787⟩ | ⟨rfl, e_788, e_789⟩ | ⟨rfl, e_790, e_791⟩ | ⟨rfl, e_792, e_793⟩ | ⟨rfl, e_794, e_795⟩ | ⟨rfl, e_796, e_797⟩ | ⟨rfl, e_798, e_799⟩ | ⟨rfl, e_800, e_801⟩ | ⟨rfl, e_802, e_803⟩ | ⟨rfl, e_804, e_805⟩
    · exact Msg.cls_eq_iff.mp (e_766.trans e_768.symm)
    · exact absurd (e_767.symm.trans e_771) (distinctMessages m2.term m4.term (by decide +kernel))
    · exact absurd (e_767.symm.trans e_773) (distinctMessages m2.term m17.term (by decide +kernel))
    · exact absurd (e_767.symm.trans e_775) (distinctMessages m2.term m34.term (by decide +kernel))
    · exact absurd (e_767.symm.trans e_777) (distinctMessages m2.term m35.term (by decide +kernel))
    · exact absurd (e_767.symm.trans e_779) (distinctMessages m2.term m194.term (by decide +kernel))
    · exact absurd (e_767.symm.trans e_781) (distinctMessages m2.term m55.term (by decide +kernel))
    · exact absurd (e_767.symm.trans e_783) (distinctMessages m2.term m56.term (by decide +kernel))
    · exact absurd (e_767.symm.trans e_785) (distinctMessages m2.term m57.term (by decide +kernel))
    · exact absurd (e_767.symm.trans e_787) (distinctMessages m2.term m55.term (by decide +kernel))
    · exact absurd (e_767.symm.trans e_789) (distinctMessages m2.term m56.term (by decide +kernel))
    · exact absurd (e_767.symm.trans e_791) (distinctMessages m2.term m57.term (by decide +kernel))
    · exact absurd (e_767.symm.trans e_793) (distinctMessages m2.term m109.term (by decide +kernel))
    · exact absurd (e_767.symm.trans e_795) (distinctMessages m2.term m107.term (by decide +kernel))
    · exact absurd (e_767.symm.trans e_797) (distinctMessages m2.term m105.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_766.trans e_798.symm)
    · exact absurd (e_767.symm.trans e_801) (distinctMessages m2.term m55.term (by decide +kernel))
    · exact absurd (e_767.symm.trans e_803) (distinctMessages m2.term m56.term (by decide +kernel))
    · exact absurd (e_767.symm.trans e_805) (distinctMessages m2.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_165 with ⟨rfl, e_808, e_809⟩ | ⟨rfl, e_810, e_811⟩ | ⟨rfl, e_812, e_813⟩ | ⟨rfl, e_814, e_815⟩ | ⟨rfl, e_816, e_817⟩ | ⟨rfl, e_818, e_819⟩ | ⟨rfl, e_820, e_821⟩ | ⟨rfl, e_822, e_823⟩ | ⟨rfl, e_824, e_825⟩ | ⟨rfl, e_826, e_827⟩ | ⟨rfl, e_828, e_829⟩ | ⟨rfl, e_830, e_831⟩ | ⟨rfl, e_832, e_833⟩ | ⟨rfl, e_834, e_835⟩ | ⟨rfl, e_836, e_837⟩ | ⟨rfl, e_838, e_839⟩ | ⟨rfl, e_840, e_841⟩ | ⟨rfl, e_842, e_843⟩ | ⟨rfl, e_844, e_845⟩
    · exact absurd (e_807.symm.trans e_809) (distinctMessages m55.term m2.term (by decide +kernel))
    · exact absurd (e_807.symm.trans e_811) (distinctMessages m55.term m4.term (by decide +kernel))
    · exact absurd (e_807.symm.trans e_813) (distinctMessages m55.term m17.term (by decide +kernel))
    · exact absurd (e_807.symm.trans e_815) (distinctMessages m55.term m34.term (by decide +kernel))
    · exact absurd (e_807.symm.trans e_817) (distinctMessages m55.term m35.term (by decide +kernel))
    · exact absurd (e_807.symm.trans e_819) (distinctMessages m55.term m194.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_806.trans e_820.symm)
    · exact absurd (e_807.symm.trans e_823) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_807.symm.trans e_825) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_806.trans e_826.symm)
    · exact absurd (e_807.symm.trans e_829) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_807.symm.trans e_831) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact absurd (e_807.symm.trans e_833) (distinctMessages m55.term m109.term (by decide +kernel))
    · exact absurd (e_807.symm.trans e_835) (distinctMessages m55.term m107.term (by decide +kernel))
    · exact absurd (e_807.symm.trans e_837) (distinctMessages m55.term m105.term (by decide +kernel))
    · exact absurd (e_807.symm.trans e_839) (distinctMessages m55.term m2.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_806.trans e_840.symm)
    · exact absurd (e_807.symm.trans e_843) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_807.symm.trans e_845) (distinctMessages m55.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_165 with ⟨rfl, e_848, e_849⟩ | ⟨rfl, e_850, e_851⟩ | ⟨rfl, e_852, e_853⟩ | ⟨rfl, e_854, e_855⟩ | ⟨rfl, e_856, e_857⟩ | ⟨rfl, e_858, e_859⟩ | ⟨rfl, e_860, e_861⟩ | ⟨rfl, e_862, e_863⟩ | ⟨rfl, e_864, e_865⟩ | ⟨rfl, e_866, e_867⟩ | ⟨rfl, e_868, e_869⟩ | ⟨rfl, e_870, e_871⟩ | ⟨rfl, e_872, e_873⟩ | ⟨rfl, e_874, e_875⟩ | ⟨rfl, e_876, e_877⟩ | ⟨rfl, e_878, e_879⟩ | ⟨rfl, e_880, e_881⟩ | ⟨rfl, e_882, e_883⟩ | ⟨rfl, e_884, e_885⟩
    · exact absurd (e_847.symm.trans e_849) (distinctMessages m56.term m2.term (by decide +kernel))
    · exact absurd (e_847.symm.trans e_851) (distinctMessages m56.term m4.term (by decide +kernel))
    · exact absurd (e_847.symm.trans e_853) (distinctMessages m56.term m17.term (by decide +kernel))
    · exact absurd (e_847.symm.trans e_855) (distinctMessages m56.term m34.term (by decide +kernel))
    · exact absurd (e_847.symm.trans e_857) (distinctMessages m56.term m35.term (by decide +kernel))
    · exact absurd (e_847.symm.trans e_859) (distinctMessages m56.term m194.term (by decide +kernel))
    · exact absurd (e_847.symm.trans e_861) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_846.trans e_862.symm)
    · exact absurd (e_847.symm.trans e_865) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_847.symm.trans e_867) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_846.trans e_868.symm)
    · exact absurd (e_847.symm.trans e_871) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_847.symm.trans e_873) (distinctMessages m56.term m109.term (by decide +kernel))
    · exact absurd (e_847.symm.trans e_875) (distinctMessages m56.term m107.term (by decide +kernel))
    · exact absurd (e_847.symm.trans e_877) (distinctMessages m56.term m105.term (by decide +kernel))
    · exact absurd (e_847.symm.trans e_879) (distinctMessages m56.term m2.term (by decide +kernel))
    · exact absurd (e_847.symm.trans e_881) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_846.trans e_882.symm)
    · exact absurd (e_847.symm.trans e_885) (distinctMessages m56.term m57.term (by decide +kernel))
  · rcases rowsA_IsType h_165 with ⟨rfl, e_888, e_889⟩ | ⟨rfl, e_890, e_891⟩ | ⟨rfl, e_892, e_893⟩ | ⟨rfl, e_894, e_895⟩ | ⟨rfl, e_896, e_897⟩ | ⟨rfl, e_898, e_899⟩ | ⟨rfl, e_900, e_901⟩ | ⟨rfl, e_902, e_903⟩ | ⟨rfl, e_904, e_905⟩ | ⟨rfl, e_906, e_907⟩ | ⟨rfl, e_908, e_909⟩ | ⟨rfl, e_910, e_911⟩ | ⟨rfl, e_912, e_913⟩ | ⟨rfl, e_914, e_915⟩ | ⟨rfl, e_916, e_917⟩ | ⟨rfl, e_918, e_919⟩ | ⟨rfl, e_920, e_921⟩ | ⟨rfl, e_922, e_923⟩ | ⟨rfl, e_924, e_925⟩
    · exact absurd (e_887.symm.trans e_889) (distinctMessages m57.term m2.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_891) (distinctMessages m57.term m4.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_893) (distinctMessages m57.term m17.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_895) (distinctMessages m57.term m34.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_897) (distinctMessages m57.term m35.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_899) (distinctMessages m57.term m194.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_901) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_903) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_886.trans e_904.symm)
    · exact absurd (e_887.symm.trans e_907) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_909) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_886.trans e_910.symm)
    · exact absurd (e_887.symm.trans e_913) (distinctMessages m57.term m109.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_915) (distinctMessages m57.term m107.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_917) (distinctMessages m57.term m105.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_919) (distinctMessages m57.term m2.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_921) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_887.symm.trans e_923) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_886.trans e_924.symm)

private theorem law_SingleKeyPerName : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.SingleKeyPerName.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (msg_ltk1 : Message), InDomain sourceTheory.sig .msg msg_ltk1 → (∀ (msg_ltk2 : Message), InDomain sourceTheory.sig .msg msg_ltk2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "KeyGen" [cls msg_A, cls msg_ltk1] time_i) ∧ (observed "KeyGen" [cls msg_A, cls msg_ltk2] time_j)) → (time_i = time_j)))))))
  intro x_926 _ x_927 _ x_928 _ t_929 t_930
  rintro ⟨h_931, h_932⟩
  rcases rowsA_KeyGen h_931 with ⟨rfl, e_933, e_934⟩ | ⟨rfl, e_957, e_958⟩ | ⟨rfl, e_981, e_982⟩ | ⟨rfl, e_1005, e_1006⟩ | ⟨rfl, e_1029, e_1030⟩ | ⟨rfl, e_1053, e_1054⟩ | ⟨rfl, e_1077, e_1078⟩ | ⟨rfl, e_1101, e_1102⟩ | ⟨rfl, e_1125, e_1126⟩ | ⟨rfl, e_1149, e_1150⟩ | ⟨rfl, e_1173, e_1174⟩
  · rcases rowsA_KeyGen h_932 with ⟨rfl, e_935, e_936⟩ | ⟨rfl, e_937, e_938⟩ | ⟨rfl, e_939, e_940⟩ | ⟨rfl, e_941, e_942⟩ | ⟨rfl, e_943, e_944⟩ | ⟨rfl, e_945, e_946⟩ | ⟨rfl, e_947, e_948⟩ | ⟨rfl, e_949, e_950⟩ | ⟨rfl, e_951, e_952⟩ | ⟨rfl, e_953, e_954⟩ | ⟨rfl, e_955, e_956⟩
    · decide
    · exact absurd (e_933.symm.trans e_937) (distinctMessages m17.term m56.term (by decide +kernel))
    · exact absurd (e_933.symm.trans e_939) (distinctMessages m17.term m57.term (by decide +kernel))
    · exact absurd (e_933.symm.trans e_941) (distinctMessages m17.term m2.term (by decide +kernel))
    · exact absurd (e_933.symm.trans e_943) (distinctMessages m17.term m109.term (by decide +kernel))
    · exact absurd (e_933.symm.trans e_945) (distinctMessages m17.term m107.term (by decide +kernel))
    · exact absurd (e_933.symm.trans e_947) (distinctMessages m17.term m105.term (by decide +kernel))
    · exact absurd (e_933.symm.trans e_949) (distinctMessages m17.term m34.term (by decide +kernel))
    · exact absurd (e_933.symm.trans e_951) (distinctMessages m17.term m35.term (by decide +kernel))
    · exact absurd (e_933.symm.trans e_953) (distinctMessages m17.term m194.term (by decide +kernel))
    · exact absurd (e_933.symm.trans e_955) (distinctMessages m17.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_932 with ⟨rfl, e_959, e_960⟩ | ⟨rfl, e_961, e_962⟩ | ⟨rfl, e_963, e_964⟩ | ⟨rfl, e_965, e_966⟩ | ⟨rfl, e_967, e_968⟩ | ⟨rfl, e_969, e_970⟩ | ⟨rfl, e_971, e_972⟩ | ⟨rfl, e_973, e_974⟩ | ⟨rfl, e_975, e_976⟩ | ⟨rfl, e_977, e_978⟩ | ⟨rfl, e_979, e_980⟩
    · exact absurd (e_957.symm.trans e_959) (distinctMessages m56.term m17.term (by decide +kernel))
    · decide
    · exact absurd (e_957.symm.trans e_963) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_957.symm.trans e_965) (distinctMessages m56.term m2.term (by decide +kernel))
    · exact absurd (e_957.symm.trans e_967) (distinctMessages m56.term m109.term (by decide +kernel))
    · exact absurd (e_957.symm.trans e_969) (distinctMessages m56.term m107.term (by decide +kernel))
    · exact absurd (e_957.symm.trans e_971) (distinctMessages m56.term m105.term (by decide +kernel))
    · exact absurd (e_957.symm.trans e_973) (distinctMessages m56.term m34.term (by decide +kernel))
    · exact absurd (e_957.symm.trans e_975) (distinctMessages m56.term m35.term (by decide +kernel))
    · exact absurd (e_957.symm.trans e_977) (distinctMessages m56.term m194.term (by decide +kernel))
    · exact absurd (e_957.symm.trans e_979) (distinctMessages m56.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_932 with ⟨rfl, e_983, e_984⟩ | ⟨rfl, e_985, e_986⟩ | ⟨rfl, e_987, e_988⟩ | ⟨rfl, e_989, e_990⟩ | ⟨rfl, e_991, e_992⟩ | ⟨rfl, e_993, e_994⟩ | ⟨rfl, e_995, e_996⟩ | ⟨rfl, e_997, e_998⟩ | ⟨rfl, e_999, e_1000⟩ | ⟨rfl, e_1001, e_1002⟩ | ⟨rfl, e_1003, e_1004⟩
    · exact absurd (e_981.symm.trans e_983) (distinctMessages m57.term m17.term (by decide +kernel))
    · exact absurd (e_981.symm.trans e_985) (distinctMessages m57.term m56.term (by decide +kernel))
    · decide
    · exact absurd (e_981.symm.trans e_989) (distinctMessages m57.term m2.term (by decide +kernel))
    · exact absurd (e_981.symm.trans e_991) (distinctMessages m57.term m109.term (by decide +kernel))
    · exact absurd (e_981.symm.trans e_993) (distinctMessages m57.term m107.term (by decide +kernel))
    · exact absurd (e_981.symm.trans e_995) (distinctMessages m57.term m105.term (by decide +kernel))
    · exact absurd (e_981.symm.trans e_997) (distinctMessages m57.term m34.term (by decide +kernel))
    · exact absurd (e_981.symm.trans e_999) (distinctMessages m57.term m35.term (by decide +kernel))
    · exact absurd (e_981.symm.trans e_1001) (distinctMessages m57.term m194.term (by decide +kernel))
    · exact absurd (e_981.symm.trans e_1003) (distinctMessages m57.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_932 with ⟨rfl, e_1007, e_1008⟩ | ⟨rfl, e_1009, e_1010⟩ | ⟨rfl, e_1011, e_1012⟩ | ⟨rfl, e_1013, e_1014⟩ | ⟨rfl, e_1015, e_1016⟩ | ⟨rfl, e_1017, e_1018⟩ | ⟨rfl, e_1019, e_1020⟩ | ⟨rfl, e_1021, e_1022⟩ | ⟨rfl, e_1023, e_1024⟩ | ⟨rfl, e_1025, e_1026⟩ | ⟨rfl, e_1027, e_1028⟩
    · exact absurd (e_1005.symm.trans e_1007) (distinctMessages m2.term m17.term (by decide +kernel))
    · exact absurd (e_1005.symm.trans e_1009) (distinctMessages m2.term m56.term (by decide +kernel))
    · exact absurd (e_1005.symm.trans e_1011) (distinctMessages m2.term m57.term (by decide +kernel))
    · decide
    · exact absurd (e_1005.symm.trans e_1015) (distinctMessages m2.term m109.term (by decide +kernel))
    · exact absurd (e_1005.symm.trans e_1017) (distinctMessages m2.term m107.term (by decide +kernel))
    · exact absurd (e_1005.symm.trans e_1019) (distinctMessages m2.term m105.term (by decide +kernel))
    · exact absurd (e_1005.symm.trans e_1021) (distinctMessages m2.term m34.term (by decide +kernel))
    · exact absurd (e_1005.symm.trans e_1023) (distinctMessages m2.term m35.term (by decide +kernel))
    · exact absurd (e_1005.symm.trans e_1025) (distinctMessages m2.term m194.term (by decide +kernel))
    · exact absurd (e_1005.symm.trans e_1027) (distinctMessages m2.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_932 with ⟨rfl, e_1031, e_1032⟩ | ⟨rfl, e_1033, e_1034⟩ | ⟨rfl, e_1035, e_1036⟩ | ⟨rfl, e_1037, e_1038⟩ | ⟨rfl, e_1039, e_1040⟩ | ⟨rfl, e_1041, e_1042⟩ | ⟨rfl, e_1043, e_1044⟩ | ⟨rfl, e_1045, e_1046⟩ | ⟨rfl, e_1047, e_1048⟩ | ⟨rfl, e_1049, e_1050⟩ | ⟨rfl, e_1051, e_1052⟩
    · exact absurd (e_1029.symm.trans e_1031) (distinctMessages m109.term m17.term (by decide +kernel))
    · exact absurd (e_1029.symm.trans e_1033) (distinctMessages m109.term m56.term (by decide +kernel))
    · exact absurd (e_1029.symm.trans e_1035) (distinctMessages m109.term m57.term (by decide +kernel))
    · exact absurd (e_1029.symm.trans e_1037) (distinctMessages m109.term m2.term (by decide +kernel))
    · decide
    · exact absurd (e_1029.symm.trans e_1041) (distinctMessages m109.term m107.term (by decide +kernel))
    · exact absurd (e_1029.symm.trans e_1043) (distinctMessages m109.term m105.term (by decide +kernel))
    · exact absurd (e_1029.symm.trans e_1045) (distinctMessages m109.term m34.term (by decide +kernel))
    · exact absurd (e_1029.symm.trans e_1047) (distinctMessages m109.term m35.term (by decide +kernel))
    · exact absurd (e_1029.symm.trans e_1049) (distinctMessages m109.term m194.term (by decide +kernel))
    · exact absurd (e_1029.symm.trans e_1051) (distinctMessages m109.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_932 with ⟨rfl, e_1055, e_1056⟩ | ⟨rfl, e_1057, e_1058⟩ | ⟨rfl, e_1059, e_1060⟩ | ⟨rfl, e_1061, e_1062⟩ | ⟨rfl, e_1063, e_1064⟩ | ⟨rfl, e_1065, e_1066⟩ | ⟨rfl, e_1067, e_1068⟩ | ⟨rfl, e_1069, e_1070⟩ | ⟨rfl, e_1071, e_1072⟩ | ⟨rfl, e_1073, e_1074⟩ | ⟨rfl, e_1075, e_1076⟩
    · exact absurd (e_1053.symm.trans e_1055) (distinctMessages m107.term m17.term (by decide +kernel))
    · exact absurd (e_1053.symm.trans e_1057) (distinctMessages m107.term m56.term (by decide +kernel))
    · exact absurd (e_1053.symm.trans e_1059) (distinctMessages m107.term m57.term (by decide +kernel))
    · exact absurd (e_1053.symm.trans e_1061) (distinctMessages m107.term m2.term (by decide +kernel))
    · exact absurd (e_1053.symm.trans e_1063) (distinctMessages m107.term m109.term (by decide +kernel))
    · decide
    · exact absurd (e_1053.symm.trans e_1067) (distinctMessages m107.term m105.term (by decide +kernel))
    · exact absurd (e_1053.symm.trans e_1069) (distinctMessages m107.term m34.term (by decide +kernel))
    · exact absurd (e_1053.symm.trans e_1071) (distinctMessages m107.term m35.term (by decide +kernel))
    · exact absurd (e_1053.symm.trans e_1073) (distinctMessages m107.term m194.term (by decide +kernel))
    · exact absurd (e_1053.symm.trans e_1075) (distinctMessages m107.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_932 with ⟨rfl, e_1079, e_1080⟩ | ⟨rfl, e_1081, e_1082⟩ | ⟨rfl, e_1083, e_1084⟩ | ⟨rfl, e_1085, e_1086⟩ | ⟨rfl, e_1087, e_1088⟩ | ⟨rfl, e_1089, e_1090⟩ | ⟨rfl, e_1091, e_1092⟩ | ⟨rfl, e_1093, e_1094⟩ | ⟨rfl, e_1095, e_1096⟩ | ⟨rfl, e_1097, e_1098⟩ | ⟨rfl, e_1099, e_1100⟩
    · exact absurd (e_1077.symm.trans e_1079) (distinctMessages m105.term m17.term (by decide +kernel))
    · exact absurd (e_1077.symm.trans e_1081) (distinctMessages m105.term m56.term (by decide +kernel))
    · exact absurd (e_1077.symm.trans e_1083) (distinctMessages m105.term m57.term (by decide +kernel))
    · exact absurd (e_1077.symm.trans e_1085) (distinctMessages m105.term m2.term (by decide +kernel))
    · exact absurd (e_1077.symm.trans e_1087) (distinctMessages m105.term m109.term (by decide +kernel))
    · exact absurd (e_1077.symm.trans e_1089) (distinctMessages m105.term m107.term (by decide +kernel))
    · decide
    · exact absurd (e_1077.symm.trans e_1093) (distinctMessages m105.term m34.term (by decide +kernel))
    · exact absurd (e_1077.symm.trans e_1095) (distinctMessages m105.term m35.term (by decide +kernel))
    · exact absurd (e_1077.symm.trans e_1097) (distinctMessages m105.term m194.term (by decide +kernel))
    · exact absurd (e_1077.symm.trans e_1099) (distinctMessages m105.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_932 with ⟨rfl, e_1103, e_1104⟩ | ⟨rfl, e_1105, e_1106⟩ | ⟨rfl, e_1107, e_1108⟩ | ⟨rfl, e_1109, e_1110⟩ | ⟨rfl, e_1111, e_1112⟩ | ⟨rfl, e_1113, e_1114⟩ | ⟨rfl, e_1115, e_1116⟩ | ⟨rfl, e_1117, e_1118⟩ | ⟨rfl, e_1119, e_1120⟩ | ⟨rfl, e_1121, e_1122⟩ | ⟨rfl, e_1123, e_1124⟩
    · exact absurd (e_1101.symm.trans e_1103) (distinctMessages m34.term m17.term (by decide +kernel))
    · exact absurd (e_1101.symm.trans e_1105) (distinctMessages m34.term m56.term (by decide +kernel))
    · exact absurd (e_1101.symm.trans e_1107) (distinctMessages m34.term m57.term (by decide +kernel))
    · exact absurd (e_1101.symm.trans e_1109) (distinctMessages m34.term m2.term (by decide +kernel))
    · exact absurd (e_1101.symm.trans e_1111) (distinctMessages m34.term m109.term (by decide +kernel))
    · exact absurd (e_1101.symm.trans e_1113) (distinctMessages m34.term m107.term (by decide +kernel))
    · exact absurd (e_1101.symm.trans e_1115) (distinctMessages m34.term m105.term (by decide +kernel))
    · decide
    · exact absurd (e_1101.symm.trans e_1119) (distinctMessages m34.term m35.term (by decide +kernel))
    · exact absurd (e_1101.symm.trans e_1121) (distinctMessages m34.term m194.term (by decide +kernel))
    · exact absurd (e_1101.symm.trans e_1123) (distinctMessages m34.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_932 with ⟨rfl, e_1127, e_1128⟩ | ⟨rfl, e_1129, e_1130⟩ | ⟨rfl, e_1131, e_1132⟩ | ⟨rfl, e_1133, e_1134⟩ | ⟨rfl, e_1135, e_1136⟩ | ⟨rfl, e_1137, e_1138⟩ | ⟨rfl, e_1139, e_1140⟩ | ⟨rfl, e_1141, e_1142⟩ | ⟨rfl, e_1143, e_1144⟩ | ⟨rfl, e_1145, e_1146⟩ | ⟨rfl, e_1147, e_1148⟩
    · exact absurd (e_1125.symm.trans e_1127) (distinctMessages m35.term m17.term (by decide +kernel))
    · exact absurd (e_1125.symm.trans e_1129) (distinctMessages m35.term m56.term (by decide +kernel))
    · exact absurd (e_1125.symm.trans e_1131) (distinctMessages m35.term m57.term (by decide +kernel))
    · exact absurd (e_1125.symm.trans e_1133) (distinctMessages m35.term m2.term (by decide +kernel))
    · exact absurd (e_1125.symm.trans e_1135) (distinctMessages m35.term m109.term (by decide +kernel))
    · exact absurd (e_1125.symm.trans e_1137) (distinctMessages m35.term m107.term (by decide +kernel))
    · exact absurd (e_1125.symm.trans e_1139) (distinctMessages m35.term m105.term (by decide +kernel))
    · exact absurd (e_1125.symm.trans e_1141) (distinctMessages m35.term m34.term (by decide +kernel))
    · decide
    · exact absurd (e_1125.symm.trans e_1145) (distinctMessages m35.term m194.term (by decide +kernel))
    · exact absurd (e_1125.symm.trans e_1147) (distinctMessages m35.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_932 with ⟨rfl, e_1151, e_1152⟩ | ⟨rfl, e_1153, e_1154⟩ | ⟨rfl, e_1155, e_1156⟩ | ⟨rfl, e_1157, e_1158⟩ | ⟨rfl, e_1159, e_1160⟩ | ⟨rfl, e_1161, e_1162⟩ | ⟨rfl, e_1163, e_1164⟩ | ⟨rfl, e_1165, e_1166⟩ | ⟨rfl, e_1167, e_1168⟩ | ⟨rfl, e_1169, e_1170⟩ | ⟨rfl, e_1171, e_1172⟩
    · exact absurd (e_1149.symm.trans e_1151) (distinctMessages m194.term m17.term (by decide +kernel))
    · exact absurd (e_1149.symm.trans e_1153) (distinctMessages m194.term m56.term (by decide +kernel))
    · exact absurd (e_1149.symm.trans e_1155) (distinctMessages m194.term m57.term (by decide +kernel))
    · exact absurd (e_1149.symm.trans e_1157) (distinctMessages m194.term m2.term (by decide +kernel))
    · exact absurd (e_1149.symm.trans e_1159) (distinctMessages m194.term m109.term (by decide +kernel))
    · exact absurd (e_1149.symm.trans e_1161) (distinctMessages m194.term m107.term (by decide +kernel))
    · exact absurd (e_1149.symm.trans e_1163) (distinctMessages m194.term m105.term (by decide +kernel))
    · exact absurd (e_1149.symm.trans e_1165) (distinctMessages m194.term m34.term (by decide +kernel))
    · exact absurd (e_1149.symm.trans e_1167) (distinctMessages m194.term m35.term (by decide +kernel))
    · decide
    · exact absurd (e_1149.symm.trans e_1171) (distinctMessages m194.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_932 with ⟨rfl, e_1175, e_1176⟩ | ⟨rfl, e_1177, e_1178⟩ | ⟨rfl, e_1179, e_1180⟩ | ⟨rfl, e_1181, e_1182⟩ | ⟨rfl, e_1183, e_1184⟩ | ⟨rfl, e_1185, e_1186⟩ | ⟨rfl, e_1187, e_1188⟩ | ⟨rfl, e_1189, e_1190⟩ | ⟨rfl, e_1191, e_1192⟩ | ⟨rfl, e_1193, e_1194⟩ | ⟨rfl, e_1195, e_1196⟩
    · exact absurd (e_1173.symm.trans e_1175) (distinctMessages m55.term m17.term (by decide +kernel))
    · exact absurd (e_1173.symm.trans e_1177) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_1173.symm.trans e_1179) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact absurd (e_1173.symm.trans e_1181) (distinctMessages m55.term m2.term (by decide +kernel))
    · exact absurd (e_1173.symm.trans e_1183) (distinctMessages m55.term m109.term (by decide +kernel))
    · exact absurd (e_1173.symm.trans e_1185) (distinctMessages m55.term m107.term (by decide +kernel))
    · exact absurd (e_1173.symm.trans e_1187) (distinctMessages m55.term m105.term (by decide +kernel))
    · exact absurd (e_1173.symm.trans e_1189) (distinctMessages m55.term m34.term (by decide +kernel))
    · exact absurd (e_1173.symm.trans e_1191) (distinctMessages m55.term m35.term (by decide +kernel))
    · exact absurd (e_1173.symm.trans e_1193) (distinctMessages m55.term m194.term (by decide +kernel))
    · decide

private theorem law_Naming_Structure : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.Naming_Structure.deep := by
  intro θ _
  change (∀ (msg_zone : Message), InDomain sourceTheory.sig .msg msg_zone → (∀ (msg_name : Message), InDomain sourceTheory.sig .msg msg_name → (∀ (time_i : Rat), ((observed "NameInZone" [cls msg_zone, cls msg_name] time_i) → (((EqE sourceTheory.sig.equations msg_zone m13.term) ∧ (EqE sourceTheory.sig.equations msg_name m138.term)) ∨ ((EqE sourceTheory.sig.equations msg_zone m43.term) ∧ (EqE sourceTheory.sig.equations msg_name m138.term)))))))
  intro x_1197 _ x_1198 _ t_1199
  rintro h_1200
  rcases rowsA_NameInZone h_1200 with ⟨rfl, e_1201, e_1202⟩
  refine Or.inr (?_)
  refine ⟨?_, ?_⟩
  · exact Msg.cls_eq_iff.mp e_1201
  · exact Msg.cls_eq_iff.mp e_1202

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

theorem proof : RHINE_Protocol_NSDI23_Revision.Attack_Delegated_Case_2 := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  change (∃ (msg_P : Message), InDomain sourceTheory.sig .msg msg_P ∧ (∃ (msg_C_0 : Message), InDomain sourceTheory.sig .msg msg_C_0 ∧ (∃ (msg_zskC_0 : Message), InDomain sourceTheory.sig .msg msg_zskC_0 ∧ (∃ (msg_CA_0 : Message), InDomain sourceTheory.sig .msg msg_CA_0 ∧ (∃ (msg_L1_0 : Message), InDomain sourceTheory.sig .msg msg_L1_0 ∧ (∃ (msg_L2_0 : Message), InDomain sourceTheory.sig .msg msg_L2_0 ∧ (∃ (msg_zskC : Message), InDomain sourceTheory.sig .msg msg_zskC ∧ (∃ (msg_CA : Message), InDomain sourceTheory.sig .msg msg_CA ∧ (∃ (msg_L1 : Message), InDomain sourceTheory.sig .msg msg_L1 ∧ (∃ (msg_L2 : Message), InDomain sourceTheory.sig .msg msg_L2 ∧ (∃ (msg_epoch : Message), InDomain sourceTheory.sig .msg msg_epoch ∧ (∃ (msg_zone : Message), InDomain sourceTheory.sig .msg msg_zone ∧ (∃ (msg_U : Message), InDomain sourceTheory.sig .msg msg_U ∧ (∃ (time_i1 : Rat), (∃ (time_i2 : Rat), (∃ (time_j1 : Rat), (∃ (time_j2 : Rat), (∃ (time_j3 : Rat), ((observed "ChildZoneDelegated" [cls m32.term, cls m43.term, cls msg_P, cls msg_C_0, cls msg_zskC_0, cls msg_CA_0, cls msg_L1_0, cls msg_L2_0] time_i1) ∧ ((observed "UserAcceptAnswer" [cls msg_epoch, cls msg_zone, cls msg_U, cls m138.term, cls (.app "pk" [msg_zskC]), cls msg_CA, cls msg_L1, cls msg_L2] time_i2) ∧ (((EqE sourceTheory.sig.equations msg_epoch m143.term) ∨ (EqE sourceTheory.sig.equations msg_epoch m210.term)) ∧ (((EqE sourceTheory.sig.equations msg_zone m43.term) ∧ (¬ (EqE sourceTheory.sig.equations msg_zskC_0 msg_zskC))) ∧ ((observed "Compromised" [cls msg_CA] time_j1) ∧ ((observed "Compromised" [cls msg_L1] time_j2) ∧ ((observed "Compromised" [cls msg_L2] time_j3) ∧ (¬ (∃ (time_k : Rat), (observed "Compromised" [cls msg_P] time_k))))))))))))))))))))))))))))
  refine ⟨m4.term, m4.built, m2.term, m2.built, m53.term, m53.built, m55.term, m55.built, m56.term, m56.built, m57.term, m57.built, m142.term, m142.built, m55.term, m55.built, m56.term, m56.built, m57.term, m57.built, m143.term, m143.built, m43.term, m43.built, m208.term, m208.built, 134, 192, 44, 13, 16, ?_⟩
  refine ⟨?_, ?_⟩
  · exact (hasAction_sound (i := 133) (rep := rep) («as» := witness) (name := "ChildZoneDelegated") (args := [m32.term, m43.term, m4.term, m2.term, m53.term, m55.term, m56.term, m57.term]) (by decide +kernel))
  · refine ⟨?_, ?_⟩
    · exact (hasAction_sound (i := 191) (rep := rep) («as» := witness) (name := "UserAcceptAnswer") (args := [m143.term, m43.term, m208.term, m138.term, (.app "pk" [m142.term]), m55.term, m56.term, m57.term]) (by decide +kernel))
    · refine ⟨?_, ?_⟩
      · refine Or.inl ?_
        exact EqE.refl _
      · refine ⟨?_, ?_⟩
        · refine ⟨?_, ?_⟩
          · exact EqE.refl _
          · intro h_1203
            exact absurd (Msg.cls_eq_iff.mpr h_1203) (distinctMessages m53.term m142.term (by decide +kernel))
        · refine ⟨?_, ?_⟩
          · exact (hasAction_sound (i := 43) (rep := rep) («as» := witness) (name := "Compromised") (args := [m55.term]) (by decide +kernel))
          · refine ⟨?_, ?_⟩
            · exact (hasAction_sound (i := 12) (rep := rep) («as» := witness) (name := "Compromised") (args := [m56.term]) (by decide +kernel))
            · refine ⟨?_, ?_⟩
              · exact (hasAction_sound (i := 15) (rep := rep) («as» := witness) (name := "Compromised") (args := [m57.term]) (by decide +kernel))
              · rintro ⟨t_1205, h_1206⟩
                rcases rowsA_Compromised h_1206 with ⟨rfl, e_1207⟩ | ⟨rfl, e_1208⟩ | ⟨rfl, e_1209⟩ | ⟨rfl, e_1210⟩ | ⟨rfl, e_1211⟩ | ⟨rfl, e_1212⟩ | ⟨rfl, e_1213⟩ | ⟨rfl, e_1214⟩
                · exact absurd e_1207 (distinctMessages m4.term m56.term (by decide +kernel))
                · exact absurd e_1208 (distinctMessages m4.term m57.term (by decide +kernel))
                · exact absurd e_1209 (distinctMessages m4.term m107.term (by decide +kernel))
                · exact absurd e_1210 (distinctMessages m4.term m105.term (by decide +kernel))
                · exact absurd e_1211 (distinctMessages m4.term m109.term (by decide +kernel))
                · exact absurd e_1212 (distinctMessages m4.term m56.term (by decide +kernel))
                · exact absurd e_1213 (distinctMessages m4.term m57.term (by decide +kernel))
                · exact absurd e_1214 (distinctMessages m4.term m55.term (by decide +kernel))

#tamarin_check_axioms proof

end RHINE_Protocol_NSDI23_Revision.Attack_Delegated_Case_2
