import TamarinDyLean.ProtocolProofs.GroundSingle
import External.rhine.rhine_model.Trace
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace RHINE_Protocol_NSDI23_Revision.Attack_Fresh_Case_2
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
private def m135 : Value sourceTheory.sig := .pub "$C"
private def m136 : Value sourceTheory.sig := .app "verify" [m129, m128, m132] (by decide)
private def m137 : Value sourceTheory.sig := .app "true" [] (by decide)
private def m138 : Value sourceTheory.sig := .app "verify" [m121, m116, m133] (by decide)
private def m139 : Value sourceTheory.sig := .app "verify" [m122, m120, m134] (by decide)
private def m140 : Value sourceTheory.sig := .app "verify" [m75, m74, m47] (by decide)
private def m141 : Value sourceTheory.sig := .app "verify" [m98, m87, m49] (by decide)
private def m142 : Value sourceTheory.sig := .app "verify" [m96, m90, m51] (by decide)
private def m143 : Value sourceTheory.sig := .app "verify" [m95, m94, m49] (by decide)
private def m144 : Value sourceTheory.sig := .pub "Role_Zone"
private def m145 : Value sourceTheory.sig := .pub "Role_CA"
private def m146 : Value sourceTheory.sig := .pub "Role_Logger"
private def m147 : Value sourceTheory.sig := .pub "Child_Init"
private def m148 : Value sourceTheory.sig := .app "pair" [m147, m53] (by decide)
private def m149 : Value sourceTheory.sig := .pub "Parent_Init"
private def m150 : Value sourceTheory.sig := .pub "DT_Global_Init_Log"
private def m151 : Value sourceTheory.sig := .app "pair" [m147, m44] (by decide)
private def m152 : Value sourceTheory.sig := .pub "Child_Key_Registered"
private def m153 : Value sourceTheory.sig := .app "pair" [m152, m43] (by decide)
private def m154 : Value sourceTheory.sig := .pub "Fake_RCert"
private def m155 : Value sourceTheory.sig := .pub "DT_Aggregate_T0"
private def m156 : Value sourceTheory.sig := .pub "Child_Accept"
private def m157 : Value sourceTheory.sig := .app "pair" [m156, m32] (by decide)
private def m158 : Value sourceTheory.sig := .pub "NameX"
private def m159 : Value sourceTheory.sig := .app "name" [m158] (by decide)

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
        publicNames := [("C", "$C.1"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_ChildKeyRegistered {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ChildKeyRegistered" xs q) :
    (q = 40 ∧ xs = [cls m32.term, cls m43.term, cls m4.term, cls m135.term, cls m45.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(40, [m32.term, m43.term, m4.term, m135.term, m45.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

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
    (q = 132 ∧ xs = [cls m136.term, cls m137.term]) ∨
    (q = 132 ∧ xs = [cls m138.term, cls m137.term]) ∨
    (q = 132 ∧ xs = [cls m139.term, cls m137.term]) ∨
    (q = 134 ∧ xs = [cls m140.term, cls m137.term]) ∨
    (q = 134 ∧ xs = [cls m141.term, cls m137.term]) ∨
    (q = 134 ∧ xs = [cls m142.term, cls m137.term]) ∨
    (q = 134 ∧ xs = [cls m143.term, cls m137.term]) ∨
    (q = 134 ∧ xs = [cls m91.term, cls m91.term]) ∨
    (q = 134 ∧ xs = [cls m78.term, cls m78.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(132, [m136.term, m137.term]), (132, [m138.term, m137.term]), (132, [m139.term, m137.term]), (134, [m140.term, m137.term]), (134, [m141.term, m137.term]), (134, [m142.term, m137.term]), (134, [m143.term, m137.term]), (134, [m91.term, m91.term]), (134, [m78.term, m78.term])] at hr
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

private theorem possibilities_IsType {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "IsType" xs q) :
    (q = 18 ∧ xs = [cls m144.term, cls m2.term]) ∨
    (q = 35 ∧ xs = [cls m144.term, cls m4.term]) ∨
    (q = 35 ∧ xs = [cls m145.term, cls m17.term]) ∨
    (q = 35 ∧ xs = [cls m146.term, cls m34.term]) ∨
    (q = 35 ∧ xs = [cls m146.term, cls m35.term]) ∨
    (q = 38 ∧ xs = [cls m144.term, cls m135.term]) ∨
    (q = 45 ∧ xs = [cls m145.term, cls m55.term]) ∨
    (q = 45 ∧ xs = [cls m146.term, cls m56.term]) ∨
    (q = 45 ∧ xs = [cls m146.term, cls m57.term]) ∨
    (q = 46 ∧ xs = [cls m145.term, cls m55.term]) ∨
    (q = 46 ∧ xs = [cls m146.term, cls m56.term]) ∨
    (q = 46 ∧ xs = [cls m146.term, cls m57.term]) ∨
    (q = 132 ∧ xs = [cls m145.term, cls m109.term]) ∨
    (q = 132 ∧ xs = [cls m146.term, cls m107.term]) ∨
    (q = 132 ∧ xs = [cls m146.term, cls m105.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(18, [m144.term, m2.term]), (35, [m144.term, m4.term]), (35, [m145.term, m17.term]), (35, [m146.term, m34.term]), (35, [m146.term, m35.term]), (38, [m144.term, m135.term]), (45, [m145.term, m55.term]), (45, [m146.term, m56.term]), (45, [m146.term, m57.term]), (46, [m145.term, m55.term]), (46, [m146.term, m56.term]), (46, [m146.term, m57.term]), (132, [m145.term, m109.term]), (132, [m146.term, m107.term]), (132, [m146.term, m105.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))))))))))))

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
    (q = 38 ∧ xs = [cls m135.term, cls m44.term]) ∨
    (q = 43 ∧ xs = [cls m55.term, cls m46.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(10, [m17.term, m38.term]), (12, [m56.term, m48.term]), (15, [m57.term, m50.term]), (18, [m2.term, m53.term]), (20, [m109.term, m127.term]), (22, [m107.term, m115.term]), (24, [m105.term, m119.term]), (26, [m34.term, m7.term]), (33, [m35.term, m9.term]), (38, [m135.term, m44.term]), (43, [m55.term, m46.term])] at hr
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
    (q = 35 ∧ xs = [cls m17.term, cls m34.term]) ∨
    (q = 35 ∧ xs = [cls m17.term, cls m35.term]) ∨
    (q = 35 ∧ xs = [cls m34.term, cls m35.term]) ∨
    (q = 46 ∧ xs = [cls m55.term, cls m56.term]) ∨
    (q = 46 ∧ xs = [cls m55.term, cls m57.term]) ∨
    (q = 46 ∧ xs = [cls m56.term, cls m57.term]) ∨
    (q = 132 ∧ xs = [cls m109.term, cls m107.term]) ∨
    (q = 132 ∧ xs = [cls m109.term, cls m105.term]) ∨
    (q = 132 ∧ xs = [cls m107.term, cls m105.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(35, [m17.term, m34.term]), (35, [m17.term, m35.term]), (35, [m34.term, m35.term]), (46, [m55.term, m56.term]), (46, [m55.term, m57.term]), (46, [m56.term, m57.term]), (132, [m109.term, m107.term]), (132, [m109.term, m105.term]), (132, [m107.term, m105.term])] at hr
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

private theorem possibilities_OnlyOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyOnce" xs q) :
    (q = 18 ∧ xs = [cls m148.term]) ∨
    (q = 35 ∧ xs = [cls m149.term]) ∨
    (q = 36 ∧ xs = [cls m150.term]) ∨
    (q = 38 ∧ xs = [cls m151.term]) ∨
    (q = 40 ∧ xs = [cls m153.term]) ∨
    (q = 45 ∧ xs = [cls m154.term]) ∨
    (q = 132 ∧ xs = [cls m155.term]) ∨
    (q = 134 ∧ xs = [cls m157.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(18, [m148.term]), (35, [m149.term]), (36, [m150.term]), (38, [m151.term]), (40, [m153.term]), (45, [m154.term]), (132, [m155.term]), (134, [m157.term])] at hr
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
    (q = 132 ∧ a0 = cls m136.term ∧ a1 = cls m137.term) ∨
    (q = 132 ∧ a0 = cls m138.term ∧ a1 = cls m137.term) ∨
    (q = 132 ∧ a0 = cls m139.term ∧ a1 = cls m137.term) ∨
    (q = 134 ∧ a0 = cls m140.term ∧ a1 = cls m137.term) ∨
    (q = 134 ∧ a0 = cls m141.term ∧ a1 = cls m137.term) ∨
    (q = 134 ∧ a0 = cls m142.term ∧ a1 = cls m137.term) ∨
    (q = 134 ∧ a0 = cls m143.term ∧ a1 = cls m137.term) ∨
    (q = 134 ∧ a0 = cls m91.term ∧ a1 = cls m91.term) ∨
    (q = 134 ∧ a0 = cls m78.term ∧ a1 = cls m78.term) := by
  rcases possibilities_Eq h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inl ⟨hq, e0, e1⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inl ⟨hq, e0, e1⟩)
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0, e1⟩))))))))

private theorem rowsA_IsType {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "IsType" [a0, a1] q) :
    (q = 18 ∧ a0 = cls m144.term ∧ a1 = cls m2.term) ∨
    (q = 35 ∧ a0 = cls m144.term ∧ a1 = cls m4.term) ∨
    (q = 35 ∧ a0 = cls m145.term ∧ a1 = cls m17.term) ∨
    (q = 35 ∧ a0 = cls m146.term ∧ a1 = cls m34.term) ∨
    (q = 35 ∧ a0 = cls m146.term ∧ a1 = cls m35.term) ∨
    (q = 38 ∧ a0 = cls m144.term ∧ a1 = cls m135.term) ∨
    (q = 45 ∧ a0 = cls m145.term ∧ a1 = cls m55.term) ∨
    (q = 45 ∧ a0 = cls m146.term ∧ a1 = cls m56.term) ∨
    (q = 45 ∧ a0 = cls m146.term ∧ a1 = cls m57.term) ∨
    (q = 46 ∧ a0 = cls m145.term ∧ a1 = cls m55.term) ∨
    (q = 46 ∧ a0 = cls m146.term ∧ a1 = cls m56.term) ∨
    (q = 46 ∧ a0 = cls m146.term ∧ a1 = cls m57.term) ∨
    (q = 132 ∧ a0 = cls m145.term ∧ a1 = cls m109.term) ∨
    (q = 132 ∧ a0 = cls m146.term ∧ a1 = cls m107.term) ∨
    (q = 132 ∧ a0 = cls m146.term ∧ a1 = cls m105.term) := by
  rcases possibilities_IsType h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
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
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0, e1⟩))))))))))))))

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
    (q = 38 ∧ a0 = cls m135.term ∧ a1 = cls m44.term) ∨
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
    (q = 132 ∧ a0 = cls m107.term ∧ a1 = cls m105.term) := by
  rcases possibilities_NotEq h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inl ⟨hq, e0, e1⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inl ⟨hq, e0, e1⟩)
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1⟩)))))))
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0, e1⟩))))))))

private theorem rowsA_OnlyOnce {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "OnlyOnce" [a0] q) :
    (q = 18 ∧ a0 = cls m148.term) ∨
    (q = 35 ∧ a0 = cls m149.term) ∨
    (q = 36 ∧ a0 = cls m150.term) ∨
    (q = 38 ∧ a0 = cls m151.term) ∨
    (q = 40 ∧ a0 = cls m153.term) ∨
    (q = 45 ∧ a0 = cls m154.term) ∨
    (q = 132 ∧ a0 = cls m155.term) ∨
    (q = 134 ∧ a0 = cls m157.term) := by
  rcases possibilities_OnlyOnce h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; exact Or.inl ⟨hq, e0⟩
  · injection hx with e0 hx; exact Or.inr (Or.inl ⟨hq, e0⟩)
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0⟩)))))))

private theorem law_Equality : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.Equality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Eq" [cls msg_x, cls msg_y] time_i) → (EqE sourceTheory.sig.equations msg_x msg_y)))))
  intro x_0 _ x_1 _ t_2
  rintro h_3
  rcases rowsA_Eq h_3 with ⟨rfl, e_4, e_5⟩ | ⟨rfl, e_6, e_7⟩ | ⟨rfl, e_8, e_9⟩ | ⟨rfl, e_10, e_11⟩ | ⟨rfl, e_12, e_13⟩ | ⟨rfl, e_14, e_15⟩ | ⟨rfl, e_16, e_17⟩ | ⟨rfl, e_18, e_19⟩ | ⟨rfl, e_20, e_21⟩
  · exact Msg.cls_eq_iff.mp ((e_4.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m136.term = rep.repr m137.term)).trans (rep.sound _)))).trans e_5.symm)
  · exact Msg.cls_eq_iff.mp ((e_6.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m138.term = rep.repr m137.term)).trans (rep.sound _)))).trans e_7.symm)
  · exact Msg.cls_eq_iff.mp ((e_8.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m139.term = rep.repr m137.term)).trans (rep.sound _)))).trans e_9.symm)
  · exact Msg.cls_eq_iff.mp ((e_10.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m140.term = rep.repr m137.term)).trans (rep.sound _)))).trans e_11.symm)
  · exact Msg.cls_eq_iff.mp ((e_12.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m141.term = rep.repr m137.term)).trans (rep.sound _)))).trans e_13.symm)
  · exact Msg.cls_eq_iff.mp ((e_14.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m142.term = rep.repr m137.term)).trans (rep.sound _)))).trans e_15.symm)
  · exact Msg.cls_eq_iff.mp ((e_16.trans ((rep.sound _).symm.trans ((congrArg _ (by decide +kernel : rep.repr m143.term = rep.repr m137.term)).trans (rep.sound _)))).trans e_17.symm)
  · exact Msg.cls_eq_iff.mp (e_18.trans e_19.symm)
  · exact Msg.cls_eq_iff.mp (e_20.trans e_21.symm)

private theorem law_Inequality : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.Inequality.deep := by
  intro θ _
  change (¬ (∃ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x ∧ (∃ (time_i : Rat), (observed "NotEq" [cls msg_x, cls msg_x] time_i))))
  rintro ⟨x_23, _, t_24, h_25⟩
  rcases rowsA_NotEq h_25 with ⟨rfl, e_26, e_27⟩ | ⟨rfl, e_28, e_29⟩ | ⟨rfl, e_30, e_31⟩ | ⟨rfl, e_32, e_33⟩ | ⟨rfl, e_34, e_35⟩ | ⟨rfl, e_36, e_37⟩ | ⟨rfl, e_38, e_39⟩ | ⟨rfl, e_40, e_41⟩ | ⟨rfl, e_42, e_43⟩
  · exact absurd (e_26.symm.trans e_27) (distinctMessages m17.term m34.term (by decide +kernel))
  · exact absurd (e_28.symm.trans e_29) (distinctMessages m17.term m35.term (by decide +kernel))
  · exact absurd (e_30.symm.trans e_31) (distinctMessages m34.term m35.term (by decide +kernel))
  · exact absurd (e_32.symm.trans e_33) (distinctMessages m55.term m56.term (by decide +kernel))
  · exact absurd (e_34.symm.trans e_35) (distinctMessages m55.term m57.term (by decide +kernel))
  · exact absurd (e_36.symm.trans e_37) (distinctMessages m56.term m57.term (by decide +kernel))
  · exact absurd (e_38.symm.trans e_39) (distinctMessages m109.term m107.term (by decide +kernel))
  · exact absurd (e_40.symm.trans e_41) (distinctMessages m109.term m105.term (by decide +kernel))
  · exact absurd (e_42.symm.trans e_43) (distinctMessages m107.term m105.term (by decide +kernel))

private theorem law_OnlyOnce : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.OnlyOnce.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyOnce" [cls msg_x] time_i) ∧ (observed "OnlyOnce" [cls msg_x] time_j)) → (time_i = time_j)))))
  intro x_44 _ t_45 t_46
  rintro ⟨h_47, h_48⟩
  rcases rowsA_OnlyOnce h_47 with ⟨rfl, e_49⟩ | ⟨rfl, e_58⟩ | ⟨rfl, e_67⟩ | ⟨rfl, e_76⟩ | ⟨rfl, e_85⟩ | ⟨rfl, e_94⟩ | ⟨rfl, e_103⟩ | ⟨rfl, e_112⟩
  · rcases rowsA_OnlyOnce h_48 with ⟨rfl, e_50⟩ | ⟨rfl, e_51⟩ | ⟨rfl, e_52⟩ | ⟨rfl, e_53⟩ | ⟨rfl, e_54⟩ | ⟨rfl, e_55⟩ | ⟨rfl, e_56⟩ | ⟨rfl, e_57⟩
    · decide
    · exact absurd (e_49.symm.trans e_51) (distinctMessages m148.term m149.term (by decide +kernel))
    · exact absurd (e_49.symm.trans e_52) (distinctMessages m148.term m150.term (by decide +kernel))
    · exact absurd (e_49.symm.trans e_53) (distinctMessages m148.term m151.term (by decide +kernel))
    · exact absurd (e_49.symm.trans e_54) (distinctMessages m148.term m153.term (by decide +kernel))
    · exact absurd (e_49.symm.trans e_55) (distinctMessages m148.term m154.term (by decide +kernel))
    · exact absurd (e_49.symm.trans e_56) (distinctMessages m148.term m155.term (by decide +kernel))
    · exact absurd (e_49.symm.trans e_57) (distinctMessages m148.term m157.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_48 with ⟨rfl, e_59⟩ | ⟨rfl, e_60⟩ | ⟨rfl, e_61⟩ | ⟨rfl, e_62⟩ | ⟨rfl, e_63⟩ | ⟨rfl, e_64⟩ | ⟨rfl, e_65⟩ | ⟨rfl, e_66⟩
    · exact absurd (e_58.symm.trans e_59) (distinctMessages m149.term m148.term (by decide +kernel))
    · decide
    · exact absurd (e_58.symm.trans e_61) (distinctMessages m149.term m150.term (by decide +kernel))
    · exact absurd (e_58.symm.trans e_62) (distinctMessages m149.term m151.term (by decide +kernel))
    · exact absurd (e_58.symm.trans e_63) (distinctMessages m149.term m153.term (by decide +kernel))
    · exact absurd (e_58.symm.trans e_64) (distinctMessages m149.term m154.term (by decide +kernel))
    · exact absurd (e_58.symm.trans e_65) (distinctMessages m149.term m155.term (by decide +kernel))
    · exact absurd (e_58.symm.trans e_66) (distinctMessages m149.term m157.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_48 with ⟨rfl, e_68⟩ | ⟨rfl, e_69⟩ | ⟨rfl, e_70⟩ | ⟨rfl, e_71⟩ | ⟨rfl, e_72⟩ | ⟨rfl, e_73⟩ | ⟨rfl, e_74⟩ | ⟨rfl, e_75⟩
    · exact absurd (e_67.symm.trans e_68) (distinctMessages m150.term m148.term (by decide +kernel))
    · exact absurd (e_67.symm.trans e_69) (distinctMessages m150.term m149.term (by decide +kernel))
    · decide
    · exact absurd (e_67.symm.trans e_71) (distinctMessages m150.term m151.term (by decide +kernel))
    · exact absurd (e_67.symm.trans e_72) (distinctMessages m150.term m153.term (by decide +kernel))
    · exact absurd (e_67.symm.trans e_73) (distinctMessages m150.term m154.term (by decide +kernel))
    · exact absurd (e_67.symm.trans e_74) (distinctMessages m150.term m155.term (by decide +kernel))
    · exact absurd (e_67.symm.trans e_75) (distinctMessages m150.term m157.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_48 with ⟨rfl, e_77⟩ | ⟨rfl, e_78⟩ | ⟨rfl, e_79⟩ | ⟨rfl, e_80⟩ | ⟨rfl, e_81⟩ | ⟨rfl, e_82⟩ | ⟨rfl, e_83⟩ | ⟨rfl, e_84⟩
    · exact absurd (e_76.symm.trans e_77) (distinctMessages m151.term m148.term (by decide +kernel))
    · exact absurd (e_76.symm.trans e_78) (distinctMessages m151.term m149.term (by decide +kernel))
    · exact absurd (e_76.symm.trans e_79) (distinctMessages m151.term m150.term (by decide +kernel))
    · decide
    · exact absurd (e_76.symm.trans e_81) (distinctMessages m151.term m153.term (by decide +kernel))
    · exact absurd (e_76.symm.trans e_82) (distinctMessages m151.term m154.term (by decide +kernel))
    · exact absurd (e_76.symm.trans e_83) (distinctMessages m151.term m155.term (by decide +kernel))
    · exact absurd (e_76.symm.trans e_84) (distinctMessages m151.term m157.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_48 with ⟨rfl, e_86⟩ | ⟨rfl, e_87⟩ | ⟨rfl, e_88⟩ | ⟨rfl, e_89⟩ | ⟨rfl, e_90⟩ | ⟨rfl, e_91⟩ | ⟨rfl, e_92⟩ | ⟨rfl, e_93⟩
    · exact absurd (e_85.symm.trans e_86) (distinctMessages m153.term m148.term (by decide +kernel))
    · exact absurd (e_85.symm.trans e_87) (distinctMessages m153.term m149.term (by decide +kernel))
    · exact absurd (e_85.symm.trans e_88) (distinctMessages m153.term m150.term (by decide +kernel))
    · exact absurd (e_85.symm.trans e_89) (distinctMessages m153.term m151.term (by decide +kernel))
    · decide
    · exact absurd (e_85.symm.trans e_91) (distinctMessages m153.term m154.term (by decide +kernel))
    · exact absurd (e_85.symm.trans e_92) (distinctMessages m153.term m155.term (by decide +kernel))
    · exact absurd (e_85.symm.trans e_93) (distinctMessages m153.term m157.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_48 with ⟨rfl, e_95⟩ | ⟨rfl, e_96⟩ | ⟨rfl, e_97⟩ | ⟨rfl, e_98⟩ | ⟨rfl, e_99⟩ | ⟨rfl, e_100⟩ | ⟨rfl, e_101⟩ | ⟨rfl, e_102⟩
    · exact absurd (e_94.symm.trans e_95) (distinctMessages m154.term m148.term (by decide +kernel))
    · exact absurd (e_94.symm.trans e_96) (distinctMessages m154.term m149.term (by decide +kernel))
    · exact absurd (e_94.symm.trans e_97) (distinctMessages m154.term m150.term (by decide +kernel))
    · exact absurd (e_94.symm.trans e_98) (distinctMessages m154.term m151.term (by decide +kernel))
    · exact absurd (e_94.symm.trans e_99) (distinctMessages m154.term m153.term (by decide +kernel))
    · decide
    · exact absurd (e_94.symm.trans e_101) (distinctMessages m154.term m155.term (by decide +kernel))
    · exact absurd (e_94.symm.trans e_102) (distinctMessages m154.term m157.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_48 with ⟨rfl, e_104⟩ | ⟨rfl, e_105⟩ | ⟨rfl, e_106⟩ | ⟨rfl, e_107⟩ | ⟨rfl, e_108⟩ | ⟨rfl, e_109⟩ | ⟨rfl, e_110⟩ | ⟨rfl, e_111⟩
    · exact absurd (e_103.symm.trans e_104) (distinctMessages m155.term m148.term (by decide +kernel))
    · exact absurd (e_103.symm.trans e_105) (distinctMessages m155.term m149.term (by decide +kernel))
    · exact absurd (e_103.symm.trans e_106) (distinctMessages m155.term m150.term (by decide +kernel))
    · exact absurd (e_103.symm.trans e_107) (distinctMessages m155.term m151.term (by decide +kernel))
    · exact absurd (e_103.symm.trans e_108) (distinctMessages m155.term m153.term (by decide +kernel))
    · exact absurd (e_103.symm.trans e_109) (distinctMessages m155.term m154.term (by decide +kernel))
    · decide
    · exact absurd (e_103.symm.trans e_111) (distinctMessages m155.term m157.term (by decide +kernel))
  · rcases rowsA_OnlyOnce h_48 with ⟨rfl, e_113⟩ | ⟨rfl, e_114⟩ | ⟨rfl, e_115⟩ | ⟨rfl, e_116⟩ | ⟨rfl, e_117⟩ | ⟨rfl, e_118⟩ | ⟨rfl, e_119⟩ | ⟨rfl, e_120⟩
    · exact absurd (e_112.symm.trans e_113) (distinctMessages m157.term m148.term (by decide +kernel))
    · exact absurd (e_112.symm.trans e_114) (distinctMessages m157.term m149.term (by decide +kernel))
    · exact absurd (e_112.symm.trans e_115) (distinctMessages m157.term m150.term (by decide +kernel))
    · exact absurd (e_112.symm.trans e_116) (distinctMessages m157.term m151.term (by decide +kernel))
    · exact absurd (e_112.symm.trans e_117) (distinctMessages m157.term m153.term (by decide +kernel))
    · exact absurd (e_112.symm.trans e_118) (distinctMessages m157.term m154.term (by decide +kernel))
    · exact absurd (e_112.symm.trans e_119) (distinctMessages m157.term m155.term (by decide +kernel))
    · decide

private theorem law_TypesDistinct : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.TypesDistinct.deep := by
  intro θ _
  change (∀ (msg_type1 : Message), InDomain sourceTheory.sig .msg msg_type1 → (∀ (msg_type2 : Message), InDomain sourceTheory.sig .msg msg_type2 → (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "IsType" [cls msg_type1, cls msg_A] time_i) ∧ (observed "IsType" [cls msg_type2, cls msg_A] time_j)) → (EqE sourceTheory.sig.equations msg_type1 msg_type2)))))))
  intro x_121 _ x_122 _ x_123 _ t_124 t_125
  rintro ⟨h_126, h_127⟩
  rcases rowsA_IsType h_126 with ⟨rfl, e_128, e_129⟩ | ⟨rfl, e_160, e_161⟩ | ⟨rfl, e_192, e_193⟩ | ⟨rfl, e_224, e_225⟩ | ⟨rfl, e_256, e_257⟩ | ⟨rfl, e_288, e_289⟩ | ⟨rfl, e_320, e_321⟩ | ⟨rfl, e_352, e_353⟩ | ⟨rfl, e_384, e_385⟩ | ⟨rfl, e_416, e_417⟩ | ⟨rfl, e_448, e_449⟩ | ⟨rfl, e_480, e_481⟩ | ⟨rfl, e_512, e_513⟩ | ⟨rfl, e_544, e_545⟩ | ⟨rfl, e_576, e_577⟩
  · rcases rowsA_IsType h_127 with ⟨rfl, e_130, e_131⟩ | ⟨rfl, e_132, e_133⟩ | ⟨rfl, e_134, e_135⟩ | ⟨rfl, e_136, e_137⟩ | ⟨rfl, e_138, e_139⟩ | ⟨rfl, e_140, e_141⟩ | ⟨rfl, e_142, e_143⟩ | ⟨rfl, e_144, e_145⟩ | ⟨rfl, e_146, e_147⟩ | ⟨rfl, e_148, e_149⟩ | ⟨rfl, e_150, e_151⟩ | ⟨rfl, e_152, e_153⟩ | ⟨rfl, e_154, e_155⟩ | ⟨rfl, e_156, e_157⟩ | ⟨rfl, e_158, e_159⟩
    · exact Msg.cls_eq_iff.mp (e_128.trans e_130.symm)
    · exact absurd (e_129.symm.trans e_133) (distinctMessages m2.term m4.term (by decide +kernel))
    · exact absurd (e_129.symm.trans e_135) (distinctMessages m2.term m17.term (by decide +kernel))
    · exact absurd (e_129.symm.trans e_137) (distinctMessages m2.term m34.term (by decide +kernel))
    · exact absurd (e_129.symm.trans e_139) (distinctMessages m2.term m35.term (by decide +kernel))
    · exact absurd (e_129.symm.trans e_141) (distinctMessages m2.term m135.term (by decide +kernel))
    · exact absurd (e_129.symm.trans e_143) (distinctMessages m2.term m55.term (by decide +kernel))
    · exact absurd (e_129.symm.trans e_145) (distinctMessages m2.term m56.term (by decide +kernel))
    · exact absurd (e_129.symm.trans e_147) (distinctMessages m2.term m57.term (by decide +kernel))
    · exact absurd (e_129.symm.trans e_149) (distinctMessages m2.term m55.term (by decide +kernel))
    · exact absurd (e_129.symm.trans e_151) (distinctMessages m2.term m56.term (by decide +kernel))
    · exact absurd (e_129.symm.trans e_153) (distinctMessages m2.term m57.term (by decide +kernel))
    · exact absurd (e_129.symm.trans e_155) (distinctMessages m2.term m109.term (by decide +kernel))
    · exact absurd (e_129.symm.trans e_157) (distinctMessages m2.term m107.term (by decide +kernel))
    · exact absurd (e_129.symm.trans e_159) (distinctMessages m2.term m105.term (by decide +kernel))
  · rcases rowsA_IsType h_127 with ⟨rfl, e_162, e_163⟩ | ⟨rfl, e_164, e_165⟩ | ⟨rfl, e_166, e_167⟩ | ⟨rfl, e_168, e_169⟩ | ⟨rfl, e_170, e_171⟩ | ⟨rfl, e_172, e_173⟩ | ⟨rfl, e_174, e_175⟩ | ⟨rfl, e_176, e_177⟩ | ⟨rfl, e_178, e_179⟩ | ⟨rfl, e_180, e_181⟩ | ⟨rfl, e_182, e_183⟩ | ⟨rfl, e_184, e_185⟩ | ⟨rfl, e_186, e_187⟩ | ⟨rfl, e_188, e_189⟩ | ⟨rfl, e_190, e_191⟩
    · exact absurd (e_161.symm.trans e_163) (distinctMessages m4.term m2.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_160.trans e_164.symm)
    · exact absurd (e_161.symm.trans e_167) (distinctMessages m4.term m17.term (by decide +kernel))
    · exact absurd (e_161.symm.trans e_169) (distinctMessages m4.term m34.term (by decide +kernel))
    · exact absurd (e_161.symm.trans e_171) (distinctMessages m4.term m35.term (by decide +kernel))
    · exact absurd (e_161.symm.trans e_173) (distinctMessages m4.term m135.term (by decide +kernel))
    · exact absurd (e_161.symm.trans e_175) (distinctMessages m4.term m55.term (by decide +kernel))
    · exact absurd (e_161.symm.trans e_177) (distinctMessages m4.term m56.term (by decide +kernel))
    · exact absurd (e_161.symm.trans e_179) (distinctMessages m4.term m57.term (by decide +kernel))
    · exact absurd (e_161.symm.trans e_181) (distinctMessages m4.term m55.term (by decide +kernel))
    · exact absurd (e_161.symm.trans e_183) (distinctMessages m4.term m56.term (by decide +kernel))
    · exact absurd (e_161.symm.trans e_185) (distinctMessages m4.term m57.term (by decide +kernel))
    · exact absurd (e_161.symm.trans e_187) (distinctMessages m4.term m109.term (by decide +kernel))
    · exact absurd (e_161.symm.trans e_189) (distinctMessages m4.term m107.term (by decide +kernel))
    · exact absurd (e_161.symm.trans e_191) (distinctMessages m4.term m105.term (by decide +kernel))
  · rcases rowsA_IsType h_127 with ⟨rfl, e_194, e_195⟩ | ⟨rfl, e_196, e_197⟩ | ⟨rfl, e_198, e_199⟩ | ⟨rfl, e_200, e_201⟩ | ⟨rfl, e_202, e_203⟩ | ⟨rfl, e_204, e_205⟩ | ⟨rfl, e_206, e_207⟩ | ⟨rfl, e_208, e_209⟩ | ⟨rfl, e_210, e_211⟩ | ⟨rfl, e_212, e_213⟩ | ⟨rfl, e_214, e_215⟩ | ⟨rfl, e_216, e_217⟩ | ⟨rfl, e_218, e_219⟩ | ⟨rfl, e_220, e_221⟩ | ⟨rfl, e_222, e_223⟩
    · exact absurd (e_193.symm.trans e_195) (distinctMessages m17.term m2.term (by decide +kernel))
    · exact absurd (e_193.symm.trans e_197) (distinctMessages m17.term m4.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_192.trans e_198.symm)
    · exact absurd (e_193.symm.trans e_201) (distinctMessages m17.term m34.term (by decide +kernel))
    · exact absurd (e_193.symm.trans e_203) (distinctMessages m17.term m35.term (by decide +kernel))
    · exact absurd (e_193.symm.trans e_205) (distinctMessages m17.term m135.term (by decide +kernel))
    · exact absurd (e_193.symm.trans e_207) (distinctMessages m17.term m55.term (by decide +kernel))
    · exact absurd (e_193.symm.trans e_209) (distinctMessages m17.term m56.term (by decide +kernel))
    · exact absurd (e_193.symm.trans e_211) (distinctMessages m17.term m57.term (by decide +kernel))
    · exact absurd (e_193.symm.trans e_213) (distinctMessages m17.term m55.term (by decide +kernel))
    · exact absurd (e_193.symm.trans e_215) (distinctMessages m17.term m56.term (by decide +kernel))
    · exact absurd (e_193.symm.trans e_217) (distinctMessages m17.term m57.term (by decide +kernel))
    · exact absurd (e_193.symm.trans e_219) (distinctMessages m17.term m109.term (by decide +kernel))
    · exact absurd (e_193.symm.trans e_221) (distinctMessages m17.term m107.term (by decide +kernel))
    · exact absurd (e_193.symm.trans e_223) (distinctMessages m17.term m105.term (by decide +kernel))
  · rcases rowsA_IsType h_127 with ⟨rfl, e_226, e_227⟩ | ⟨rfl, e_228, e_229⟩ | ⟨rfl, e_230, e_231⟩ | ⟨rfl, e_232, e_233⟩ | ⟨rfl, e_234, e_235⟩ | ⟨rfl, e_236, e_237⟩ | ⟨rfl, e_238, e_239⟩ | ⟨rfl, e_240, e_241⟩ | ⟨rfl, e_242, e_243⟩ | ⟨rfl, e_244, e_245⟩ | ⟨rfl, e_246, e_247⟩ | ⟨rfl, e_248, e_249⟩ | ⟨rfl, e_250, e_251⟩ | ⟨rfl, e_252, e_253⟩ | ⟨rfl, e_254, e_255⟩
    · exact absurd (e_225.symm.trans e_227) (distinctMessages m34.term m2.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_229) (distinctMessages m34.term m4.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_231) (distinctMessages m34.term m17.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_224.trans e_232.symm)
    · exact absurd (e_225.symm.trans e_235) (distinctMessages m34.term m35.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_237) (distinctMessages m34.term m135.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_239) (distinctMessages m34.term m55.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_241) (distinctMessages m34.term m56.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_243) (distinctMessages m34.term m57.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_245) (distinctMessages m34.term m55.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_247) (distinctMessages m34.term m56.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_249) (distinctMessages m34.term m57.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_251) (distinctMessages m34.term m109.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_253) (distinctMessages m34.term m107.term (by decide +kernel))
    · exact absurd (e_225.symm.trans e_255) (distinctMessages m34.term m105.term (by decide +kernel))
  · rcases rowsA_IsType h_127 with ⟨rfl, e_258, e_259⟩ | ⟨rfl, e_260, e_261⟩ | ⟨rfl, e_262, e_263⟩ | ⟨rfl, e_264, e_265⟩ | ⟨rfl, e_266, e_267⟩ | ⟨rfl, e_268, e_269⟩ | ⟨rfl, e_270, e_271⟩ | ⟨rfl, e_272, e_273⟩ | ⟨rfl, e_274, e_275⟩ | ⟨rfl, e_276, e_277⟩ | ⟨rfl, e_278, e_279⟩ | ⟨rfl, e_280, e_281⟩ | ⟨rfl, e_282, e_283⟩ | ⟨rfl, e_284, e_285⟩ | ⟨rfl, e_286, e_287⟩
    · exact absurd (e_257.symm.trans e_259) (distinctMessages m35.term m2.term (by decide +kernel))
    · exact absurd (e_257.symm.trans e_261) (distinctMessages m35.term m4.term (by decide +kernel))
    · exact absurd (e_257.symm.trans e_263) (distinctMessages m35.term m17.term (by decide +kernel))
    · exact absurd (e_257.symm.trans e_265) (distinctMessages m35.term m34.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_256.trans e_266.symm)
    · exact absurd (e_257.symm.trans e_269) (distinctMessages m35.term m135.term (by decide +kernel))
    · exact absurd (e_257.symm.trans e_271) (distinctMessages m35.term m55.term (by decide +kernel))
    · exact absurd (e_257.symm.trans e_273) (distinctMessages m35.term m56.term (by decide +kernel))
    · exact absurd (e_257.symm.trans e_275) (distinctMessages m35.term m57.term (by decide +kernel))
    · exact absurd (e_257.symm.trans e_277) (distinctMessages m35.term m55.term (by decide +kernel))
    · exact absurd (e_257.symm.trans e_279) (distinctMessages m35.term m56.term (by decide +kernel))
    · exact absurd (e_257.symm.trans e_281) (distinctMessages m35.term m57.term (by decide +kernel))
    · exact absurd (e_257.symm.trans e_283) (distinctMessages m35.term m109.term (by decide +kernel))
    · exact absurd (e_257.symm.trans e_285) (distinctMessages m35.term m107.term (by decide +kernel))
    · exact absurd (e_257.symm.trans e_287) (distinctMessages m35.term m105.term (by decide +kernel))
  · rcases rowsA_IsType h_127 with ⟨rfl, e_290, e_291⟩ | ⟨rfl, e_292, e_293⟩ | ⟨rfl, e_294, e_295⟩ | ⟨rfl, e_296, e_297⟩ | ⟨rfl, e_298, e_299⟩ | ⟨rfl, e_300, e_301⟩ | ⟨rfl, e_302, e_303⟩ | ⟨rfl, e_304, e_305⟩ | ⟨rfl, e_306, e_307⟩ | ⟨rfl, e_308, e_309⟩ | ⟨rfl, e_310, e_311⟩ | ⟨rfl, e_312, e_313⟩ | ⟨rfl, e_314, e_315⟩ | ⟨rfl, e_316, e_317⟩ | ⟨rfl, e_318, e_319⟩
    · exact absurd (e_289.symm.trans e_291) (distinctMessages m135.term m2.term (by decide +kernel))
    · exact absurd (e_289.symm.trans e_293) (distinctMessages m135.term m4.term (by decide +kernel))
    · exact absurd (e_289.symm.trans e_295) (distinctMessages m135.term m17.term (by decide +kernel))
    · exact absurd (e_289.symm.trans e_297) (distinctMessages m135.term m34.term (by decide +kernel))
    · exact absurd (e_289.symm.trans e_299) (distinctMessages m135.term m35.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_288.trans e_300.symm)
    · exact absurd (e_289.symm.trans e_303) (distinctMessages m135.term m55.term (by decide +kernel))
    · exact absurd (e_289.symm.trans e_305) (distinctMessages m135.term m56.term (by decide +kernel))
    · exact absurd (e_289.symm.trans e_307) (distinctMessages m135.term m57.term (by decide +kernel))
    · exact absurd (e_289.symm.trans e_309) (distinctMessages m135.term m55.term (by decide +kernel))
    · exact absurd (e_289.symm.trans e_311) (distinctMessages m135.term m56.term (by decide +kernel))
    · exact absurd (e_289.symm.trans e_313) (distinctMessages m135.term m57.term (by decide +kernel))
    · exact absurd (e_289.symm.trans e_315) (distinctMessages m135.term m109.term (by decide +kernel))
    · exact absurd (e_289.symm.trans e_317) (distinctMessages m135.term m107.term (by decide +kernel))
    · exact absurd (e_289.symm.trans e_319) (distinctMessages m135.term m105.term (by decide +kernel))
  · rcases rowsA_IsType h_127 with ⟨rfl, e_322, e_323⟩ | ⟨rfl, e_324, e_325⟩ | ⟨rfl, e_326, e_327⟩ | ⟨rfl, e_328, e_329⟩ | ⟨rfl, e_330, e_331⟩ | ⟨rfl, e_332, e_333⟩ | ⟨rfl, e_334, e_335⟩ | ⟨rfl, e_336, e_337⟩ | ⟨rfl, e_338, e_339⟩ | ⟨rfl, e_340, e_341⟩ | ⟨rfl, e_342, e_343⟩ | ⟨rfl, e_344, e_345⟩ | ⟨rfl, e_346, e_347⟩ | ⟨rfl, e_348, e_349⟩ | ⟨rfl, e_350, e_351⟩
    · exact absurd (e_321.symm.trans e_323) (distinctMessages m55.term m2.term (by decide +kernel))
    · exact absurd (e_321.symm.trans e_325) (distinctMessages m55.term m4.term (by decide +kernel))
    · exact absurd (e_321.symm.trans e_327) (distinctMessages m55.term m17.term (by decide +kernel))
    · exact absurd (e_321.symm.trans e_329) (distinctMessages m55.term m34.term (by decide +kernel))
    · exact absurd (e_321.symm.trans e_331) (distinctMessages m55.term m35.term (by decide +kernel))
    · exact absurd (e_321.symm.trans e_333) (distinctMessages m55.term m135.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_320.trans e_334.symm)
    · exact absurd (e_321.symm.trans e_337) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_321.symm.trans e_339) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_320.trans e_340.symm)
    · exact absurd (e_321.symm.trans e_343) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_321.symm.trans e_345) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact absurd (e_321.symm.trans e_347) (distinctMessages m55.term m109.term (by decide +kernel))
    · exact absurd (e_321.symm.trans e_349) (distinctMessages m55.term m107.term (by decide +kernel))
    · exact absurd (e_321.symm.trans e_351) (distinctMessages m55.term m105.term (by decide +kernel))
  · rcases rowsA_IsType h_127 with ⟨rfl, e_354, e_355⟩ | ⟨rfl, e_356, e_357⟩ | ⟨rfl, e_358, e_359⟩ | ⟨rfl, e_360, e_361⟩ | ⟨rfl, e_362, e_363⟩ | ⟨rfl, e_364, e_365⟩ | ⟨rfl, e_366, e_367⟩ | ⟨rfl, e_368, e_369⟩ | ⟨rfl, e_370, e_371⟩ | ⟨rfl, e_372, e_373⟩ | ⟨rfl, e_374, e_375⟩ | ⟨rfl, e_376, e_377⟩ | ⟨rfl, e_378, e_379⟩ | ⟨rfl, e_380, e_381⟩ | ⟨rfl, e_382, e_383⟩
    · exact absurd (e_353.symm.trans e_355) (distinctMessages m56.term m2.term (by decide +kernel))
    · exact absurd (e_353.symm.trans e_357) (distinctMessages m56.term m4.term (by decide +kernel))
    · exact absurd (e_353.symm.trans e_359) (distinctMessages m56.term m17.term (by decide +kernel))
    · exact absurd (e_353.symm.trans e_361) (distinctMessages m56.term m34.term (by decide +kernel))
    · exact absurd (e_353.symm.trans e_363) (distinctMessages m56.term m35.term (by decide +kernel))
    · exact absurd (e_353.symm.trans e_365) (distinctMessages m56.term m135.term (by decide +kernel))
    · exact absurd (e_353.symm.trans e_367) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_352.trans e_368.symm)
    · exact absurd (e_353.symm.trans e_371) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_353.symm.trans e_373) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_352.trans e_374.symm)
    · exact absurd (e_353.symm.trans e_377) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_353.symm.trans e_379) (distinctMessages m56.term m109.term (by decide +kernel))
    · exact absurd (e_353.symm.trans e_381) (distinctMessages m56.term m107.term (by decide +kernel))
    · exact absurd (e_353.symm.trans e_383) (distinctMessages m56.term m105.term (by decide +kernel))
  · rcases rowsA_IsType h_127 with ⟨rfl, e_386, e_387⟩ | ⟨rfl, e_388, e_389⟩ | ⟨rfl, e_390, e_391⟩ | ⟨rfl, e_392, e_393⟩ | ⟨rfl, e_394, e_395⟩ | ⟨rfl, e_396, e_397⟩ | ⟨rfl, e_398, e_399⟩ | ⟨rfl, e_400, e_401⟩ | ⟨rfl, e_402, e_403⟩ | ⟨rfl, e_404, e_405⟩ | ⟨rfl, e_406, e_407⟩ | ⟨rfl, e_408, e_409⟩ | ⟨rfl, e_410, e_411⟩ | ⟨rfl, e_412, e_413⟩ | ⟨rfl, e_414, e_415⟩
    · exact absurd (e_385.symm.trans e_387) (distinctMessages m57.term m2.term (by decide +kernel))
    · exact absurd (e_385.symm.trans e_389) (distinctMessages m57.term m4.term (by decide +kernel))
    · exact absurd (e_385.symm.trans e_391) (distinctMessages m57.term m17.term (by decide +kernel))
    · exact absurd (e_385.symm.trans e_393) (distinctMessages m57.term m34.term (by decide +kernel))
    · exact absurd (e_385.symm.trans e_395) (distinctMessages m57.term m35.term (by decide +kernel))
    · exact absurd (e_385.symm.trans e_397) (distinctMessages m57.term m135.term (by decide +kernel))
    · exact absurd (e_385.symm.trans e_399) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_385.symm.trans e_401) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_384.trans e_402.symm)
    · exact absurd (e_385.symm.trans e_405) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_385.symm.trans e_407) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_384.trans e_408.symm)
    · exact absurd (e_385.symm.trans e_411) (distinctMessages m57.term m109.term (by decide +kernel))
    · exact absurd (e_385.symm.trans e_413) (distinctMessages m57.term m107.term (by decide +kernel))
    · exact absurd (e_385.symm.trans e_415) (distinctMessages m57.term m105.term (by decide +kernel))
  · rcases rowsA_IsType h_127 with ⟨rfl, e_418, e_419⟩ | ⟨rfl, e_420, e_421⟩ | ⟨rfl, e_422, e_423⟩ | ⟨rfl, e_424, e_425⟩ | ⟨rfl, e_426, e_427⟩ | ⟨rfl, e_428, e_429⟩ | ⟨rfl, e_430, e_431⟩ | ⟨rfl, e_432, e_433⟩ | ⟨rfl, e_434, e_435⟩ | ⟨rfl, e_436, e_437⟩ | ⟨rfl, e_438, e_439⟩ | ⟨rfl, e_440, e_441⟩ | ⟨rfl, e_442, e_443⟩ | ⟨rfl, e_444, e_445⟩ | ⟨rfl, e_446, e_447⟩
    · exact absurd (e_417.symm.trans e_419) (distinctMessages m55.term m2.term (by decide +kernel))
    · exact absurd (e_417.symm.trans e_421) (distinctMessages m55.term m4.term (by decide +kernel))
    · exact absurd (e_417.symm.trans e_423) (distinctMessages m55.term m17.term (by decide +kernel))
    · exact absurd (e_417.symm.trans e_425) (distinctMessages m55.term m34.term (by decide +kernel))
    · exact absurd (e_417.symm.trans e_427) (distinctMessages m55.term m35.term (by decide +kernel))
    · exact absurd (e_417.symm.trans e_429) (distinctMessages m55.term m135.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_416.trans e_430.symm)
    · exact absurd (e_417.symm.trans e_433) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_417.symm.trans e_435) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_416.trans e_436.symm)
    · exact absurd (e_417.symm.trans e_439) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_417.symm.trans e_441) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact absurd (e_417.symm.trans e_443) (distinctMessages m55.term m109.term (by decide +kernel))
    · exact absurd (e_417.symm.trans e_445) (distinctMessages m55.term m107.term (by decide +kernel))
    · exact absurd (e_417.symm.trans e_447) (distinctMessages m55.term m105.term (by decide +kernel))
  · rcases rowsA_IsType h_127 with ⟨rfl, e_450, e_451⟩ | ⟨rfl, e_452, e_453⟩ | ⟨rfl, e_454, e_455⟩ | ⟨rfl, e_456, e_457⟩ | ⟨rfl, e_458, e_459⟩ | ⟨rfl, e_460, e_461⟩ | ⟨rfl, e_462, e_463⟩ | ⟨rfl, e_464, e_465⟩ | ⟨rfl, e_466, e_467⟩ | ⟨rfl, e_468, e_469⟩ | ⟨rfl, e_470, e_471⟩ | ⟨rfl, e_472, e_473⟩ | ⟨rfl, e_474, e_475⟩ | ⟨rfl, e_476, e_477⟩ | ⟨rfl, e_478, e_479⟩
    · exact absurd (e_449.symm.trans e_451) (distinctMessages m56.term m2.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_453) (distinctMessages m56.term m4.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_455) (distinctMessages m56.term m17.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_457) (distinctMessages m56.term m34.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_459) (distinctMessages m56.term m35.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_461) (distinctMessages m56.term m135.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_463) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_448.trans e_464.symm)
    · exact absurd (e_449.symm.trans e_467) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_469) (distinctMessages m56.term m55.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_448.trans e_470.symm)
    · exact absurd (e_449.symm.trans e_473) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_475) (distinctMessages m56.term m109.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_477) (distinctMessages m56.term m107.term (by decide +kernel))
    · exact absurd (e_449.symm.trans e_479) (distinctMessages m56.term m105.term (by decide +kernel))
  · rcases rowsA_IsType h_127 with ⟨rfl, e_482, e_483⟩ | ⟨rfl, e_484, e_485⟩ | ⟨rfl, e_486, e_487⟩ | ⟨rfl, e_488, e_489⟩ | ⟨rfl, e_490, e_491⟩ | ⟨rfl, e_492, e_493⟩ | ⟨rfl, e_494, e_495⟩ | ⟨rfl, e_496, e_497⟩ | ⟨rfl, e_498, e_499⟩ | ⟨rfl, e_500, e_501⟩ | ⟨rfl, e_502, e_503⟩ | ⟨rfl, e_504, e_505⟩ | ⟨rfl, e_506, e_507⟩ | ⟨rfl, e_508, e_509⟩ | ⟨rfl, e_510, e_511⟩
    · exact absurd (e_481.symm.trans e_483) (distinctMessages m57.term m2.term (by decide +kernel))
    · exact absurd (e_481.symm.trans e_485) (distinctMessages m57.term m4.term (by decide +kernel))
    · exact absurd (e_481.symm.trans e_487) (distinctMessages m57.term m17.term (by decide +kernel))
    · exact absurd (e_481.symm.trans e_489) (distinctMessages m57.term m34.term (by decide +kernel))
    · exact absurd (e_481.symm.trans e_491) (distinctMessages m57.term m35.term (by decide +kernel))
    · exact absurd (e_481.symm.trans e_493) (distinctMessages m57.term m135.term (by decide +kernel))
    · exact absurd (e_481.symm.trans e_495) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_481.symm.trans e_497) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_480.trans e_498.symm)
    · exact absurd (e_481.symm.trans e_501) (distinctMessages m57.term m55.term (by decide +kernel))
    · exact absurd (e_481.symm.trans e_503) (distinctMessages m57.term m56.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_480.trans e_504.symm)
    · exact absurd (e_481.symm.trans e_507) (distinctMessages m57.term m109.term (by decide +kernel))
    · exact absurd (e_481.symm.trans e_509) (distinctMessages m57.term m107.term (by decide +kernel))
    · exact absurd (e_481.symm.trans e_511) (distinctMessages m57.term m105.term (by decide +kernel))
  · rcases rowsA_IsType h_127 with ⟨rfl, e_514, e_515⟩ | ⟨rfl, e_516, e_517⟩ | ⟨rfl, e_518, e_519⟩ | ⟨rfl, e_520, e_521⟩ | ⟨rfl, e_522, e_523⟩ | ⟨rfl, e_524, e_525⟩ | ⟨rfl, e_526, e_527⟩ | ⟨rfl, e_528, e_529⟩ | ⟨rfl, e_530, e_531⟩ | ⟨rfl, e_532, e_533⟩ | ⟨rfl, e_534, e_535⟩ | ⟨rfl, e_536, e_537⟩ | ⟨rfl, e_538, e_539⟩ | ⟨rfl, e_540, e_541⟩ | ⟨rfl, e_542, e_543⟩
    · exact absurd (e_513.symm.trans e_515) (distinctMessages m109.term m2.term (by decide +kernel))
    · exact absurd (e_513.symm.trans e_517) (distinctMessages m109.term m4.term (by decide +kernel))
    · exact absurd (e_513.symm.trans e_519) (distinctMessages m109.term m17.term (by decide +kernel))
    · exact absurd (e_513.symm.trans e_521) (distinctMessages m109.term m34.term (by decide +kernel))
    · exact absurd (e_513.symm.trans e_523) (distinctMessages m109.term m35.term (by decide +kernel))
    · exact absurd (e_513.symm.trans e_525) (distinctMessages m109.term m135.term (by decide +kernel))
    · exact absurd (e_513.symm.trans e_527) (distinctMessages m109.term m55.term (by decide +kernel))
    · exact absurd (e_513.symm.trans e_529) (distinctMessages m109.term m56.term (by decide +kernel))
    · exact absurd (e_513.symm.trans e_531) (distinctMessages m109.term m57.term (by decide +kernel))
    · exact absurd (e_513.symm.trans e_533) (distinctMessages m109.term m55.term (by decide +kernel))
    · exact absurd (e_513.symm.trans e_535) (distinctMessages m109.term m56.term (by decide +kernel))
    · exact absurd (e_513.symm.trans e_537) (distinctMessages m109.term m57.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_512.trans e_538.symm)
    · exact absurd (e_513.symm.trans e_541) (distinctMessages m109.term m107.term (by decide +kernel))
    · exact absurd (e_513.symm.trans e_543) (distinctMessages m109.term m105.term (by decide +kernel))
  · rcases rowsA_IsType h_127 with ⟨rfl, e_546, e_547⟩ | ⟨rfl, e_548, e_549⟩ | ⟨rfl, e_550, e_551⟩ | ⟨rfl, e_552, e_553⟩ | ⟨rfl, e_554, e_555⟩ | ⟨rfl, e_556, e_557⟩ | ⟨rfl, e_558, e_559⟩ | ⟨rfl, e_560, e_561⟩ | ⟨rfl, e_562, e_563⟩ | ⟨rfl, e_564, e_565⟩ | ⟨rfl, e_566, e_567⟩ | ⟨rfl, e_568, e_569⟩ | ⟨rfl, e_570, e_571⟩ | ⟨rfl, e_572, e_573⟩ | ⟨rfl, e_574, e_575⟩
    · exact absurd (e_545.symm.trans e_547) (distinctMessages m107.term m2.term (by decide +kernel))
    · exact absurd (e_545.symm.trans e_549) (distinctMessages m107.term m4.term (by decide +kernel))
    · exact absurd (e_545.symm.trans e_551) (distinctMessages m107.term m17.term (by decide +kernel))
    · exact absurd (e_545.symm.trans e_553) (distinctMessages m107.term m34.term (by decide +kernel))
    · exact absurd (e_545.symm.trans e_555) (distinctMessages m107.term m35.term (by decide +kernel))
    · exact absurd (e_545.symm.trans e_557) (distinctMessages m107.term m135.term (by decide +kernel))
    · exact absurd (e_545.symm.trans e_559) (distinctMessages m107.term m55.term (by decide +kernel))
    · exact absurd (e_545.symm.trans e_561) (distinctMessages m107.term m56.term (by decide +kernel))
    · exact absurd (e_545.symm.trans e_563) (distinctMessages m107.term m57.term (by decide +kernel))
    · exact absurd (e_545.symm.trans e_565) (distinctMessages m107.term m55.term (by decide +kernel))
    · exact absurd (e_545.symm.trans e_567) (distinctMessages m107.term m56.term (by decide +kernel))
    · exact absurd (e_545.symm.trans e_569) (distinctMessages m107.term m57.term (by decide +kernel))
    · exact absurd (e_545.symm.trans e_571) (distinctMessages m107.term m109.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_544.trans e_572.symm)
    · exact absurd (e_545.symm.trans e_575) (distinctMessages m107.term m105.term (by decide +kernel))
  · rcases rowsA_IsType h_127 with ⟨rfl, e_578, e_579⟩ | ⟨rfl, e_580, e_581⟩ | ⟨rfl, e_582, e_583⟩ | ⟨rfl, e_584, e_585⟩ | ⟨rfl, e_586, e_587⟩ | ⟨rfl, e_588, e_589⟩ | ⟨rfl, e_590, e_591⟩ | ⟨rfl, e_592, e_593⟩ | ⟨rfl, e_594, e_595⟩ | ⟨rfl, e_596, e_597⟩ | ⟨rfl, e_598, e_599⟩ | ⟨rfl, e_600, e_601⟩ | ⟨rfl, e_602, e_603⟩ | ⟨rfl, e_604, e_605⟩ | ⟨rfl, e_606, e_607⟩
    · exact absurd (e_577.symm.trans e_579) (distinctMessages m105.term m2.term (by decide +kernel))
    · exact absurd (e_577.symm.trans e_581) (distinctMessages m105.term m4.term (by decide +kernel))
    · exact absurd (e_577.symm.trans e_583) (distinctMessages m105.term m17.term (by decide +kernel))
    · exact absurd (e_577.symm.trans e_585) (distinctMessages m105.term m34.term (by decide +kernel))
    · exact absurd (e_577.symm.trans e_587) (distinctMessages m105.term m35.term (by decide +kernel))
    · exact absurd (e_577.symm.trans e_589) (distinctMessages m105.term m135.term (by decide +kernel))
    · exact absurd (e_577.symm.trans e_591) (distinctMessages m105.term m55.term (by decide +kernel))
    · exact absurd (e_577.symm.trans e_593) (distinctMessages m105.term m56.term (by decide +kernel))
    · exact absurd (e_577.symm.trans e_595) (distinctMessages m105.term m57.term (by decide +kernel))
    · exact absurd (e_577.symm.trans e_597) (distinctMessages m105.term m55.term (by decide +kernel))
    · exact absurd (e_577.symm.trans e_599) (distinctMessages m105.term m56.term (by decide +kernel))
    · exact absurd (e_577.symm.trans e_601) (distinctMessages m105.term m57.term (by decide +kernel))
    · exact absurd (e_577.symm.trans e_603) (distinctMessages m105.term m109.term (by decide +kernel))
    · exact absurd (e_577.symm.trans e_605) (distinctMessages m105.term m107.term (by decide +kernel))
    · exact Msg.cls_eq_iff.mp (e_576.trans e_606.symm)

private theorem law_SingleKeyPerName : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.SingleKeyPerName.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (msg_ltk1 : Message), InDomain sourceTheory.sig .msg msg_ltk1 → (∀ (msg_ltk2 : Message), InDomain sourceTheory.sig .msg msg_ltk2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "KeyGen" [cls msg_A, cls msg_ltk1] time_i) ∧ (observed "KeyGen" [cls msg_A, cls msg_ltk2] time_j)) → (time_i = time_j)))))))
  intro x_608 _ x_609 _ x_610 _ t_611 t_612
  rintro ⟨h_613, h_614⟩
  rcases rowsA_KeyGen h_613 with ⟨rfl, e_615, e_616⟩ | ⟨rfl, e_639, e_640⟩ | ⟨rfl, e_663, e_664⟩ | ⟨rfl, e_687, e_688⟩ | ⟨rfl, e_711, e_712⟩ | ⟨rfl, e_735, e_736⟩ | ⟨rfl, e_759, e_760⟩ | ⟨rfl, e_783, e_784⟩ | ⟨rfl, e_807, e_808⟩ | ⟨rfl, e_831, e_832⟩ | ⟨rfl, e_855, e_856⟩
  · rcases rowsA_KeyGen h_614 with ⟨rfl, e_617, e_618⟩ | ⟨rfl, e_619, e_620⟩ | ⟨rfl, e_621, e_622⟩ | ⟨rfl, e_623, e_624⟩ | ⟨rfl, e_625, e_626⟩ | ⟨rfl, e_627, e_628⟩ | ⟨rfl, e_629, e_630⟩ | ⟨rfl, e_631, e_632⟩ | ⟨rfl, e_633, e_634⟩ | ⟨rfl, e_635, e_636⟩ | ⟨rfl, e_637, e_638⟩
    · decide
    · exact absurd (e_615.symm.trans e_619) (distinctMessages m17.term m56.term (by decide +kernel))
    · exact absurd (e_615.symm.trans e_621) (distinctMessages m17.term m57.term (by decide +kernel))
    · exact absurd (e_615.symm.trans e_623) (distinctMessages m17.term m2.term (by decide +kernel))
    · exact absurd (e_615.symm.trans e_625) (distinctMessages m17.term m109.term (by decide +kernel))
    · exact absurd (e_615.symm.trans e_627) (distinctMessages m17.term m107.term (by decide +kernel))
    · exact absurd (e_615.symm.trans e_629) (distinctMessages m17.term m105.term (by decide +kernel))
    · exact absurd (e_615.symm.trans e_631) (distinctMessages m17.term m34.term (by decide +kernel))
    · exact absurd (e_615.symm.trans e_633) (distinctMessages m17.term m35.term (by decide +kernel))
    · exact absurd (e_615.symm.trans e_635) (distinctMessages m17.term m135.term (by decide +kernel))
    · exact absurd (e_615.symm.trans e_637) (distinctMessages m17.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_614 with ⟨rfl, e_641, e_642⟩ | ⟨rfl, e_643, e_644⟩ | ⟨rfl, e_645, e_646⟩ | ⟨rfl, e_647, e_648⟩ | ⟨rfl, e_649, e_650⟩ | ⟨rfl, e_651, e_652⟩ | ⟨rfl, e_653, e_654⟩ | ⟨rfl, e_655, e_656⟩ | ⟨rfl, e_657, e_658⟩ | ⟨rfl, e_659, e_660⟩ | ⟨rfl, e_661, e_662⟩
    · exact absurd (e_639.symm.trans e_641) (distinctMessages m56.term m17.term (by decide +kernel))
    · decide
    · exact absurd (e_639.symm.trans e_645) (distinctMessages m56.term m57.term (by decide +kernel))
    · exact absurd (e_639.symm.trans e_647) (distinctMessages m56.term m2.term (by decide +kernel))
    · exact absurd (e_639.symm.trans e_649) (distinctMessages m56.term m109.term (by decide +kernel))
    · exact absurd (e_639.symm.trans e_651) (distinctMessages m56.term m107.term (by decide +kernel))
    · exact absurd (e_639.symm.trans e_653) (distinctMessages m56.term m105.term (by decide +kernel))
    · exact absurd (e_639.symm.trans e_655) (distinctMessages m56.term m34.term (by decide +kernel))
    · exact absurd (e_639.symm.trans e_657) (distinctMessages m56.term m35.term (by decide +kernel))
    · exact absurd (e_639.symm.trans e_659) (distinctMessages m56.term m135.term (by decide +kernel))
    · exact absurd (e_639.symm.trans e_661) (distinctMessages m56.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_614 with ⟨rfl, e_665, e_666⟩ | ⟨rfl, e_667, e_668⟩ | ⟨rfl, e_669, e_670⟩ | ⟨rfl, e_671, e_672⟩ | ⟨rfl, e_673, e_674⟩ | ⟨rfl, e_675, e_676⟩ | ⟨rfl, e_677, e_678⟩ | ⟨rfl, e_679, e_680⟩ | ⟨rfl, e_681, e_682⟩ | ⟨rfl, e_683, e_684⟩ | ⟨rfl, e_685, e_686⟩
    · exact absurd (e_663.symm.trans e_665) (distinctMessages m57.term m17.term (by decide +kernel))
    · exact absurd (e_663.symm.trans e_667) (distinctMessages m57.term m56.term (by decide +kernel))
    · decide
    · exact absurd (e_663.symm.trans e_671) (distinctMessages m57.term m2.term (by decide +kernel))
    · exact absurd (e_663.symm.trans e_673) (distinctMessages m57.term m109.term (by decide +kernel))
    · exact absurd (e_663.symm.trans e_675) (distinctMessages m57.term m107.term (by decide +kernel))
    · exact absurd (e_663.symm.trans e_677) (distinctMessages m57.term m105.term (by decide +kernel))
    · exact absurd (e_663.symm.trans e_679) (distinctMessages m57.term m34.term (by decide +kernel))
    · exact absurd (e_663.symm.trans e_681) (distinctMessages m57.term m35.term (by decide +kernel))
    · exact absurd (e_663.symm.trans e_683) (distinctMessages m57.term m135.term (by decide +kernel))
    · exact absurd (e_663.symm.trans e_685) (distinctMessages m57.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_614 with ⟨rfl, e_689, e_690⟩ | ⟨rfl, e_691, e_692⟩ | ⟨rfl, e_693, e_694⟩ | ⟨rfl, e_695, e_696⟩ | ⟨rfl, e_697, e_698⟩ | ⟨rfl, e_699, e_700⟩ | ⟨rfl, e_701, e_702⟩ | ⟨rfl, e_703, e_704⟩ | ⟨rfl, e_705, e_706⟩ | ⟨rfl, e_707, e_708⟩ | ⟨rfl, e_709, e_710⟩
    · exact absurd (e_687.symm.trans e_689) (distinctMessages m2.term m17.term (by decide +kernel))
    · exact absurd (e_687.symm.trans e_691) (distinctMessages m2.term m56.term (by decide +kernel))
    · exact absurd (e_687.symm.trans e_693) (distinctMessages m2.term m57.term (by decide +kernel))
    · decide
    · exact absurd (e_687.symm.trans e_697) (distinctMessages m2.term m109.term (by decide +kernel))
    · exact absurd (e_687.symm.trans e_699) (distinctMessages m2.term m107.term (by decide +kernel))
    · exact absurd (e_687.symm.trans e_701) (distinctMessages m2.term m105.term (by decide +kernel))
    · exact absurd (e_687.symm.trans e_703) (distinctMessages m2.term m34.term (by decide +kernel))
    · exact absurd (e_687.symm.trans e_705) (distinctMessages m2.term m35.term (by decide +kernel))
    · exact absurd (e_687.symm.trans e_707) (distinctMessages m2.term m135.term (by decide +kernel))
    · exact absurd (e_687.symm.trans e_709) (distinctMessages m2.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_614 with ⟨rfl, e_713, e_714⟩ | ⟨rfl, e_715, e_716⟩ | ⟨rfl, e_717, e_718⟩ | ⟨rfl, e_719, e_720⟩ | ⟨rfl, e_721, e_722⟩ | ⟨rfl, e_723, e_724⟩ | ⟨rfl, e_725, e_726⟩ | ⟨rfl, e_727, e_728⟩ | ⟨rfl, e_729, e_730⟩ | ⟨rfl, e_731, e_732⟩ | ⟨rfl, e_733, e_734⟩
    · exact absurd (e_711.symm.trans e_713) (distinctMessages m109.term m17.term (by decide +kernel))
    · exact absurd (e_711.symm.trans e_715) (distinctMessages m109.term m56.term (by decide +kernel))
    · exact absurd (e_711.symm.trans e_717) (distinctMessages m109.term m57.term (by decide +kernel))
    · exact absurd (e_711.symm.trans e_719) (distinctMessages m109.term m2.term (by decide +kernel))
    · decide
    · exact absurd (e_711.symm.trans e_723) (distinctMessages m109.term m107.term (by decide +kernel))
    · exact absurd (e_711.symm.trans e_725) (distinctMessages m109.term m105.term (by decide +kernel))
    · exact absurd (e_711.symm.trans e_727) (distinctMessages m109.term m34.term (by decide +kernel))
    · exact absurd (e_711.symm.trans e_729) (distinctMessages m109.term m35.term (by decide +kernel))
    · exact absurd (e_711.symm.trans e_731) (distinctMessages m109.term m135.term (by decide +kernel))
    · exact absurd (e_711.symm.trans e_733) (distinctMessages m109.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_614 with ⟨rfl, e_737, e_738⟩ | ⟨rfl, e_739, e_740⟩ | ⟨rfl, e_741, e_742⟩ | ⟨rfl, e_743, e_744⟩ | ⟨rfl, e_745, e_746⟩ | ⟨rfl, e_747, e_748⟩ | ⟨rfl, e_749, e_750⟩ | ⟨rfl, e_751, e_752⟩ | ⟨rfl, e_753, e_754⟩ | ⟨rfl, e_755, e_756⟩ | ⟨rfl, e_757, e_758⟩
    · exact absurd (e_735.symm.trans e_737) (distinctMessages m107.term m17.term (by decide +kernel))
    · exact absurd (e_735.symm.trans e_739) (distinctMessages m107.term m56.term (by decide +kernel))
    · exact absurd (e_735.symm.trans e_741) (distinctMessages m107.term m57.term (by decide +kernel))
    · exact absurd (e_735.symm.trans e_743) (distinctMessages m107.term m2.term (by decide +kernel))
    · exact absurd (e_735.symm.trans e_745) (distinctMessages m107.term m109.term (by decide +kernel))
    · decide
    · exact absurd (e_735.symm.trans e_749) (distinctMessages m107.term m105.term (by decide +kernel))
    · exact absurd (e_735.symm.trans e_751) (distinctMessages m107.term m34.term (by decide +kernel))
    · exact absurd (e_735.symm.trans e_753) (distinctMessages m107.term m35.term (by decide +kernel))
    · exact absurd (e_735.symm.trans e_755) (distinctMessages m107.term m135.term (by decide +kernel))
    · exact absurd (e_735.symm.trans e_757) (distinctMessages m107.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_614 with ⟨rfl, e_761, e_762⟩ | ⟨rfl, e_763, e_764⟩ | ⟨rfl, e_765, e_766⟩ | ⟨rfl, e_767, e_768⟩ | ⟨rfl, e_769, e_770⟩ | ⟨rfl, e_771, e_772⟩ | ⟨rfl, e_773, e_774⟩ | ⟨rfl, e_775, e_776⟩ | ⟨rfl, e_777, e_778⟩ | ⟨rfl, e_779, e_780⟩ | ⟨rfl, e_781, e_782⟩
    · exact absurd (e_759.symm.trans e_761) (distinctMessages m105.term m17.term (by decide +kernel))
    · exact absurd (e_759.symm.trans e_763) (distinctMessages m105.term m56.term (by decide +kernel))
    · exact absurd (e_759.symm.trans e_765) (distinctMessages m105.term m57.term (by decide +kernel))
    · exact absurd (e_759.symm.trans e_767) (distinctMessages m105.term m2.term (by decide +kernel))
    · exact absurd (e_759.symm.trans e_769) (distinctMessages m105.term m109.term (by decide +kernel))
    · exact absurd (e_759.symm.trans e_771) (distinctMessages m105.term m107.term (by decide +kernel))
    · decide
    · exact absurd (e_759.symm.trans e_775) (distinctMessages m105.term m34.term (by decide +kernel))
    · exact absurd (e_759.symm.trans e_777) (distinctMessages m105.term m35.term (by decide +kernel))
    · exact absurd (e_759.symm.trans e_779) (distinctMessages m105.term m135.term (by decide +kernel))
    · exact absurd (e_759.symm.trans e_781) (distinctMessages m105.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_614 with ⟨rfl, e_785, e_786⟩ | ⟨rfl, e_787, e_788⟩ | ⟨rfl, e_789, e_790⟩ | ⟨rfl, e_791, e_792⟩ | ⟨rfl, e_793, e_794⟩ | ⟨rfl, e_795, e_796⟩ | ⟨rfl, e_797, e_798⟩ | ⟨rfl, e_799, e_800⟩ | ⟨rfl, e_801, e_802⟩ | ⟨rfl, e_803, e_804⟩ | ⟨rfl, e_805, e_806⟩
    · exact absurd (e_783.symm.trans e_785) (distinctMessages m34.term m17.term (by decide +kernel))
    · exact absurd (e_783.symm.trans e_787) (distinctMessages m34.term m56.term (by decide +kernel))
    · exact absurd (e_783.symm.trans e_789) (distinctMessages m34.term m57.term (by decide +kernel))
    · exact absurd (e_783.symm.trans e_791) (distinctMessages m34.term m2.term (by decide +kernel))
    · exact absurd (e_783.symm.trans e_793) (distinctMessages m34.term m109.term (by decide +kernel))
    · exact absurd (e_783.symm.trans e_795) (distinctMessages m34.term m107.term (by decide +kernel))
    · exact absurd (e_783.symm.trans e_797) (distinctMessages m34.term m105.term (by decide +kernel))
    · decide
    · exact absurd (e_783.symm.trans e_801) (distinctMessages m34.term m35.term (by decide +kernel))
    · exact absurd (e_783.symm.trans e_803) (distinctMessages m34.term m135.term (by decide +kernel))
    · exact absurd (e_783.symm.trans e_805) (distinctMessages m34.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_614 with ⟨rfl, e_809, e_810⟩ | ⟨rfl, e_811, e_812⟩ | ⟨rfl, e_813, e_814⟩ | ⟨rfl, e_815, e_816⟩ | ⟨rfl, e_817, e_818⟩ | ⟨rfl, e_819, e_820⟩ | ⟨rfl, e_821, e_822⟩ | ⟨rfl, e_823, e_824⟩ | ⟨rfl, e_825, e_826⟩ | ⟨rfl, e_827, e_828⟩ | ⟨rfl, e_829, e_830⟩
    · exact absurd (e_807.symm.trans e_809) (distinctMessages m35.term m17.term (by decide +kernel))
    · exact absurd (e_807.symm.trans e_811) (distinctMessages m35.term m56.term (by decide +kernel))
    · exact absurd (e_807.symm.trans e_813) (distinctMessages m35.term m57.term (by decide +kernel))
    · exact absurd (e_807.symm.trans e_815) (distinctMessages m35.term m2.term (by decide +kernel))
    · exact absurd (e_807.symm.trans e_817) (distinctMessages m35.term m109.term (by decide +kernel))
    · exact absurd (e_807.symm.trans e_819) (distinctMessages m35.term m107.term (by decide +kernel))
    · exact absurd (e_807.symm.trans e_821) (distinctMessages m35.term m105.term (by decide +kernel))
    · exact absurd (e_807.symm.trans e_823) (distinctMessages m35.term m34.term (by decide +kernel))
    · decide
    · exact absurd (e_807.symm.trans e_827) (distinctMessages m35.term m135.term (by decide +kernel))
    · exact absurd (e_807.symm.trans e_829) (distinctMessages m35.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_614 with ⟨rfl, e_833, e_834⟩ | ⟨rfl, e_835, e_836⟩ | ⟨rfl, e_837, e_838⟩ | ⟨rfl, e_839, e_840⟩ | ⟨rfl, e_841, e_842⟩ | ⟨rfl, e_843, e_844⟩ | ⟨rfl, e_845, e_846⟩ | ⟨rfl, e_847, e_848⟩ | ⟨rfl, e_849, e_850⟩ | ⟨rfl, e_851, e_852⟩ | ⟨rfl, e_853, e_854⟩
    · exact absurd (e_831.symm.trans e_833) (distinctMessages m135.term m17.term (by decide +kernel))
    · exact absurd (e_831.symm.trans e_835) (distinctMessages m135.term m56.term (by decide +kernel))
    · exact absurd (e_831.symm.trans e_837) (distinctMessages m135.term m57.term (by decide +kernel))
    · exact absurd (e_831.symm.trans e_839) (distinctMessages m135.term m2.term (by decide +kernel))
    · exact absurd (e_831.symm.trans e_841) (distinctMessages m135.term m109.term (by decide +kernel))
    · exact absurd (e_831.symm.trans e_843) (distinctMessages m135.term m107.term (by decide +kernel))
    · exact absurd (e_831.symm.trans e_845) (distinctMessages m135.term m105.term (by decide +kernel))
    · exact absurd (e_831.symm.trans e_847) (distinctMessages m135.term m34.term (by decide +kernel))
    · exact absurd (e_831.symm.trans e_849) (distinctMessages m135.term m35.term (by decide +kernel))
    · decide
    · exact absurd (e_831.symm.trans e_853) (distinctMessages m135.term m55.term (by decide +kernel))
  · rcases rowsA_KeyGen h_614 with ⟨rfl, e_857, e_858⟩ | ⟨rfl, e_859, e_860⟩ | ⟨rfl, e_861, e_862⟩ | ⟨rfl, e_863, e_864⟩ | ⟨rfl, e_865, e_866⟩ | ⟨rfl, e_867, e_868⟩ | ⟨rfl, e_869, e_870⟩ | ⟨rfl, e_871, e_872⟩ | ⟨rfl, e_873, e_874⟩ | ⟨rfl, e_875, e_876⟩ | ⟨rfl, e_877, e_878⟩
    · exact absurd (e_855.symm.trans e_857) (distinctMessages m55.term m17.term (by decide +kernel))
    · exact absurd (e_855.symm.trans e_859) (distinctMessages m55.term m56.term (by decide +kernel))
    · exact absurd (e_855.symm.trans e_861) (distinctMessages m55.term m57.term (by decide +kernel))
    · exact absurd (e_855.symm.trans e_863) (distinctMessages m55.term m2.term (by decide +kernel))
    · exact absurd (e_855.symm.trans e_865) (distinctMessages m55.term m109.term (by decide +kernel))
    · exact absurd (e_855.symm.trans e_867) (distinctMessages m55.term m107.term (by decide +kernel))
    · exact absurd (e_855.symm.trans e_869) (distinctMessages m55.term m105.term (by decide +kernel))
    · exact absurd (e_855.symm.trans e_871) (distinctMessages m55.term m34.term (by decide +kernel))
    · exact absurd (e_855.symm.trans e_873) (distinctMessages m55.term m35.term (by decide +kernel))
    · exact absurd (e_855.symm.trans e_875) (distinctMessages m55.term m135.term (by decide +kernel))
    · decide

private theorem law_Naming_Structure : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.Naming_Structure.deep := by
  intro θ _
  change (∀ (msg_zone : Message), InDomain sourceTheory.sig .msg msg_zone → (∀ (msg_name : Message), InDomain sourceTheory.sig .msg msg_name → (∀ (time_i : Rat), ((observed "NameInZone" [cls msg_zone, cls msg_name] time_i) → (((EqE sourceTheory.sig.equations msg_zone m13.term) ∧ (EqE sourceTheory.sig.equations msg_name m159.term)) ∨ ((EqE sourceTheory.sig.equations msg_zone m43.term) ∧ (EqE sourceTheory.sig.equations msg_name m159.term)))))))
  intro x_879 _ x_880 _ t_881
  rintro h_882
  exact (absent (steps := witness) (f := _) (by rfl) h_882).elim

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

theorem proof : RHINE_Protocol_NSDI23_Revision.Attack_Fresh_Case_2 := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  change (∃ (msg_epoch : Message), InDomain sourceTheory.sig .msg msg_epoch ∧ (∃ (msg_childzone : Message), InDomain sourceTheory.sig .msg msg_childzone ∧ (∃ (msg_P : Message), InDomain sourceTheory.sig .msg msg_P ∧ (∃ (msg_C_0 : Message), InDomain sourceTheory.sig .msg msg_C_0 ∧ (∃ (msg_C : Message), InDomain sourceTheory.sig .msg msg_C ∧ (∃ (msg_zskC_0 : Message), InDomain sourceTheory.sig .msg msg_zskC_0 ∧ (∃ (msg_zskC : Message), InDomain sourceTheory.sig .msg msg_zskC ∧ (∃ (msg_CA : Message), InDomain sourceTheory.sig .msg msg_CA ∧ (∃ (msg_L1 : Message), InDomain sourceTheory.sig .msg msg_L1 ∧ (∃ (msg_L2 : Message), InDomain sourceTheory.sig .msg msg_L2 ∧ (∃ (time_i1 : Rat), (∃ (time_i2 : Rat), (∃ (time_k1 : Rat), (∃ (time_k2 : Rat), (∃ (time_k3 : Rat), ((observed "ChildKeyRegistered" [cls msg_epoch, cls msg_childzone, cls msg_P, cls msg_C_0, cls (.app "pk" [msg_zskC_0])] time_i1) ∧ ((observed "ChildZoneDelegated" [cls msg_epoch, cls msg_childzone, cls msg_P, cls msg_C, cls msg_zskC, cls msg_CA, cls msg_L1, cls msg_L2] time_i2) ∧ ((time_i1 < time_i2) ∧ ((¬ (EqE sourceTheory.sig.equations msg_zskC msg_zskC_0)) ∧ ((¬ (∃ (time_j : Rat), (observed "Compromised" [cls msg_P] time_j))) ∧ ((observed "Compromised" [cls msg_CA] time_k1) ∧ ((observed "Compromised" [cls msg_L1] time_k2) ∧ (observed "Compromised" [cls msg_L2] time_k3)))))))))))))))))))))))
  refine ⟨m32.term, m32.built, m43.term, m43.built, m4.term, m4.built, m135.term, m135.built, m2.term, m2.built, m44.term, m44.built, m53.term, m53.built, m55.term, m55.built, m56.term, m56.built, m57.term, m57.built, 40, 134, 44, 13, 16, ?_⟩
  refine ⟨?_, ?_⟩
  · exact (hasAction_sound (i := 39) (rep := rep) («as» := witness) (name := "ChildKeyRegistered") (args := [m32.term, m43.term, m4.term, m135.term, (.app "pk" [m44.term])]) (by decide +kernel))
  · refine ⟨?_, ?_⟩
    · exact (hasAction_sound (i := 133) (rep := rep) («as» := witness) (name := "ChildZoneDelegated") (args := [m32.term, m43.term, m4.term, m2.term, m53.term, m55.term, m56.term, m57.term]) (by decide +kernel))
    · refine ⟨?_, ?_⟩
      · decide
      · refine ⟨?_, ?_⟩
        · intro h_883
          exact absurd (Msg.cls_eq_iff.mpr h_883) (distinctMessages m53.term m44.term (by decide +kernel))
        · refine ⟨?_, ?_⟩
          · rintro ⟨t_885, h_886⟩
            rcases rowsA_Compromised h_886 with ⟨rfl, e_887⟩ | ⟨rfl, e_888⟩ | ⟨rfl, e_889⟩ | ⟨rfl, e_890⟩ | ⟨rfl, e_891⟩ | ⟨rfl, e_892⟩ | ⟨rfl, e_893⟩ | ⟨rfl, e_894⟩
            · exact absurd e_887 (distinctMessages m4.term m56.term (by decide +kernel))
            · exact absurd e_888 (distinctMessages m4.term m57.term (by decide +kernel))
            · exact absurd e_889 (distinctMessages m4.term m107.term (by decide +kernel))
            · exact absurd e_890 (distinctMessages m4.term m105.term (by decide +kernel))
            · exact absurd e_891 (distinctMessages m4.term m109.term (by decide +kernel))
            · exact absurd e_892 (distinctMessages m4.term m56.term (by decide +kernel))
            · exact absurd e_893 (distinctMessages m4.term m57.term (by decide +kernel))
            · exact absurd e_894 (distinctMessages m4.term m55.term (by decide +kernel))
          · refine ⟨?_, ?_⟩
            · exact (hasAction_sound (i := 43) (rep := rep) («as» := witness) (name := "Compromised") (args := [m55.term]) (by decide +kernel))
            · refine ⟨?_, ?_⟩
              · exact (hasAction_sound (i := 12) (rep := rep) («as» := witness) (name := "Compromised") (args := [m56.term]) (by decide +kernel))
              · exact (hasAction_sound (i := 15) (rep := rep) («as» := witness) (name := "Compromised") (args := [m57.term]) (by decide +kernel))

#tamarin_check_axioms proof

end RHINE_Protocol_NSDI23_Revision.Attack_Fresh_Case_2
