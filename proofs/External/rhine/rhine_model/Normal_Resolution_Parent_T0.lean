import External.rhine.rhine_model.Trace
import TamarinDyLean.ProtocolProofs.GroundAC

namespace RHINE_Protocol_NSDI23_Revision.Normal_Resolution_Parent_T0
open Tamarin.Semantics GroundExecution
open RHINE_Protocol_NSDI23_Revision

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := RHINE_Protocol_NSDI23_Revision.deep

private def m0 : Value sourceTheory.sig := .fresh 9
private def m1 : Value sourceTheory.sig := .app "pk" [m0] (by decide)
private def m2 : Value sourceTheory.sig := .fresh 14
private def m3 : Value sourceTheory.sig := .app "pk" [m2] (by decide)
private def m4 : Value sourceTheory.sig := .pub "T0"
private def m5 : Value sourceTheory.sig := .app "epoch" [m4] (by decide)
private def m6 : Value sourceTheory.sig := .pub "TBSCert"
private def m7 : Value sourceTheory.sig := .pub "Parent"
private def m8 : Value sourceTheory.sig := .app "zone" [m7] (by decide)
private def m9 : Value sourceTheory.sig := .pub "$P"
private def m10 : Value sourceTheory.sig := .fresh 19
private def m11 : Value sourceTheory.sig := .app "pk" [m10] (by decide)
private def m12 : Value sourceTheory.sig := .pub "$CA"
private def m13 : Value sourceTheory.sig := .app "pair" [m11, m12] (by decide)
private def m14 : Value sourceTheory.sig := .app "pair" [m9, m13] (by decide)
private def m15 : Value sourceTheory.sig := .app "pair" [m8, m14] (by decide)
private def m16 : Value sourceTheory.sig := .app "pair" [m6, m15] (by decide)
private def m17 : Value sourceTheory.sig := .pub "$L1"
private def m18 : Value sourceTheory.sig := .pub "$L2"
private def m19 : Value sourceTheory.sig := .app "pair" [m17, m18] (by decide)
private def m20 : Value sourceTheory.sig := .app "pair" [m16, m19] (by decide)
private def m21 : Value sourceTheory.sig := .fresh 4
private def m22 : Value sourceTheory.sig := .app "sign" [m20, m21] (by decide)
private def m23 : Value sourceTheory.sig := .pub "DSum"
private def m24 : Value sourceTheory.sig := .app "h" [m16] (by decide)
private def m25 : Value sourceTheory.sig := .pub "Delegations"
private def m26 : Value sourceTheory.sig := .pub "nil"
private def m27 : Value sourceTheory.sig := .app "zone" [m26] (by decide)
private def m28 : Value sourceTheory.sig := .app "pair" [m27, m27] (by decide)
private def m29 : Value sourceTheory.sig := .app "pair" [m25, m28] (by decide)
private def m30 : Value sourceTheory.sig := .app "pair" [m24, m29] (by decide)
private def m31 : Value sourceTheory.sig := .app "pair" [m8, m30] (by decide)
private def m32 : Value sourceTheory.sig := .app "pair" [m23, m31] (by decide)
private def m33 : Value sourceTheory.sig := .pub "RCert"
private def m34 : Value sourceTheory.sig := .app "pair" [m20, m22] (by decide)
private def m35 : Value sourceTheory.sig := .app "pair" [m33, m34] (by decide)
private def m36 : Value sourceTheory.sig := .pub "ChildX"
private def m37 : Value sourceTheory.sig := .app "zone" [m36] (by decide)
private def m38 : Value sourceTheory.sig := .fresh 40
private def m39 : Value sourceTheory.sig := .app "pk" [m38] (by decide)
private def m40 : Value sourceTheory.sig := .fresh 49
private def m41 : Value sourceTheory.sig := .app "pk" [m40] (by decide)
private def m42 : Value sourceTheory.sig := .fresh 54
private def m43 : Value sourceTheory.sig := .app "pk" [m42] (by decide)
private def m44 : Value sourceTheory.sig := .fresh 59
private def m45 : Value sourceTheory.sig := .app "pk" [m44] (by decide)
private def m46 : Value sourceTheory.sig := .app "pair" [m32, m5] (by decide)
private def m47 : Value sourceTheory.sig := .app "sign" [m46, m0] (by decide)
private def m48 : Value sourceTheory.sig := .app "sign" [m46, m2] (by decide)
private def m49 : Value sourceTheory.sig := .pub "NameX"
private def m50 : Value sourceTheory.sig := .app "name" [m49] (by decide)
private def m51 : Value sourceTheory.sig := .pub "$C"
private def m52 : Value sourceTheory.sig := .pub "SDReq"
private def m53 : Value sourceTheory.sig := .pub "$CA.1"
private def m54 : Value sourceTheory.sig := .pub "$L1.1"
private def m55 : Value sourceTheory.sig := .pub "$L2.1"
private def m56 : Value sourceTheory.sig := .app "pair" [m54, m55] (by decide)
private def m57 : Value sourceTheory.sig := .app "pair" [m53, m56] (by decide)
private def m58 : Value sourceTheory.sig := .app "pair" [m9, m57] (by decide)
private def m59 : Value sourceTheory.sig := .app "pair" [m39, m58] (by decide)
private def m60 : Value sourceTheory.sig := .app "pair" [m51, m59] (by decide)
private def m61 : Value sourceTheory.sig := .app "pair" [m37, m60] (by decide)
private def m62 : Value sourceTheory.sig := .app "pair" [m5, m61] (by decide)
private def m63 : Value sourceTheory.sig := .app "pair" [m52, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "sign" [m63, m38] (by decide)
private def m65 : Value sourceTheory.sig := .app "pair" [m63, m64] (by decide)
private def m66 : Value sourceTheory.sig := .app "pair" [m9, m65] (by decide)
private def m67 : Value sourceTheory.sig := .app "pair" [m51, m66] (by decide)
private def m68 : Value sourceTheory.sig := .pub "NameQuery"
private def m69 : Value sourceTheory.sig := .fresh 67
private def m70 : Value sourceTheory.sig := .app "pair" [m69, m50] (by decide)
private def m71 : Value sourceTheory.sig := .app "pair" [m68, m70] (by decide)
private def m72 : Value sourceTheory.sig := .pub "ZoneData"
private def m73 : Value sourceTheory.sig := .pub "RRecord"
private def m74 : Value sourceTheory.sig := .app "pair" [m8, m50] (by decide)
private def m75 : Value sourceTheory.sig := .app "pair" [m5, m74] (by decide)
private def m76 : Value sourceTheory.sig := .app "sign" [m75, m10] (by decide)
private def m77 : Value sourceTheory.sig := .app "pair" [m5, m76] (by decide)
private def m78 : Value sourceTheory.sig := .app "pair" [m8, m77] (by decide)
private def m79 : Value sourceTheory.sig := .app "pair" [m73, m78] (by decide)
private def m80 : Value sourceTheory.sig := .pub "RoA"
private def m81 : Value sourceTheory.sig := .pub "DSPSet"
private def m82 : Value sourceTheory.sig := .app "pair" [m47, m48] (by decide)
private def m83 : Value sourceTheory.sig := .app "pair" [m32, m82] (by decide)
private def m84 : Value sourceTheory.sig := .app "pair" [m5, m83] (by decide)
private def m85 : Value sourceTheory.sig := .app "pair" [m81, m84] (by decide)
private def m86 : Value sourceTheory.sig := .app "pair" [m80, m85] (by decide)
private def m87 : Value sourceTheory.sig := .app "pair" [m79, m86] (by decide)
private def m88 : Value sourceTheory.sig := .app "pair" [m72, m87] (by decide)
private def m89 : Value sourceTheory.sig := .pub "SDApproval"
private def m90 : Value sourceTheory.sig := .app "h" [m65] (by decide)
private def m91 : Value sourceTheory.sig := .app "pair" [m89, m90] (by decide)
private def m92 : Value sourceTheory.sig := .app "sign" [m91, m10] (by decide)
private def m93 : Value sourceTheory.sig := .app "pair" [m92, m35] (by decide)
private def m94 : Value sourceTheory.sig := .app "pair" [m51, m93] (by decide)
private def m95 : Value sourceTheory.sig := .app "pair" [m9, m94] (by decide)
private def m96 : Value sourceTheory.sig := .app "pair" [m35, m85] (by decide)
private def m97 : Value sourceTheory.sig := .app "pair" [m80, m96] (by decide)
private def m98 : Value sourceTheory.sig := .app "pair" [m79, m97] (by decide)
private def m99 : Value sourceTheory.sig := .pub "NameResponse"
private def m100 : Value sourceTheory.sig := .app "pair" [m69, m98] (by decide)
private def m101 : Value sourceTheory.sig := .app "pair" [m99, m100] (by decide)
private def m102 : Value sourceTheory.sig := .app "pk" [m21] (by decide)
private def m103 : Value sourceTheory.sig := .app "verify" [m47, m46, m1] (by decide)
private def m104 : Value sourceTheory.sig := .app "true" [] (by decide)
private def m105 : Value sourceTheory.sig := .app "verify" [m48, m46, m3] (by decide)
private def m106 : Value sourceTheory.sig := .app "verify" [m64, m63, m39] (by decide)
private def m107 : Value sourceTheory.sig := .app "verify" [m76, m75, m11] (by decide)
private def m108 : Value sourceTheory.sig := .app "verify" [m22, m20, m102] (by decide)
private def m109 : Value sourceTheory.sig := .pub "Role_Zone"
private def m110 : Value sourceTheory.sig := .pub "Role_CA"
private def m111 : Value sourceTheory.sig := .pub "Role_Logger"
private def m112 : Value sourceTheory.sig := .pub "Parent_Init"
private def m113 : Value sourceTheory.sig := .pub "DT_Global_Init_Log"
private def m114 : Value sourceTheory.sig := .pub "DSP_Retrieval"
private def m115 : Value sourceTheory.sig := .fresh 28
private def m116 : Value sourceTheory.sig := .app "pair" [m114, m115] (by decide)
private def m117 : Value sourceTheory.sig := .pub "Child_Init"
private def m118 : Value sourceTheory.sig := .app "pair" [m117, m38] (by decide)
private def m119 : Value sourceTheory.sig := .pub "Child_Key_Registered"
private def m120 : Value sourceTheory.sig := .app "pair" [m119, m37] (by decide)
private def m121 : Value sourceTheory.sig := .pub "Zone_Publish"
private def m122 : Value sourceTheory.sig := .app "pair" [m8, m5] (by decide)
private def m123 : Value sourceTheory.sig := .app "pair" [m121, m122] (by decide)
private def m124 : Value sourceTheory.sig := .pub "User_Receive_Verify"
private def m125 : Value sourceTheory.sig := .app "pair" [m124, m5] (by decide)
private def m126 : Value sourceTheory.sig := .pub "$U"
private def m127 : Value sourceTheory.sig := .fresh 0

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
    fresh sourceTheory 4,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 4)],
        publicNames := [("A", "$CA")] },
    fresh sourceTheory 9,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 9)],
        publicNames := [("A", "$L1")] },
    fresh sourceTheory 14,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 14)],
        publicNames := [("A", "$L2")] },
    fresh sourceTheory 19,
    -- Parent_Init
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("skCA", 4), ("zskP", 19)],
        messages := [("pkL1", m1), ("pkL2", m3)],
        publicNames := [("CA", "$CA"), ("L1", "$L1"), ("L2", "$L2"), ("P", "$P")] },
    fresh sourceTheory 28,
    -- Zone_Pre_Publish
    GroundBindings.protocolStep sourceTheory 39 (by decide) {
        fresh := [("dsrid", 28), ("zsk", 19)],
        messages := [("epoch", m5), ("rcert_sig", m22), ("tbsrc", m16), ("zone", m8)],
        publicNames := [("L1", "$L1"), ("L2", "$L2"), ("Z", "$P")] },
    -- Zone_Record_Generator_PX
    GroundBindings.protocolStep sourceTheory 37 (by decide) {},
    -- DT_Global_Init_Log
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
        messages := [("dsum_P", m32)] },
    -- DSP_Retrieval
    GroundBindings.protocolStep sourceTheory 33 (by decide) {
        fresh := [("dsrid", 28), ("skL1", 9), ("skL2", 14)],
        messages := [("dlgts", m29), ("epoch", m5), ("htbs", m24), ("rest", m26), ("zone", m8)],
        publicNames := [("Client", "$P"), ("L1", "$L1"), ("L2", "$L2")] },
    fresh sourceTheory 40,
    -- Child_Init
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("zskC", 40)],
        publicNames := [("C", "$C")] },
    -- Child_Init_Select_T0_X
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("zskC", 40)],
        publicNames := [("C", "$C")] },
    -- Parent_ChildRegister
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("zskP", 19)],
        messages := [("epoch", m5), ("rcP", m35), ("zone", m37), ("zpkC", m39)],
        publicNames := [("C", "$C"), ("P", "$P")] },
    fresh sourceTheory 49,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 49)],
        publicNames := [("A", "$CA.1")] },
    fresh sourceTheory 54,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 54)],
        publicNames := [("A", "$L1.1")] },
    fresh sourceTheory 59,
    -- Register_Pk
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("ltk", 59)],
        publicNames := [("A", "$L2.1")] },
    -- Child_Submit_SDR
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("zskC", 40)],
        messages := [("epoch", m5), ("pkCA", m41), ("pkL1", m43), ("pkL2", m45), ("zone", m37), ("zpkP", m11)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    fresh sourceTheory 67,
    -- User_Query_X
    GroundBindings.protocolStep sourceTheory 41 (by decide) {
        fresh := [("qid", 67)],
        publicNames := [("U", "$U")] },
    -- Zone_Publish
    GroundBindings.protocolStep sourceTheory 40 (by decide) {
        fresh := [("dsrid", 28), ("zsk", 19)],
        messages := [("dlgt1", m27), ("dlgt2", m27), ("dsp_sig1", m47), ("dsp_sig2", m48), ("epoch", m5), ("htbs", m24), ("name", m50), ("pkL1", m1), ("pkL2", m3), ("rcert_sig", m22), ("zone", m8), ("zpk", m11)],
        publicNames := [("CA", "$CA"), ("L1", "$L1"), ("L2", "$L2"), ("Z", "$P")] },
    observe sourceTheory m67,
    send sourceTheory m67,
    -- Parent_Approve_SDR
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("zskP", 19)],
        messages := [("epoch", m5), ("rcP", m35), ("sdr_sig", m64), ("zone", m37), ("zpkC", m39)],
        publicNames := [("C", "$C"), ("CA", "$CA.1"), ("L1", "$L1.1"), ("L2", "$L2.1"), ("P", "$P")] },
    publicName sourceTheory "NameResponse",
    observe sourceTheory m71,
    construct sourceTheory "snd" [m71] (by decide +kernel),
    construct sourceTheory "fst" [m70] (by decide +kernel),
    observe sourceTheory m88,
    construct sourceTheory "snd" [m88] (by decide +kernel),
    construct sourceTheory "fst" [m87] (by decide +kernel),
    publicName sourceTheory "RoA",
    observe sourceTheory m95,
    construct sourceTheory "snd" [m95] (by decide +kernel),
    construct sourceTheory "snd" [m94] (by decide +kernel),
    construct sourceTheory "snd" [m93] (by decide +kernel),
    construct sourceTheory "snd" [m87] (by decide +kernel),
    construct sourceTheory "snd" [m86] (by decide +kernel),
    construct sourceTheory "pair" [m35, m85] (by decide +kernel),
    construct sourceTheory "pair" [m80, m96] (by decide +kernel),
    construct sourceTheory "pair" [m79, m97] (by decide +kernel),
    construct sourceTheory "pair" [m69, m98] (by decide +kernel),
    construct sourceTheory "pair" [m99, m100] (by decide +kernel),
    send sourceTheory m101,
    -- User_Receive_Verify
    GroundBindings.protocolStep sourceTheory 42 (by decide) {
        fresh := [("qid", 67)],
        messages := [("dlgt1", m27), ("dlgt2", m27), ("dsp_sig1", m47), ("dsp_sig2", m48), ("epoch", m5), ("htbs", m24), ("pkCA", m102), ("pkL1", m1), ("pkL2", m3), ("qname", m50), ("rcert_sig", m22), ("rsig", m76), ("zone", m8), ("zpk", m11)],
        publicNames := [("CA", "$CA"), ("L1", "$L1"), ("L2", "$L2"), ("U", "$U"), ("Z", "$P")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Eq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Eq" xs q) :
    (q = 29 ∧ xs = [cls m103.term, cls m104.term]) ∨
    (q = 29 ∧ xs = [cls m105.term, cls m104.term]) ∨
    (q = 29 ∧ xs = [cls m24.term, cls m24.term]) ∨
    (q = 32 ∧ xs = [cls m106.term, cls m104.term]) ∨
    (q = 53 ∧ xs = [cls m107.term, cls m104.term]) ∨
    (q = 53 ∧ xs = [cls m108.term, cls m104.term]) ∨
    (q = 53 ∧ xs = [cls m103.term, cls m104.term]) ∨
    (q = 53 ∧ xs = [cls m105.term, cls m104.term]) ∨
    (q = 53 ∧ xs = [cls m24.term, cls m24.term]) ∨
    (q = 53 ∧ xs = [cls m27.term, cls m27.term]) ∨
    (q = 53 ∧ xs = [cls m27.term, cls m27.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(29, [m103.term, m104.term]), (29, [m105.term, m104.term]), (29, [m24.term, m24.term]), (32, [m106.term, m104.term]), (53, [m107.term, m104.term]), (53, [m108.term, m104.term]), (53, [m103.term, m104.term]), (53, [m105.term, m104.term]), (53, [m24.term, m24.term]), (53, [m27.term, m27.term]), (53, [m27.term, m27.term])] at hr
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

private theorem possibilities_IsType {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "IsType" xs q) :
    (q = 10 ∧ xs = [cls m109.term, cls m9.term]) ∨
    (q = 10 ∧ xs = [cls m110.term, cls m12.term]) ∨
    (q = 10 ∧ xs = [cls m111.term, cls m17.term]) ∨
    (q = 10 ∧ xs = [cls m111.term, cls m18.term]) ∨
    (q = 15 ∧ xs = [cls m111.term, cls m17.term]) ∨
    (q = 15 ∧ xs = [cls m111.term, cls m18.term]) ∨
    (q = 17 ∧ xs = [cls m109.term, cls m51.term]) ∨
    (q = 26 ∧ xs = [cls m110.term, cls m53.term]) ∨
    (q = 26 ∧ xs = [cls m111.term, cls m54.term]) ∨
    (q = 26 ∧ xs = [cls m111.term, cls m55.term]) ∨
    (q = 32 ∧ xs = [cls m110.term, cls m53.term]) ∨
    (q = 32 ∧ xs = [cls m111.term, cls m54.term]) ∨
    (q = 32 ∧ xs = [cls m111.term, cls m55.term]) ∨
    (q = 53 ∧ xs = [cls m109.term, cls m9.term]) ∨
    (q = 53 ∧ xs = [cls m110.term, cls m12.term]) ∨
    (q = 53 ∧ xs = [cls m111.term, cls m17.term]) ∨
    (q = 53 ∧ xs = [cls m111.term, cls m18.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(10, [m109.term, m9.term]), (10, [m110.term, m12.term]), (10, [m111.term, m17.term]), (10, [m111.term, m18.term]), (15, [m111.term, m17.term]), (15, [m111.term, m18.term]), (17, [m109.term, m51.term]), (26, [m110.term, m53.term]), (26, [m111.term, m54.term]), (26, [m111.term, m55.term]), (32, [m110.term, m53.term]), (32, [m111.term, m54.term]), (32, [m111.term, m55.term]), (53, [m109.term, m9.term]), (53, [m110.term, m12.term]), (53, [m111.term, m17.term]), (53, [m111.term, m18.term])] at hr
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

private theorem possibilities_KeyGen {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "KeyGen" xs q) :
    (q = 4 ∧ xs = [cls m12.term, cls m21.term]) ∨
    (q = 6 ∧ xs = [cls m17.term, cls m0.term]) ∨
    (q = 8 ∧ xs = [cls m18.term, cls m2.term]) ∨
    (q = 17 ∧ xs = [cls m51.term, cls m38.term]) ∨
    (q = 21 ∧ xs = [cls m53.term, cls m40.term]) ∨
    (q = 23 ∧ xs = [cls m54.term, cls m42.term]) ∨
    (q = 25 ∧ xs = [cls m55.term, cls m44.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(4, [m12.term, m21.term]), (6, [m17.term, m0.term]), (8, [m18.term, m2.term]), (17, [m51.term, m38.term]), (21, [m53.term, m40.term]), (23, [m54.term, m42.term]), (25, [m55.term, m44.term])] at hr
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
    (q = 53 ∧ xs = [cls m8.term, cls m50.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(53, [m8.term, m50.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_NotEq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "NotEq" xs q) :
    (q = 10 ∧ xs = [cls m12.term, cls m17.term]) ∨
    (q = 10 ∧ xs = [cls m12.term, cls m18.term]) ∨
    (q = 10 ∧ xs = [cls m17.term, cls m18.term]) ∨
    (q = 15 ∧ xs = [cls m17.term, cls m18.term]) ∨
    (q = 26 ∧ xs = [cls m53.term, cls m54.term]) ∨
    (q = 26 ∧ xs = [cls m53.term, cls m55.term]) ∨
    (q = 26 ∧ xs = [cls m54.term, cls m55.term]) ∨
    (q = 32 ∧ xs = [cls m53.term, cls m54.term]) ∨
    (q = 32 ∧ xs = [cls m53.term, cls m55.term]) ∨
    (q = 32 ∧ xs = [cls m54.term, cls m55.term]) ∨
    (q = 53 ∧ xs = [cls m12.term, cls m17.term]) ∨
    (q = 53 ∧ xs = [cls m12.term, cls m18.term]) ∨
    (q = 53 ∧ xs = [cls m17.term, cls m18.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(10, [m12.term, m17.term]), (10, [m12.term, m18.term]), (10, [m17.term, m18.term]), (15, [m17.term, m18.term]), (26, [m53.term, m54.term]), (26, [m53.term, m55.term]), (26, [m54.term, m55.term]), (32, [m53.term, m54.term]), (32, [m53.term, m55.term]), (32, [m54.term, m55.term]), (53, [m12.term, m17.term]), (53, [m12.term, m18.term]), (53, [m17.term, m18.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))))))))))

private theorem possibilities_OnlyOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyOnce" xs q) :
    (q = 10 ∧ xs = [cls m112.term]) ∨
    (q = 14 ∧ xs = [cls m113.term]) ∨
    (q = 15 ∧ xs = [cls m116.term]) ∨
    (q = 17 ∧ xs = [cls m118.term]) ∨
    (q = 19 ∧ xs = [cls m120.term]) ∨
    (q = 29 ∧ xs = [cls m123.term]) ∨
    (q = 53 ∧ xs = [cls m125.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(10, [m112.term]), (14, [m113.term]), (15, [m116.term]), (17, [m118.term]), (19, [m120.term]), (29, [m123.term]), (53, [m125.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))))

private theorem possibilities_ParentZoneInitialized {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ParentZoneInitialized" xs q) :
    (q = 10 ∧ xs = [cls m8.term, cls m9.term, cls m10.term, cls m12.term, cls m17.term, cls m18.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(10, [m8.term, m9.term, m10.term, m12.term, m17.term, m18.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_UserAcceptAnswer {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UserAcceptAnswer" xs q) :
    (q = 53 ∧ xs = [cls m5.term, cls m8.term, cls m126.term, cls m50.term, cls m11.term, cls m12.term, cls m17.term, cls m18.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(53, [m5.term, m8.term, m126.term, m50.term, m11.term, m12.term, m17.term, m18.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_UserSentQuery {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UserSentQuery" xs q) :
    (q = 2 ∧ xs = [cls m126.term, cls m127.term, cls m50.term]) ∨
    (q = 28 ∧ xs = [cls m126.term, cls m69.term, cls m50.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(2, [m126.term, m127.term, m50.term]), (28, [m126.term, m69.term, m50.term])] at hr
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
  have verified2 : cls m107.term = cls m104.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m75.term else m10.term))
  have verified3 : cls m103.term = cls m104.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m46.term else m0.term))
  have verified4 : cls m105.term = cls m104.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m46.term else m2.term))
  have verified5 : cls m108.term = cls m104.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m20.term else m21.term))
  have verified6 : cls m106.term = cls m104.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m63.term else m38.term))
  have apart0 : cls m24.term ≠ cls m104.term :=
    distinctMessages m24.term m104.term (by decide +kernel)
  have apart1 : cls m24.term ≠ cls m107.term :=
    distinctMessages m24.term m107.term (by decide +kernel)
  have apart2 : cls m24.term ≠ cls m103.term :=
    distinctMessages m24.term m103.term (by decide +kernel)
  have apart3 : cls m24.term ≠ cls m105.term :=
    distinctMessages m24.term m105.term (by decide +kernel)
  have apart4 : cls m24.term ≠ cls m108.term :=
    distinctMessages m24.term m108.term (by decide +kernel)
  have apart5 : cls m24.term ≠ cls m106.term :=
    distinctMessages m24.term m106.term (by decide +kernel)
  have apart6 : cls m24.term ≠ cls m27.term :=
    distinctMessages m24.term m27.term (by decide +kernel)
  have apart7 : cls m104.term ≠ cls m27.term :=
    distinctMessages m104.term m27.term (by decide +kernel)
  have apart12 : cls m107.term ≠ cls m27.term :=
    distinctMessages m107.term m27.term (by decide +kernel)
  have apart16 : cls m103.term ≠ cls m27.term :=
    distinctMessages m103.term m27.term (by decide +kernel)
  have apart19 : cls m105.term ≠ cls m27.term :=
    distinctMessages m105.term m27.term (by decide +kernel)
  have apart21 : cls m108.term ≠ cls m27.term :=
    distinctMessages m108.term m27.term (by decide +kernel)
  have apart22 : cls m106.term ≠ cls m27.term :=
    distinctMessages m106.term m27.term (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_Inequality : Models sourceTheory.sig (actionsTrace witness) RHINE_Protocol_NSDI23_Revision.Inequality.deep := by
  intro θ _
  change (¬ (∃ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x ∧ (∃ (time_i : Rat), (observed "NotEq" [cls msg_x, cls msg_x] time_i))))
  rintro ⟨msg_x, _, time_i, h0⟩
  have rows_h0 := possibilities_NotEq h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have apart0 : cls m12.term ≠ cls m53.term :=
    distinctMessages m12.term m53.term (by decide +kernel)
  have apart1 : cls m12.term ≠ cls m17.term :=
    distinctMessages m12.term m17.term (by decide +kernel)
  have apart2 : cls m12.term ≠ cls m54.term :=
    distinctMessages m12.term m54.term (by decide +kernel)
  have apart3 : cls m12.term ≠ cls m18.term :=
    distinctMessages m12.term m18.term (by decide +kernel)
  have apart4 : cls m12.term ≠ cls m55.term :=
    distinctMessages m12.term m55.term (by decide +kernel)
  have apart5 : cls m53.term ≠ cls m17.term :=
    distinctMessages m53.term m17.term (by decide +kernel)
  have apart6 : cls m53.term ≠ cls m54.term :=
    distinctMessages m53.term m54.term (by decide +kernel)
  have apart7 : cls m53.term ≠ cls m18.term :=
    distinctMessages m53.term m18.term (by decide +kernel)
  have apart8 : cls m53.term ≠ cls m55.term :=
    distinctMessages m53.term m55.term (by decide +kernel)
  have apart9 : cls m17.term ≠ cls m54.term :=
    distinctMessages m17.term m54.term (by decide +kernel)
  have apart10 : cls m17.term ≠ cls m18.term :=
    distinctMessages m17.term m18.term (by decide +kernel)
  have apart11 : cls m17.term ≠ cls m55.term :=
    distinctMessages m17.term m55.term (by decide +kernel)
  have apart12 : cls m54.term ≠ cls m18.term :=
    distinctMessages m54.term m18.term (by decide +kernel)
  have apart13 : cls m54.term ≠ cls m55.term :=
    distinctMessages m54.term m55.term (by decide +kernel)
  have apart14 : cls m18.term ≠ cls m55.term :=
    distinctMessages m18.term m55.term (by decide +kernel)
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
  have apart0 : cls m118.term ≠ cls m120.term :=
    distinctMessages m118.term m120.term (by decide +kernel)
  have apart1 : cls m118.term ≠ cls m116.term :=
    distinctMessages m118.term m116.term (by decide +kernel)
  have apart2 : cls m118.term ≠ cls m125.term :=
    distinctMessages m118.term m125.term (by decide +kernel)
  have apart3 : cls m118.term ≠ cls m123.term :=
    distinctMessages m118.term m123.term (by decide +kernel)
  have apart4 : cls m118.term ≠ cls m113.term :=
    distinctMessages m118.term m113.term (by decide +kernel)
  have apart5 : cls m118.term ≠ cls m112.term :=
    distinctMessages m118.term m112.term (by decide +kernel)
  have apart6 : cls m120.term ≠ cls m116.term :=
    distinctMessages m120.term m116.term (by decide +kernel)
  have apart7 : cls m120.term ≠ cls m125.term :=
    distinctMessages m120.term m125.term (by decide +kernel)
  have apart8 : cls m120.term ≠ cls m123.term :=
    distinctMessages m120.term m123.term (by decide +kernel)
  have apart9 : cls m120.term ≠ cls m113.term :=
    distinctMessages m120.term m113.term (by decide +kernel)
  have apart10 : cls m120.term ≠ cls m112.term :=
    distinctMessages m120.term m112.term (by decide +kernel)
  have apart11 : cls m116.term ≠ cls m125.term :=
    distinctMessages m116.term m125.term (by decide +kernel)
  have apart12 : cls m116.term ≠ cls m123.term :=
    distinctMessages m116.term m123.term (by decide +kernel)
  have apart13 : cls m116.term ≠ cls m113.term :=
    distinctMessages m116.term m113.term (by decide +kernel)
  have apart14 : cls m116.term ≠ cls m112.term :=
    distinctMessages m116.term m112.term (by decide +kernel)
  have apart15 : cls m125.term ≠ cls m123.term :=
    distinctMessages m125.term m123.term (by decide +kernel)
  have apart16 : cls m125.term ≠ cls m113.term :=
    distinctMessages m125.term m113.term (by decide +kernel)
  have apart17 : cls m125.term ≠ cls m112.term :=
    distinctMessages m125.term m112.term (by decide +kernel)
  have apart18 : cls m123.term ≠ cls m113.term :=
    distinctMessages m123.term m113.term (by decide +kernel)
  have apart19 : cls m123.term ≠ cls m112.term :=
    distinctMessages m123.term m112.term (by decide +kernel)
  have apart20 : cls m113.term ≠ cls m112.term :=
    distinctMessages m113.term m112.term (by decide +kernel)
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
  have apart0 : cls m110.term ≠ cls m111.term :=
    distinctMessages m110.term m111.term (by decide +kernel)
  have apart1 : cls m110.term ≠ cls m109.term :=
    distinctMessages m110.term m109.term (by decide +kernel)
  have apart2 : cls m111.term ≠ cls m109.term :=
    distinctMessages m111.term m109.term (by decide +kernel)
  have apart3 : cls m51.term ≠ cls m12.term :=
    distinctMessages m51.term m12.term (by decide +kernel)
  have apart4 : cls m51.term ≠ cls m53.term :=
    distinctMessages m51.term m53.term (by decide +kernel)
  have apart5 : cls m51.term ≠ cls m17.term :=
    distinctMessages m51.term m17.term (by decide +kernel)
  have apart6 : cls m51.term ≠ cls m54.term :=
    distinctMessages m51.term m54.term (by decide +kernel)
  have apart7 : cls m51.term ≠ cls m18.term :=
    distinctMessages m51.term m18.term (by decide +kernel)
  have apart8 : cls m51.term ≠ cls m55.term :=
    distinctMessages m51.term m55.term (by decide +kernel)
  have apart9 : cls m51.term ≠ cls m9.term :=
    distinctMessages m51.term m9.term (by decide +kernel)
  have apart10 : cls m12.term ≠ cls m53.term :=
    distinctMessages m12.term m53.term (by decide +kernel)
  have apart11 : cls m12.term ≠ cls m17.term :=
    distinctMessages m12.term m17.term (by decide +kernel)
  have apart12 : cls m12.term ≠ cls m54.term :=
    distinctMessages m12.term m54.term (by decide +kernel)
  have apart13 : cls m12.term ≠ cls m18.term :=
    distinctMessages m12.term m18.term (by decide +kernel)
  have apart14 : cls m12.term ≠ cls m55.term :=
    distinctMessages m12.term m55.term (by decide +kernel)
  have apart15 : cls m12.term ≠ cls m9.term :=
    distinctMessages m12.term m9.term (by decide +kernel)
  have apart16 : cls m53.term ≠ cls m17.term :=
    distinctMessages m53.term m17.term (by decide +kernel)
  have apart17 : cls m53.term ≠ cls m54.term :=
    distinctMessages m53.term m54.term (by decide +kernel)
  have apart18 : cls m53.term ≠ cls m18.term :=
    distinctMessages m53.term m18.term (by decide +kernel)
  have apart19 : cls m53.term ≠ cls m55.term :=
    distinctMessages m53.term m55.term (by decide +kernel)
  have apart20 : cls m53.term ≠ cls m9.term :=
    distinctMessages m53.term m9.term (by decide +kernel)
  have apart21 : cls m17.term ≠ cls m54.term :=
    distinctMessages m17.term m54.term (by decide +kernel)
  have apart22 : cls m17.term ≠ cls m18.term :=
    distinctMessages m17.term m18.term (by decide +kernel)
  have apart23 : cls m17.term ≠ cls m55.term :=
    distinctMessages m17.term m55.term (by decide +kernel)
  have apart24 : cls m17.term ≠ cls m9.term :=
    distinctMessages m17.term m9.term (by decide +kernel)
  have apart25 : cls m54.term ≠ cls m18.term :=
    distinctMessages m54.term m18.term (by decide +kernel)
  have apart26 : cls m54.term ≠ cls m55.term :=
    distinctMessages m54.term m55.term (by decide +kernel)
  have apart27 : cls m54.term ≠ cls m9.term :=
    distinctMessages m54.term m9.term (by decide +kernel)
  have apart28 : cls m18.term ≠ cls m55.term :=
    distinctMessages m18.term m55.term (by decide +kernel)
  have apart29 : cls m18.term ≠ cls m9.term :=
    distinctMessages m18.term m9.term (by decide +kernel)
  have apart30 : cls m55.term ≠ cls m9.term :=
    distinctMessages m55.term m9.term (by decide +kernel)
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
  have apart0 : cls m0.term ≠ cls m2.term :=
    distinctMessages m0.term m2.term (by decide +kernel)
  have apart1 : cls m0.term ≠ cls m40.term :=
    distinctMessages m0.term m40.term (by decide +kernel)
  have apart2 : cls m0.term ≠ cls m42.term :=
    distinctMessages m0.term m42.term (by decide +kernel)
  have apart3 : cls m0.term ≠ cls m44.term :=
    distinctMessages m0.term m44.term (by decide +kernel)
  have apart4 : cls m0.term ≠ cls m21.term :=
    distinctMessages m0.term m21.term (by decide +kernel)
  have apart5 : cls m0.term ≠ cls m38.term :=
    distinctMessages m0.term m38.term (by decide +kernel)
  have apart6 : cls m2.term ≠ cls m40.term :=
    distinctMessages m2.term m40.term (by decide +kernel)
  have apart7 : cls m2.term ≠ cls m42.term :=
    distinctMessages m2.term m42.term (by decide +kernel)
  have apart8 : cls m2.term ≠ cls m44.term :=
    distinctMessages m2.term m44.term (by decide +kernel)
  have apart9 : cls m2.term ≠ cls m21.term :=
    distinctMessages m2.term m21.term (by decide +kernel)
  have apart10 : cls m2.term ≠ cls m38.term :=
    distinctMessages m2.term m38.term (by decide +kernel)
  have apart11 : cls m40.term ≠ cls m42.term :=
    distinctMessages m40.term m42.term (by decide +kernel)
  have apart12 : cls m40.term ≠ cls m44.term :=
    distinctMessages m40.term m44.term (by decide +kernel)
  have apart13 : cls m40.term ≠ cls m21.term :=
    distinctMessages m40.term m21.term (by decide +kernel)
  have apart14 : cls m40.term ≠ cls m38.term :=
    distinctMessages m40.term m38.term (by decide +kernel)
  have apart15 : cls m42.term ≠ cls m44.term :=
    distinctMessages m42.term m44.term (by decide +kernel)
  have apart16 : cls m42.term ≠ cls m21.term :=
    distinctMessages m42.term m21.term (by decide +kernel)
  have apart17 : cls m42.term ≠ cls m38.term :=
    distinctMessages m42.term m38.term (by decide +kernel)
  have apart18 : cls m44.term ≠ cls m21.term :=
    distinctMessages m44.term m21.term (by decide +kernel)
  have apart19 : cls m44.term ≠ cls m38.term :=
    distinctMessages m44.term m38.term (by decide +kernel)
  have apart20 : cls m21.term ≠ cls m38.term :=
    distinctMessages m21.term m38.term (by decide +kernel)
  have apart21 : cls m51.term ≠ cls m12.term :=
    distinctMessages m51.term m12.term (by decide +kernel)
  have apart22 : cls m51.term ≠ cls m53.term :=
    distinctMessages m51.term m53.term (by decide +kernel)
  have apart23 : cls m51.term ≠ cls m17.term :=
    distinctMessages m51.term m17.term (by decide +kernel)
  have apart24 : cls m51.term ≠ cls m54.term :=
    distinctMessages m51.term m54.term (by decide +kernel)
  have apart25 : cls m51.term ≠ cls m18.term :=
    distinctMessages m51.term m18.term (by decide +kernel)
  have apart26 : cls m51.term ≠ cls m55.term :=
    distinctMessages m51.term m55.term (by decide +kernel)
  have apart27 : cls m12.term ≠ cls m53.term :=
    distinctMessages m12.term m53.term (by decide +kernel)
  have apart28 : cls m12.term ≠ cls m17.term :=
    distinctMessages m12.term m17.term (by decide +kernel)
  have apart29 : cls m12.term ≠ cls m54.term :=
    distinctMessages m12.term m54.term (by decide +kernel)
  have apart30 : cls m12.term ≠ cls m18.term :=
    distinctMessages m12.term m18.term (by decide +kernel)
  have apart31 : cls m12.term ≠ cls m55.term :=
    distinctMessages m12.term m55.term (by decide +kernel)
  have apart32 : cls m53.term ≠ cls m17.term :=
    distinctMessages m53.term m17.term (by decide +kernel)
  have apart33 : cls m53.term ≠ cls m54.term :=
    distinctMessages m53.term m54.term (by decide +kernel)
  have apart34 : cls m53.term ≠ cls m18.term :=
    distinctMessages m53.term m18.term (by decide +kernel)
  have apart35 : cls m53.term ≠ cls m55.term :=
    distinctMessages m53.term m55.term (by decide +kernel)
  have apart36 : cls m17.term ≠ cls m54.term :=
    distinctMessages m17.term m54.term (by decide +kernel)
  have apart37 : cls m17.term ≠ cls m18.term :=
    distinctMessages m17.term m18.term (by decide +kernel)
  have apart38 : cls m17.term ≠ cls m55.term :=
    distinctMessages m17.term m55.term (by decide +kernel)
  have apart39 : cls m54.term ≠ cls m18.term :=
    distinctMessages m54.term m18.term (by decide +kernel)
  have apart40 : cls m54.term ≠ cls m55.term :=
    distinctMessages m54.term m55.term (by decide +kernel)
  have apart41 : cls m18.term ≠ cls m55.term :=
    distinctMessages m18.term m55.term (by decide +kernel)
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

theorem proof : RHINE_Protocol_NSDI23_Revision.Normal_Resolution_Parent_T0 := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m9.term, m9.built, m10.term, m10.built, m12.term, m12.built, m17.term, m17.built, m18.term, m18.built, m126.term, m126.built, m127.term, m127.built, m50.term, m50.built, 10, 2, 53,
    ⟨⟨10, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))⟩, ⟨⟨2, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨53, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))⟩, (by rintro ⟨_, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred)⟩⟩⟩⟩

#tamarin_check_axioms proof

end RHINE_Protocol_NSDI23_Revision.Normal_Resolution_Parent_T0
