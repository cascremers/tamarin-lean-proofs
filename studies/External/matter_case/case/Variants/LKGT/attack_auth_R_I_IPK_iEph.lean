import TamarinDyLean.ProtocolProofs.GroundSingle
import External.matter_case.case.Variants.LKGT.Trace
import TamarinDyLean.ProtocolProofs.GeneratorExponent
import TamarinDyLean.ProtocolProofs.FreeApart
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace MatterCASE.attack_auth_R_I_IPK_iEph
open Tamarin.Semantics GroundExecution
open MatterCASE

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private abbrev sourceTheory := MatterCASE.deep

private def m0 : Value sourceTheory.sig := .fresh 1
private def m1 : Value sourceTheory.sig := .fresh 2
private def m2 : Value sourceTheory.sig := .fresh 0
private def m3 : Value sourceTheory.sig := .app "pk" [m2] (by decide)
private def m4 : Value sourceTheory.sig := .fresh 10
private def m5 : Value sourceTheory.sig := .fresh 9
private def m6 : Value sourceTheory.sig := .app "pk" [m4] (by decide)
private def m7 : Value sourceTheory.sig := .app "pair" [m0, m6] (by decide)
private def m8 : Value sourceTheory.sig := .app "pair" [m5, m7] (by decide)
private def m9 : Value sourceTheory.sig := .app "sign" [m8, m2] (by decide)
private def m10 : Value sourceTheory.sig := .app "pair" [m8, m9] (by decide)
private def m11 : Value sourceTheory.sig := .pub "g"
private def m12 : Value sourceTheory.sig := .fresh 17
private def m13 : Value sourceTheory.sig := .app "exp" [m11, m12] (by decide)
private def m14 : Value sourceTheory.sig := .pub "Sigma1"
private def m15 : Value sourceTheory.sig := .fresh 18
private def m16 : Value sourceTheory.sig := .fresh 19
private def m17 : Value sourceTheory.sig := .app "pair" [m0, m5] (by decide)
private def m18 : Value sourceTheory.sig := .app "pair" [m3, m17] (by decide)
private def m19 : Value sourceTheory.sig := .app "pair" [m15, m18] (by decide)
private def m20 : Value sourceTheory.sig := .app "hmac" [m1, m19] (by decide)
private def m21 : Value sourceTheory.sig := .pub "noResumption"
private def m22 : Value sourceTheory.sig := .app "pair" [m13, m21] (by decide)
private def m23 : Value sourceTheory.sig := .app "pair" [m20, m22] (by decide)
private def m24 : Value sourceTheory.sig := .app "pair" [m16, m23] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m15, m24] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m14, m25] (by decide)
private def m27 : Value sourceTheory.sig := .pub "Sigma2"
private def m28 : Value sourceTheory.sig := .fresh 31
private def m29 : Value sourceTheory.sig := .fresh 32
private def m30 : Value sourceTheory.sig := .fresh 30
private def m31 : Value sourceTheory.sig := .app "exp" [m11, m30] (by decide)
private def m32 : Value sourceTheory.sig := .app "mult" [m12, m30] (by decide)
private def m33 : Value sourceTheory.sig := .app "exp" [m11, m32] (by decide)
private def m34 : Value sourceTheory.sig := .app "h" [m26] (by decide)
private def m35 : Value sourceTheory.sig := .app "pair" [m31, m34] (by decide)
private def m36 : Value sourceTheory.sig := .app "pair" [m28, m35] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m1, m36] (by decide)
private def m38 : Value sourceTheory.sig := .app "kdf" [m33, m37, m27] (by decide)
private def m39 : Value sourceTheory.sig := .app "pair" [m31, m13] (by decide)
private def m40 : Value sourceTheory.sig := .app "pair" [m10, m39] (by decide)
private def m41 : Value sourceTheory.sig := .app "sign" [m40, m4] (by decide)
private def m42 : Value sourceTheory.sig := .fresh 33
private def m43 : Value sourceTheory.sig := .app "pair" [m41, m42] (by decide)
private def m44 : Value sourceTheory.sig := .app "pair" [m10, m43] (by decide)
private def m45 : Value sourceTheory.sig := .pub "empty"
private def m46 : Value sourceTheory.sig := .pub "NCASE_Sigma2N"
private def m47 : Value sourceTheory.sig := .app "aead_enc" [m38, m44, m45, m46] (by decide)
private def m48 : Value sourceTheory.sig := .app "pair" [m31, m47] (by decide)
private def m49 : Value sourceTheory.sig := .app "pair" [m29, m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "pair" [m28, m49] (by decide)
private def m51 : Value sourceTheory.sig := .app "pair" [m27, m50] (by decide)
private def m52 : Value sourceTheory.sig := .pub "?rSid.1"
private def m53 : Value sourceTheory.sig := .app "pair" [m52, m48] (by decide)
private def m54 : Value sourceTheory.sig := .app "pair" [m28, m53] (by decide)
private def m55 : Value sourceTheory.sig := .app "pair" [m27, m54] (by decide)
private def m56 : Value sourceTheory.sig := .app "pair" [m26, m51] (by decide)
private def m57 : Value sourceTheory.sig := .app "h" [m56] (by decide)
private def m58 : Value sourceTheory.sig := .app "pair" [m1, m57] (by decide)
private def m59 : Value sourceTheory.sig := .pub "Sigma3"
private def m60 : Value sourceTheory.sig := .app "pair" [m26, m55] (by decide)
private def m61 : Value sourceTheory.sig := .app "h" [m60] (by decide)
private def m62 : Value sourceTheory.sig := .app "pair" [m1, m61] (by decide)
private def m63 : Value sourceTheory.sig := .app "kdf" [m33, m62, m59] (by decide)
private def m64 : Value sourceTheory.sig := .app "pair" [m13, m31] (by decide)
private def m65 : Value sourceTheory.sig := .app "pair" [m10, m64] (by decide)
private def m66 : Value sourceTheory.sig := .app "sign" [m65, m4] (by decide)
private def m67 : Value sourceTheory.sig := .app "pair" [m10, m66] (by decide)
private def m68 : Value sourceTheory.sig := .pub "NCASE_Sigma3N"
private def m69 : Value sourceTheory.sig := .app "aead_enc" [m63, m67, m45, m68] (by decide)
private def m70 : Value sourceTheory.sig := .app "pair" [m59, m69] (by decide)
private def m71 : Value sourceTheory.sig := .app "pair" [m0, m3] (by decide)
private def m72 : Value sourceTheory.sig := .app "kdf" [m33, m58, m59] (by decide)
private def m73 : Value sourceTheory.sig := .app "aead_enc" [m72, m67, m45, m68] (by decide)
private def m74 : Value sourceTheory.sig := .app "pair" [m59, m73] (by decide)
private def m75 : Value sourceTheory.sig := .app "exp" [m13, m30] (by decide)
private def m76 : Value sourceTheory.sig := .app "kdf" [m75, m58, m59] (by decide)
private def m77 : Value sourceTheory.sig := .app "aead_enc" [m76, m67, m45, m68] (by decide)
private def m78 : Value sourceTheory.sig := .app "pair" [m59, m77] (by decide)
private def m79 : Value sourceTheory.sig := .app "pair" [m51, m78] (by decide)
private def m80 : Value sourceTheory.sig := .app "pair" [m26, m79] (by decide)
private def m81 : Value sourceTheory.sig := .app "h" [m80] (by decide)
private def m82 : Value sourceTheory.sig := .app "pair" [m1, m81] (by decide)
private def m83 : Value sourceTheory.sig := .pub "SessionKeys"
private def m84 : Value sourceTheory.sig := .app "kdf" [m75, m82, m83] (by decide)
private def m85 : Value sourceTheory.sig := .app "verify" [m9, m8, m3] (by decide)
private def m86 : Value sourceTheory.sig := .app "true" [] (by decide)
private def m87 : Value sourceTheory.sig := .app "verify" [m41, m40, m6] (by decide)
private def m88 : Value sourceTheory.sig := .app "verify" [m66, m65, m6] (by decide)
private def m89 : Value sourceTheory.sig := .app "exp" [m31, m12] (by decide)
private def m90 : Value sourceTheory.sig := .app "kdf" [m89, m37, m27] (by decide)
private def m91 : Value sourceTheory.sig := .app "aead_enc" [m90, m44, m45, m46] (by decide)
private def m92 : Value sourceTheory.sig := .app "pair" [m31, m91] (by decide)
private def m93 : Value sourceTheory.sig := .app "pair" [m52, m92] (by decide)
private def m94 : Value sourceTheory.sig := .app "pair" [m28, m93] (by decide)
private def m95 : Value sourceTheory.sig := .app "pair" [m27, m94] (by decide)
private def m96 : Value sourceTheory.sig := .app "pair" [m26, m95] (by decide)
private def m97 : Value sourceTheory.sig := .app "h" [m96] (by decide)
private def m98 : Value sourceTheory.sig := .app "pair" [m1, m97] (by decide)
private def m99 : Value sourceTheory.sig := .app "kdf" [m89, m98, m59] (by decide)
private def m100 : Value sourceTheory.sig := .app "aead_enc" [m99, m67, m45, m68] (by decide)
private def m101 : Value sourceTheory.sig := .app "pair" [m59, m100] (by decide)
private def m102 : Value sourceTheory.sig := .app "pair" [m95, m101] (by decide)
private def m103 : Value sourceTheory.sig := .app "pair" [m26, m102] (by decide)
private def m104 : Value sourceTheory.sig := .app "h" [m103] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m1, m104] (by decide)
private def m106 : Value sourceTheory.sig := .app "kdf" [m89, m105, m83] (by decide)
private def m107 : Value sourceTheory.sig := .app "pair" [m51, m74] (by decide)
private def m108 : Value sourceTheory.sig := .app "pair" [m26, m107] (by decide)
private def m109 : Value sourceTheory.sig := .app "h" [m108] (by decide)
private def m110 : Value sourceTheory.sig := .app "pair" [m1, m109] (by decide)
private def m111 : Value sourceTheory.sig := .app "kdf" [m33, m110, m83] (by decide)

private theorem sigOK : TamarinDyLean.SigOK sourceTheory.sig :=
  .of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

private theorem powDistinct (p : PV) (i j : Nat) (different : i ≠ j) :
    Msg.cls sourceTheory.sig.equations (.app "exp" [.pub p, .fresh i] : Message) ≠
    Msg.cls sourceTheory.sig.equations (.app "exp" [.pub p, .fresh j]) := by
  intro eq
  exact different (TamarinDyLean.fresh_cls_inj sigOK
    (TamarinDyLean.public_generator_injective sigOK rfl (by decide) p (.fresh i) (.fresh j) eq))

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.powers (GroundAC.extend (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel))
    "mult" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered) (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    fresh sourceTheory 1,
    fresh sourceTheory 2,
    -- Fabric_Setup
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("fid", 1), ("ipk", 2), ("rootSk", 0)] },
    -- IPK_Leak
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        messages := [("fid", m0), ("ipk", m1), ("rootPk", m3)] },
    fresh sourceTheory 9,
    fresh sourceTheory 10,
    -- Node_Commission
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("NOsK", 10), ("fid", 1), ("nid", 9)],
        messages := [("rootSk", m2)] },
    -- IPK_Leak
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        messages := [("fid", m0), ("ipk", m1), ("rootPk", m3)] },
    fresh sourceTheory 17,
    fresh sourceTheory 18,
    fresh sourceTheory 19,
    -- I_Sigma1
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("fid", 1), ("iEphsK", 17), ("iRand", 18), ("iSid", 19)],
        messages := [("iNOsK", m4), ("iNid", m5), ("ipk", m1), ("nocI", m10), ("rNid", m5), ("rootPk", m3)] },
    -- iEphsk_Leak
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("iEphsK", 17)],
        messages := [("iEphpK", m13), ("iNid", m5)] },
    -- iEphsk_Leak
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("iEphsK", 17)],
        messages := [("iEphpK", m13), ("iNid", m5)] },
    publicName sourceTheory "Sigma1",
    observe sourceTheory m26,
    construct sourceTheory "snd" [m26] (by decide +kernel),
    construct sourceTheory "fst" [m25] (by decide +kernel),
    construct sourceTheory "snd" [m25] (by decide +kernel),
    construct sourceTheory "fst" [m24] (by decide +kernel),
    construct sourceTheory "snd" [m24] (by decide +kernel),
    construct sourceTheory "fst" [m23] (by decide +kernel),
    construct sourceTheory "snd" [m23] (by decide +kernel),
    construct sourceTheory "fst" [m22] (by decide +kernel),
    publicName sourceTheory "noResumption",
    send sourceTheory m26,
    fresh sourceTheory 30,
    fresh sourceTheory 31,
    fresh sourceTheory 32,
    fresh sourceTheory 33,
    -- R_Sigma2
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("fid", 1), ("rEphsK", 30), ("rRand", 31), ("rSid", 32), ("resId", 33)],
        messages := [("iEphpK", m13), ("iRand", m15), ("iSid", m16), ("ipk", m1), ("nocR", m10), ("rNOsK", m4), ("rNid", m5), ("rootPk", m3)] },
    publicName sourceTheory "Sigma2",
    observe sourceTheory m51,
    construct sourceTheory "snd" [m51] (by decide +kernel),
    construct sourceTheory "fst" [m50] (by decide +kernel),
    publicName sourceTheory "?rSid.1",
    construct sourceTheory "snd" [m50] (by decide +kernel),
    construct sourceTheory "snd" [m49] (by decide +kernel),
    construct sourceTheory "fst" [m48] (by decide +kernel),
    construct sourceTheory "snd" [m48] (by decide +kernel),
    construct sourceTheory "pair" [m52, m48] (by decide +kernel),
    construct sourceTheory "pair" [m28, m53] (by decide +kernel),
    construct sourceTheory "pair" [m27, m54] (by decide +kernel),
    send sourceTheory m55,
    -- I_Sigma3
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("fid", 1), ("iEphsK", 17)],
        messages := [("Msg1", m26), ("certSigR", m9), ("iNOsK", m4), ("iNid", m5), ("ipk", m1), ("nocI", m10), ("pkR", m6), ("rEphpK", m31), ("rNid", m5), ("rRand", m28), ("rSid", m52), ("resId", m42), ("rootPk", m3), ("sig2", m41)] },
    publicName sourceTheory "Sigma3",
    observe sourceTheory m12,
    construct sourceTheory "exp" [m31, m12] (by decide +kernel),
    observe sourceTheory m1,
    construct sourceTheory "pair" [m26, m51] (by decide +kernel),
    construct sourceTheory "h" [m56] (by decide +kernel),
    construct sourceTheory "pair" [m1, m57] (by decide +kernel),
    construct sourceTheory "kdf" [m33, m58, m59] (by decide +kernel),
    construct sourceTheory "pair" [m26, m55] (by decide +kernel),
    construct sourceTheory "h" [m60] (by decide +kernel),
    construct sourceTheory "pair" [m1, m61] (by decide +kernel),
    construct sourceTheory "kdf" [m33, m62, m59] (by decide +kernel),
    observe sourceTheory m70,
    construct sourceTheory "snd" [m70] (by decide +kernel),
    publicName sourceTheory "empty",
    publicName sourceTheory "NCASE_Sigma3N",
    construct sourceTheory "aead_dec" [m63, m69, m45, m68] (by decide +kernel),
    construct sourceTheory "fst" [m67] (by decide +kernel),
    construct sourceTheory "fst" [m10] (by decide +kernel),
    construct sourceTheory "fst" [m8] (by decide +kernel),
    observe sourceTheory m71,
    construct sourceTheory "fst" [m71] (by decide +kernel),
    construct sourceTheory "snd" [m8] (by decide +kernel),
    construct sourceTheory "snd" [m7] (by decide +kernel),
    construct sourceTheory "snd" [m10] (by decide +kernel),
    construct sourceTheory "snd" [m67] (by decide +kernel),
    construct sourceTheory "aead_enc" [m72, m67, m45, m68] (by decide +kernel),
    construct sourceTheory "pair" [m59, m73] (by decide +kernel),
    send sourceTheory m74,
    -- R_Finish
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("fid", 1), ("rEphsK", 30), ("resId", 33)],
        messages := [("Msg1", m26), ("Msg2", m51), ("certSigI", m9), ("iEphpK", m13), ("iNid", m5), ("ipk", m1), ("pkI", m6), ("rNid", m5), ("rootPk", m3), ("s2k", m38), ("sig3", m66)] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Commit_R {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Commit_R" xs q) :
    (q = 76 ∧ xs = [cls m5.term, cls m5.term, cls m0.term, cls m13.term, cls m31.term, cls m84.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(76, [m5.term, m5.term, m0.term, m13.term, m31.term, m84.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Eq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Eq" xs q) :
    (q = 46 ∧ xs = [cls m85.term, cls m86.term]) ∨
    (q = 46 ∧ xs = [cls m87.term, cls m86.term]) ∨
    (q = 76 ∧ xs = [cls m85.term, cls m86.term]) ∨
    (q = 76 ∧ xs = [cls m88.term, cls m86.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(46, [m85.term, m86.term]), (46, [m87.term, m86.term]), (76, [m85.term, m86.term]), (76, [m88.term, m86.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))

private theorem possibilities_Leak_Eph {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Leak_Eph" xs q) :
    (q = 14 ∧ xs = [cls m13.term]) ∨
    (q = 15 ∧ xs = [cls m13.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(14, [m13.term]), (15, [m13.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_Leak_IPK {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Leak_IPK" xs q) :
    (q = 5 ∧ xs = [cls m0.term]) ∨
    (q = 9 ∧ xs = [cls m0.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(5, [m0.term]), (9, [m0.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_Running_I {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Running_I" xs q) :
    (q = 46 ∧ xs = [cls m5.term, cls m5.term, cls m0.term, cls m13.term, cls m31.term, cls m106.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(46, [m5.term, m5.term, m0.term, m13.term, m31.term, m106.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_UseOwn {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UseOwn" xs q) :
    (q = 13 ∧ xs = [cls m5.term]) ∨
    (q = 32 ∧ xs = [cls m5.term]) ∨
    (q = 46 ∧ xs = [cls m5.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(13, [m5.term]), (32, [m5.term]), (46, [m5.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

private theorem possibilities_UseValid {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UseValid" xs q) :
    (q = 46 ∧ xs = [cls m5.term, cls m5.term]) ∨
    (q = 76 ∧ xs = [cls m5.term, cls m5.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(46, [m5.term, m5.term]), (76, [m5.term, m5.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem law_Equality : Models sourceTheory.sig (actionsTrace witness) MatterCASE.Equality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Eq" [cls msg_x, cls msg_y] time_i) → (EqE sourceTheory.sig.equations msg_x msg_y)))))
  intro msg_x _ msg_y _ time_i
  rintro h0
  have rows_h0 := possibilities_Eq h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have verified1 : cls m88.term = cls m86.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m65.term else m4.term))
  have verified2 : cls m87.term = cls m86.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m40.term else m4.term))
  have verified3 : cls m85.term = cls m86.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m8.term else m2.term))
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_OnlyOnce : Models sourceTheory.sig (actionsTrace witness) MatterCASE.OnlyOnce.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyOnce" [cls msg_x] time_i) ∧ (observed "OnlyOnce" [cls msg_x] time_j)) → (time_i = time_j)))))
  intro msg_x _ time_i time_j
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_clock_after_expiry : Models sourceTheory.sig (actionsTrace witness) MatterCASE.clock_after_expiry.deep := by
  intro θ _
  change (∀ (msg_v : Message), InDomain sourceTheory.sig .msg msg_v → (∀ (msg_n : Message), InDomain sourceTheory.sig .msg msg_n → (∀ (time_k : Rat), ((observed "KnowsExpired" [cls msg_v, cls msg_n] time_k) → (∃ (time_e : Rat), ((observed "NOC_Expired" [cls msg_n] time_e) ∧ (time_e < time_k)))))))
  intro msg_v _ msg_n _ time_k
  rintro h0
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_check_with_own_clock : Models sourceTheory.sig (actionsTrace witness) MatterCASE.check_with_own_clock.deep := by
  intro θ _
  change (∀ (msg_v : Message), InDomain sourceTheory.sig .msg msg_v → (∀ (msg_n : Message), InDomain sourceTheory.sig .msg msg_n → (∀ (time_c : Rat), (∀ (time_k : Rat), (((observed "UseValid" [cls msg_v, cls msg_n] time_c) ∧ (observed "KnowsExpired" [cls msg_v, cls msg_n] time_k)) → (time_c < time_k))))))
  intro msg_v _ msg_n _ time_c time_k
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h1).elim

private theorem law_own_check_with_own_clock : Models sourceTheory.sig (actionsTrace witness) MatterCASE.own_check_with_own_clock.deep := by
  intro θ _
  change (∀ (msg_n : Message), InDomain sourceTheory.sig .msg msg_n → (∀ (time_u : Rat), (∀ (time_k : Rat), (((observed "UseOwn" [cls msg_n] time_u) ∧ (observed "KnowsExpired" [cls msg_n, cls msg_n] time_k)) → (time_u < time_k)))))
  intro msg_n _ time_u time_k
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h1).elim

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [MatterCASE.Equality.deep, MatterCASE.OnlyOnce.deep, MatterCASE.clock_after_expiry.deep, MatterCASE.check_with_own_clock.deep, MatterCASE.own_check_with_own_clock.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact law_Equality
  · exact law_OnlyOnce
  · exact law_clock_after_expiry
  · exact law_check_with_own_clock
  · exact law_own_check_with_own_clock

theorem proof : MatterCASE.attack_auth_R_I_IPK_iEph := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m5.term, m5.built, m5.term, m5.built, m0.term, m0.built, m13.term, m13.built, m31.term, m31.built, m111.term, m111.built, 76, 5, 14,
    ⟨(hasAction_sound (i := 75) (rep := rep) («as» := witness) (name := "Commit_R") (args := [m5.term, m5.term, m0.term, m13.term, m31.term, m111.term]) (by decide +kernel)), ⟨(by
      change (¬ (∃ (time_j : Rat), (observed "Running_I" [cls m5.term, cls m5.term, cls m0.term, cls m13.term, cls m31.term, cls m111.term] time_j)))
      rintro ⟨time_j, h0⟩
      have rows_h0 := possibilities_Running_I h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have apart0 : cls m106.term ≠ cls m111.term :=
        TamarinDyLean.cls_ne_of_freeApart sigOK (by decide +kernel) (by decide +kernel)
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(hasAction_sound (i := 4) (rep := rep) («as» := witness) (name := "Leak_IPK") (args := [m0.term]) (by decide +kernel)), ⟨(hasAction_sound (i := 13) (rep := rep) («as» := witness) (name := "Leak_Eph") (args := [m13.term]) (by decide +kernel)), ⟨(by
      change (¬ (∃ (msg_n : Message), InDomain sourceTheory.sig .msg msg_n ∧ (∃ (time_l : Rat), (observed "Leak_NOsK" [cls msg_n] time_l))))
      rintro ⟨msg_n, _, time_l, h0⟩
      exact (absent (steps := witness) (f := _) (by rfl) h0).elim), (by
      change (¬ (∃ (time_l : Rat), (observed "Leak_Eph" [cls m31.term] time_l)))
      rintro ⟨time_l, h0⟩
      have rows_h0 := possibilities_Leak_Eph h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have apart0 : cls m13.term ≠ cls m31.term :=
        powDistinct "g".toUTF8 17 30 (by decide)
      try simp only [← Msg.cls_eq_iff] at *
      grind)⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end MatterCASE.attack_auth_R_I_IPK_iEph
