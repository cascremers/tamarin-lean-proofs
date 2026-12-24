import TamarinDyLean.ProtocolProofs.GroundSingle
import External.matter_case.case.Variants.LKGT.Trace
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality

namespace MatterCASE.case_finished
open Tamarin.Semantics GroundExecution
open MatterCASE

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := MatterCASE.deep

private def m0 : Value sourceTheory.sig := .fresh 0
private def m1 : Value sourceTheory.sig := .fresh 14
private def m2 : Value sourceTheory.sig := .fresh 13
private def m3 : Value sourceTheory.sig := .fresh 2
private def m4 : Value sourceTheory.sig := .fresh 1
private def m5 : Value sourceTheory.sig := .app "pk" [m1] (by decide)
private def m6 : Value sourceTheory.sig := .app "pair" [m4, m5] (by decide)
private def m7 : Value sourceTheory.sig := .app "pair" [m2, m6] (by decide)
private def m8 : Value sourceTheory.sig := .app "sign" [m7, m0] (by decide)
private def m9 : Value sourceTheory.sig := .app "pair" [m7, m8] (by decide)
private def m10 : Value sourceTheory.sig := .fresh 7
private def m11 : Value sourceTheory.sig := .app "pk" [m0] (by decide)
private def m12 : Value sourceTheory.sig := .pub "Sigma1"
private def m13 : Value sourceTheory.sig := .fresh 20
private def m14 : Value sourceTheory.sig := .fresh 21
private def m15 : Value sourceTheory.sig := .app "pair" [m4, m10] (by decide)
private def m16 : Value sourceTheory.sig := .app "pair" [m11, m15] (by decide)
private def m17 : Value sourceTheory.sig := .app "pair" [m13, m16] (by decide)
private def m18 : Value sourceTheory.sig := .app "hmac" [m3, m17] (by decide)
private def m19 : Value sourceTheory.sig := .pub "g"
private def m20 : Value sourceTheory.sig := .fresh 19
private def m21 : Value sourceTheory.sig := .app "exp" [m19, m20] (by decide)
private def m22 : Value sourceTheory.sig := .pub "noResumption"
private def m23 : Value sourceTheory.sig := .app "pair" [m21, m22] (by decide)
private def m24 : Value sourceTheory.sig := .app "pair" [m18, m23] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m14, m24] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m13, m25] (by decide)
private def m27 : Value sourceTheory.sig := .app "pair" [m12, m26] (by decide)
private def m28 : Value sourceTheory.sig := .fresh 8
private def m29 : Value sourceTheory.sig := .app "pk" [m28] (by decide)
private def m30 : Value sourceTheory.sig := .app "pair" [m4, m29] (by decide)
private def m31 : Value sourceTheory.sig := .app "pair" [m10, m30] (by decide)
private def m32 : Value sourceTheory.sig := .app "sign" [m31, m0] (by decide)
private def m33 : Value sourceTheory.sig := .app "pair" [m31, m32] (by decide)
private def m34 : Value sourceTheory.sig := .pub "Sigma2"
private def m35 : Value sourceTheory.sig := .fresh 29
private def m36 : Value sourceTheory.sig := .fresh 30
private def m37 : Value sourceTheory.sig := .fresh 28
private def m38 : Value sourceTheory.sig := .app "exp" [m19, m37] (by decide)
private def m39 : Value sourceTheory.sig := .app "exp" [m21, m37] (by decide)
private def m40 : Value sourceTheory.sig := .app "h" [m27] (by decide)
private def m41 : Value sourceTheory.sig := .app "pair" [m38, m40] (by decide)
private def m42 : Value sourceTheory.sig := .app "pair" [m35, m41] (by decide)
private def m43 : Value sourceTheory.sig := .app "pair" [m3, m42] (by decide)
private def m44 : Value sourceTheory.sig := .app "kdf" [m39, m43, m34] (by decide)
private def m45 : Value sourceTheory.sig := .app "pair" [m38, m21] (by decide)
private def m46 : Value sourceTheory.sig := .app "pair" [m33, m45] (by decide)
private def m47 : Value sourceTheory.sig := .app "sign" [m46, m28] (by decide)
private def m48 : Value sourceTheory.sig := .fresh 31
private def m49 : Value sourceTheory.sig := .app "pair" [m47, m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "pair" [m33, m49] (by decide)
private def m51 : Value sourceTheory.sig := .pub "empty"
private def m52 : Value sourceTheory.sig := .pub "NCASE_Sigma2N"
private def m53 : Value sourceTheory.sig := .app "aead_enc" [m44, m50, m51, m52] (by decide)
private def m54 : Value sourceTheory.sig := .app "pair" [m38, m53] (by decide)
private def m55 : Value sourceTheory.sig := .app "pair" [m36, m54] (by decide)
private def m56 : Value sourceTheory.sig := .app "pair" [m35, m55] (by decide)
private def m57 : Value sourceTheory.sig := .app "pair" [m34, m56] (by decide)
private def m58 : Value sourceTheory.sig := .app "mult" [m20, m37] (by decide)
private def m59 : Value sourceTheory.sig := .app "exp" [m19, m58] (by decide)
private def m60 : Value sourceTheory.sig := .app "kdf" [m59, m43, m34] (by decide)
private def m61 : Value sourceTheory.sig := .app "aead_enc" [m60, m50, m51, m52] (by decide)
private def m62 : Value sourceTheory.sig := .app "pair" [m38, m61] (by decide)
private def m63 : Value sourceTheory.sig := .app "pair" [m36, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "pair" [m35, m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "pair" [m34, m64] (by decide)
private def m66 : Value sourceTheory.sig := .pub "Sigma3"
private def m67 : Value sourceTheory.sig := .app "exp" [m38, m20] (by decide)
private def m68 : Value sourceTheory.sig := .app "kdf" [m67, m43, m34] (by decide)
private def m69 : Value sourceTheory.sig := .app "aead_enc" [m68, m50, m51, m52] (by decide)
private def m70 : Value sourceTheory.sig := .app "pair" [m38, m69] (by decide)
private def m71 : Value sourceTheory.sig := .app "pair" [m36, m70] (by decide)
private def m72 : Value sourceTheory.sig := .app "pair" [m35, m71] (by decide)
private def m73 : Value sourceTheory.sig := .app "pair" [m34, m72] (by decide)
private def m74 : Value sourceTheory.sig := .app "pair" [m27, m73] (by decide)
private def m75 : Value sourceTheory.sig := .app "h" [m74] (by decide)
private def m76 : Value sourceTheory.sig := .app "pair" [m3, m75] (by decide)
private def m77 : Value sourceTheory.sig := .app "kdf" [m67, m76, m66] (by decide)
private def m78 : Value sourceTheory.sig := .app "pair" [m21, m38] (by decide)
private def m79 : Value sourceTheory.sig := .app "pair" [m9, m78] (by decide)
private def m80 : Value sourceTheory.sig := .app "sign" [m79, m1] (by decide)
private def m81 : Value sourceTheory.sig := .app "pair" [m9, m80] (by decide)
private def m82 : Value sourceTheory.sig := .pub "NCASE_Sigma3N"
private def m83 : Value sourceTheory.sig := .app "aead_enc" [m77, m81, m51, m82] (by decide)
private def m84 : Value sourceTheory.sig := .app "pair" [m66, m83] (by decide)
private def m85 : Value sourceTheory.sig := .app "pair" [m27, m65] (by decide)
private def m86 : Value sourceTheory.sig := .app "h" [m85] (by decide)
private def m87 : Value sourceTheory.sig := .app "pair" [m3, m86] (by decide)
private def m88 : Value sourceTheory.sig := .app "kdf" [m59, m87, m66] (by decide)
private def m89 : Value sourceTheory.sig := .app "aead_enc" [m88, m81, m51, m82] (by decide)
private def m90 : Value sourceTheory.sig := .app "pair" [m66, m89] (by decide)
private def m91 : Value sourceTheory.sig := .app "kdf" [m39, m87, m66] (by decide)
private def m92 : Value sourceTheory.sig := .app "aead_enc" [m91, m81, m51, m82] (by decide)
private def m93 : Value sourceTheory.sig := .app "pair" [m66, m92] (by decide)
private def m94 : Value sourceTheory.sig := .app "pair" [m65, m93] (by decide)
private def m95 : Value sourceTheory.sig := .app "pair" [m27, m94] (by decide)
private def m96 : Value sourceTheory.sig := .app "h" [m95] (by decide)
private def m97 : Value sourceTheory.sig := .app "pair" [m3, m96] (by decide)
private def m98 : Value sourceTheory.sig := .pub "SessionKeys"
private def m99 : Value sourceTheory.sig := .app "kdf" [m39, m97, m98] (by decide)
private def m100 : Value sourceTheory.sig := .app "verify" [m32, m31, m11] (by decide)
private def m101 : Value sourceTheory.sig := .app "true" [] (by decide)
private def m102 : Value sourceTheory.sig := .app "verify" [m47, m46, m29] (by decide)
private def m103 : Value sourceTheory.sig := .app "verify" [m8, m7, m11] (by decide)
private def m104 : Value sourceTheory.sig := .app "verify" [m80, m79, m5] (by decide)
private def m105 : Value sourceTheory.sig := .app "pair" [m73, m84] (by decide)
private def m106 : Value sourceTheory.sig := .app "pair" [m27, m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "h" [m106] (by decide)
private def m108 : Value sourceTheory.sig := .app "pair" [m3, m107] (by decide)
private def m109 : Value sourceTheory.sig := .app "kdf" [m67, m108, m98] (by decide)
private def m110 : Value sourceTheory.sig := .app "pair" [m65, m90] (by decide)
private def m111 : Value sourceTheory.sig := .app "pair" [m27, m110] (by decide)
private def m112 : Value sourceTheory.sig := .app "h" [m111] (by decide)
private def m113 : Value sourceTheory.sig := .app "pair" [m3, m112] (by decide)
private def m114 : Value sourceTheory.sig := .app "kdf" [m59, m113, m98] (by decide)

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.powers (GroundAC.extend (RootReducer.pairing (by decide +kernel) (by decide +kernel))
    "mult" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered) (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    fresh sourceTheory 1,
    fresh sourceTheory 2,
    -- Fabric_Setup
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("fid", 1), ("ipk", 2), ("rootSk", 0)] },
    fresh sourceTheory 7,
    fresh sourceTheory 8,
    -- Node_Commission
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("NOsK", 8), ("fid", 1), ("nid", 7)],
        messages := [("rootSk", m0)] },
    fresh sourceTheory 13,
    fresh sourceTheory 14,
    -- Node_Commission
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("NOsK", 14), ("fid", 1), ("nid", 13)],
        messages := [("rootSk", m0)] },
    fresh sourceTheory 19,
    fresh sourceTheory 20,
    fresh sourceTheory 21,
    -- I_Sigma1
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("fid", 1), ("iEphsK", 19), ("iRand", 20), ("iSid", 21)],
        messages := [("iNOsK", m1), ("iNid", m2), ("ipk", m3), ("nocI", m9), ("rNid", m10), ("rootPk", m11)] },
    observe sourceTheory m27,
    send sourceTheory m27,
    fresh sourceTheory 28,
    fresh sourceTheory 29,
    fresh sourceTheory 30,
    fresh sourceTheory 31,
    -- R_Sigma2
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("fid", 1), ("rEphsK", 28), ("rRand", 29), ("rSid", 30), ("resId", 31)],
        messages := [("iEphpK", m21), ("iRand", m13), ("iSid", m14), ("ipk", m3), ("nocR", m33), ("rNOsK", m28), ("rNid", m10), ("rootPk", m11)] },
    observe sourceTheory m57,
    send sourceTheory m65,
    -- I_Sigma3
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("fid", 1), ("iEphsK", 19)],
        messages := [("Msg1", m27), ("certSigR", m32), ("iNOsK", m1), ("iNid", m2), ("ipk", m3), ("nocI", m9), ("pkR", m29), ("rEphpK", m38), ("rNid", m10), ("rRand", m35), ("rSid", m36), ("resId", m48), ("rootPk", m11), ("sig2", m47)] },
    observe sourceTheory m84,
    send sourceTheory m90,
    -- R_Finish
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("fid", 1), ("rEphsK", 28), ("resId", 31)],
        messages := [("Msg1", m27), ("Msg2", m65), ("certSigI", m8), ("iEphpK", m21), ("iNid", m2), ("ipk", m3), ("pkI", m5), ("rNid", m10), ("rootPk", m11), ("s2k", m60), ("sig3", m80)] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Commit_R {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Commit_R" xs q) :
    (q = 27 ∧ xs = [cls m10.term, cls m2.term, cls m4.term, cls m21.term, cls m38.term, cls m99.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(27, [m10.term, m2.term, m4.term, m21.term, m38.term, m99.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Eq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Eq" xs q) :
    (q = 24 ∧ xs = [cls m100.term, cls m101.term]) ∨
    (q = 24 ∧ xs = [cls m102.term, cls m101.term]) ∨
    (q = 27 ∧ xs = [cls m103.term, cls m101.term]) ∨
    (q = 27 ∧ xs = [cls m104.term, cls m101.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(24, [m100.term, m101.term]), (24, [m102.term, m101.term]), (27, [m103.term, m101.term]), (27, [m104.term, m101.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))

private theorem possibilities_Running_I {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Running_I" xs q) :
    (q = 24 ∧ xs = [cls m2.term, cls m10.term, cls m4.term, cls m21.term, cls m38.term, cls m109.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(24, [m2.term, m10.term, m4.term, m21.term, m38.term, m109.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_UseOwn {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UseOwn" xs q) :
    (q = 14 ∧ xs = [cls m2.term]) ∨
    (q = 21 ∧ xs = [cls m10.term]) ∨
    (q = 24 ∧ xs = [cls m2.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(14, [m2.term]), (21, [m10.term]), (24, [m2.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

private theorem possibilities_UseValid {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UseValid" xs q) :
    (q = 24 ∧ xs = [cls m2.term, cls m10.term]) ∨
    (q = 27 ∧ xs = [cls m10.term, cls m2.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(24, [m2.term, m10.term]), (27, [m10.term, m2.term])] at hr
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
  have verified1 : cls m102.term = cls m101.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m46.term else m28.term))
  have verified2 : cls m104.term = cls m101.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m79.term else m1.term))
  have verified3 : cls m100.term = cls m101.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m31.term else m0.term))
  have verified4 : cls m103.term = cls m101.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m7.term else m0.term))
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

theorem proof : MatterCASE.case_finished := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m10.term, m10.built, m2.term, m2.built, m4.term, m4.built, m21.term, m21.built, m38.term, m38.built, m114.term, m114.built, 27, 24,
    ⟨(hasAction_sound (i := 26) (rep := rep) («as» := witness) (name := "Commit_R") (args := [m10.term, m2.term, m4.term, m21.term, m38.term, m114.term]) (by decide +kernel)), ⟨(hasAction_sound (i := 23) (rep := rep) («as» := witness) (name := "Running_I") (args := [m2.term, m10.term, m4.term, m21.term, m38.term, m114.term]) (by decide +kernel)), ⟨(by decide : (24 : Rat) < 27), ⟨(by rintro ⟨_, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), (by rintro ⟨_, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred)⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end MatterCASE.case_finished
