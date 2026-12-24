import TamarinDyLean.ProtocolProofs.GroundSingle
import External.matter_case.case.Variants.LKGT.Trace
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace MatterCASE.attack_sk_R_IPK_peerNOsK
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
private def m4 : Value sourceTheory.sig := .fresh 18
private def m5 : Value sourceTheory.sig := .fresh 17
private def m6 : Value sourceTheory.sig := .app "pk" [m4] (by decide)
private def m7 : Value sourceTheory.sig := .app "pair" [m0, m6] (by decide)
private def m8 : Value sourceTheory.sig := .app "pair" [m5, m7] (by decide)
private def m9 : Value sourceTheory.sig := .app "sign" [m8, m2] (by decide)
private def m10 : Value sourceTheory.sig := .app "pair" [m8, m9] (by decide)
private def m11 : Value sourceTheory.sig := .fresh 9
private def m12 : Value sourceTheory.sig := .pub "Sigma1"
private def m13 : Value sourceTheory.sig := .fresh 28
private def m14 : Value sourceTheory.sig := .fresh 29
private def m15 : Value sourceTheory.sig := .app "pair" [m0, m11] (by decide)
private def m16 : Value sourceTheory.sig := .app "pair" [m3, m15] (by decide)
private def m17 : Value sourceTheory.sig := .app "pair" [m13, m16] (by decide)
private def m18 : Value sourceTheory.sig := .app "hmac" [m1, m17] (by decide)
private def m19 : Value sourceTheory.sig := .pub "g"
private def m20 : Value sourceTheory.sig := .fresh 27
private def m21 : Value sourceTheory.sig := .app "exp" [m19, m20] (by decide)
private def m22 : Value sourceTheory.sig := .pub "noResumption"
private def m23 : Value sourceTheory.sig := .app "pair" [m21, m22] (by decide)
private def m24 : Value sourceTheory.sig := .app "pair" [m18, m23] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m14, m24] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m13, m25] (by decide)
private def m27 : Value sourceTheory.sig := .app "pair" [m12, m26] (by decide)
private def m28 : Value sourceTheory.sig := .app "pair" [m19, m22] (by decide)
private def m29 : Value sourceTheory.sig := .pub "?iSid"
private def m30 : Value sourceTheory.sig := .app "pair" [m18, m28] (by decide)
private def m31 : Value sourceTheory.sig := .app "pair" [m29, m30] (by decide)
private def m32 : Value sourceTheory.sig := .app "pair" [m13, m31] (by decide)
private def m33 : Value sourceTheory.sig := .app "pair" [m12, m32] (by decide)
private def m34 : Value sourceTheory.sig := .fresh 10
private def m35 : Value sourceTheory.sig := .app "pk" [m34] (by decide)
private def m36 : Value sourceTheory.sig := .app "pair" [m0, m35] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m11, m36] (by decide)
private def m38 : Value sourceTheory.sig := .app "sign" [m37, m2] (by decide)
private def m39 : Value sourceTheory.sig := .app "pair" [m37, m38] (by decide)
private def m40 : Value sourceTheory.sig := .pub "Sigma2"
private def m41 : Value sourceTheory.sig := .fresh 37
private def m42 : Value sourceTheory.sig := .fresh 38
private def m43 : Value sourceTheory.sig := .fresh 36
private def m44 : Value sourceTheory.sig := .app "exp" [m19, m43] (by decide)
private def m45 : Value sourceTheory.sig := .app "h" [m33] (by decide)
private def m46 : Value sourceTheory.sig := .app "pair" [m44, m45] (by decide)
private def m47 : Value sourceTheory.sig := .app "pair" [m41, m46] (by decide)
private def m48 : Value sourceTheory.sig := .app "pair" [m1, m47] (by decide)
private def m49 : Value sourceTheory.sig := .app "kdf" [m44, m48, m40] (by decide)
private def m50 : Value sourceTheory.sig := .app "pair" [m44, m19] (by decide)
private def m51 : Value sourceTheory.sig := .app "pair" [m39, m50] (by decide)
private def m52 : Value sourceTheory.sig := .app "sign" [m51, m34] (by decide)
private def m53 : Value sourceTheory.sig := .fresh 39
private def m54 : Value sourceTheory.sig := .app "pair" [m52, m53] (by decide)
private def m55 : Value sourceTheory.sig := .app "pair" [m39, m54] (by decide)
private def m56 : Value sourceTheory.sig := .pub "empty"
private def m57 : Value sourceTheory.sig := .pub "NCASE_Sigma2N"
private def m58 : Value sourceTheory.sig := .app "aead_enc" [m49, m55, m56, m57] (by decide)
private def m59 : Value sourceTheory.sig := .app "pair" [m44, m58] (by decide)
private def m60 : Value sourceTheory.sig := .app "pair" [m42, m59] (by decide)
private def m61 : Value sourceTheory.sig := .app "pair" [m41, m60] (by decide)
private def m62 : Value sourceTheory.sig := .app "pair" [m40, m61] (by decide)
private def m63 : Value sourceTheory.sig := .app "pair" [m33, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "h" [m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "pair" [m1, m64] (by decide)
private def m66 : Value sourceTheory.sig := .pub "Sigma3"
private def m67 : Value sourceTheory.sig := .app "pair" [m0, m3] (by decide)
private def m68 : Value sourceTheory.sig := .app "pair" [m19, m44] (by decide)
private def m69 : Value sourceTheory.sig := .app "pair" [m10, m68] (by decide)
private def m70 : Value sourceTheory.sig := .app "sign" [m69, m4] (by decide)
private def m71 : Value sourceTheory.sig := .app "kdf" [m44, m65, m66] (by decide)
private def m72 : Value sourceTheory.sig := .app "pair" [m10, m70] (by decide)
private def m73 : Value sourceTheory.sig := .pub "NCASE_Sigma3N"
private def m74 : Value sourceTheory.sig := .app "aead_enc" [m71, m72, m56, m73] (by decide)
private def m75 : Value sourceTheory.sig := .app "pair" [m66, m74] (by decide)
private def m76 : Value sourceTheory.sig := .app "pair" [m62, m75] (by decide)
private def m77 : Value sourceTheory.sig := .app "pair" [m33, m76] (by decide)
private def m78 : Value sourceTheory.sig := .app "h" [m77] (by decide)
private def m79 : Value sourceTheory.sig := .app "pair" [m1, m78] (by decide)
private def m80 : Value sourceTheory.sig := .pub "SessionKeys"
private def m81 : Value sourceTheory.sig := .app "kdf" [m44, m79, m80] (by decide)
private def m82 : Value sourceTheory.sig := .app "verify" [m9, m8, m3] (by decide)
private def m83 : Value sourceTheory.sig := .app "true" [] (by decide)
private def m84 : Value sourceTheory.sig := .app "verify" [m70, m69, m6] (by decide)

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
    -- Node_Commission
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("NOsK", 18), ("fid", 1), ("nid", 17)],
        messages := [("rootSk", m2)] },
    -- NOsK_Leak
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        messages := [("NOsK", m4), ("fid", m0), ("nid", m5), ("noc", m10)] },
    -- NOsK_Leak
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        messages := [("NOsK", m4), ("fid", m0), ("nid", m5), ("noc", m10)] },
    fresh sourceTheory 27,
    fresh sourceTheory 28,
    fresh sourceTheory 29,
    -- I_Sigma1
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("fid", 1), ("iEphsK", 27), ("iRand", 28), ("iSid", 29)],
        messages := [("iNOsK", m4), ("iNid", m5), ("ipk", m1), ("nocI", m10), ("rNid", m11), ("rootPk", m3)] },
    publicName sourceTheory "Sigma1",
    observe sourceTheory m27,
    construct sourceTheory "snd" [m27] (by decide +kernel),
    construct sourceTheory "fst" [m26] (by decide +kernel),
    publicName sourceTheory "?iSid",
    construct sourceTheory "snd" [m26] (by decide +kernel),
    construct sourceTheory "snd" [m25] (by decide +kernel),
    construct sourceTheory "fst" [m24] (by decide +kernel),
    publicName sourceTheory "g",
    publicName sourceTheory "noResumption",
    construct sourceTheory "pair" [m19, m22] (by decide +kernel),
    construct sourceTheory "pair" [m18, m28] (by decide +kernel),
    construct sourceTheory "pair" [m29, m30] (by decide +kernel),
    construct sourceTheory "pair" [m13, m31] (by decide +kernel),
    construct sourceTheory "pair" [m12, m32] (by decide +kernel),
    send sourceTheory m33,
    fresh sourceTheory 36,
    fresh sourceTheory 37,
    fresh sourceTheory 38,
    fresh sourceTheory 39,
    -- R_Sigma2
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("fid", 1), ("rEphsK", 36), ("rRand", 37), ("rSid", 38), ("resId", 39)],
        messages := [("iEphpK", m19), ("iRand", m13), ("iSid", m29), ("ipk", m1), ("nocR", m39), ("rNOsK", m34), ("rNid", m11), ("rootPk", m3)] },
    publicName sourceTheory "Sigma3",
    observe sourceTheory m62,
    construct sourceTheory "snd" [m62] (by decide +kernel),
    construct sourceTheory "snd" [m61] (by decide +kernel),
    construct sourceTheory "snd" [m60] (by decide +kernel),
    construct sourceTheory "fst" [m59] (by decide +kernel),
    observe sourceTheory m1,
    construct sourceTheory "pair" [m33, m62] (by decide +kernel),
    construct sourceTheory "h" [m63] (by decide +kernel),
    construct sourceTheory "pair" [m1, m64] (by decide +kernel),
    construct sourceTheory "kdf" [m44, m65, m66] (by decide +kernel),
    observe sourceTheory m10,
    construct sourceTheory "fst" [m10] (by decide +kernel),
    construct sourceTheory "fst" [m8] (by decide +kernel),
    observe sourceTheory m67,
    construct sourceTheory "fst" [m67] (by decide +kernel),
    construct sourceTheory "snd" [m8] (by decide +kernel),
    construct sourceTheory "snd" [m7] (by decide +kernel),
    construct sourceTheory "snd" [m10] (by decide +kernel),
    construct sourceTheory "pair" [m19, m44] (by decide +kernel),
    construct sourceTheory "pair" [m10, m68] (by decide +kernel),
    observe sourceTheory m4,
    construct sourceTheory "sign" [m69, m4] (by decide +kernel),
    construct sourceTheory "pair" [m10, m70] (by decide +kernel),
    publicName sourceTheory "empty",
    publicName sourceTheory "NCASE_Sigma3N",
    construct sourceTheory "aead_enc" [m71, m72, m56, m73] (by decide +kernel),
    construct sourceTheory "pair" [m66, m74] (by decide +kernel),
    send sourceTheory m75,
    -- R_Finish
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("fid", 1), ("rEphsK", 36), ("resId", 39)],
        messages := [("Msg1", m33), ("Msg2", m62), ("certSigI", m9), ("iEphpK", m19), ("iNid", m5), ("ipk", m1), ("pkI", m6), ("rNid", m11), ("rootPk", m3), ("s2k", m49), ("sig3", m70)] },
    construct sourceTheory "pair" [m62, m75] (by decide +kernel),
    construct sourceTheory "pair" [m33, m76] (by decide +kernel),
    construct sourceTheory "h" [m77] (by decide +kernel),
    construct sourceTheory "pair" [m1, m78] (by decide +kernel),
    publicName sourceTheory "SessionKeys",
    construct sourceTheory "kdf" [m44, m79, m80] (by decide +kernel),
    send sourceTheory m81 ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Eq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Eq" xs q) :
    (q = 69 ∧ xs = [cls m82.term, cls m83.term]) ∨
    (q = 69 ∧ xs = [cls m84.term, cls m83.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(69, [m82.term, m83.term]), (69, [m84.term, m83.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_K {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "K" xs q) :
    (q = 34 ∧ xs = [cls m33.term]) ∨
    (q = 68 ∧ xs = [cls m75.term]) ∨
    (q = 76 ∧ xs = [cls m81.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(34, [m33.term]), (68, [m75.term]), (76, [m81.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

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

private theorem possibilities_Leak_NOsK {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Leak_NOsK" xs q) :
    (q = 13 ∧ xs = [cls m5.term]) ∨
    (q = 14 ∧ xs = [cls m5.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(13, [m5.term]), (14, [m5.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_SK_R {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "SK_R" xs q) :
    (q = 69 ∧ xs = [cls m11.term, cls m5.term, cls m0.term, cls m19.term, cls m44.term, cls m81.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(69, [m11.term, m5.term, m0.term, m19.term, m44.term, m81.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_UseOwn {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UseOwn" xs q) :
    (q = 18 ∧ xs = [cls m5.term]) ∨
    (q = 39 ∧ xs = [cls m11.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(18, [m5.term]), (39, [m11.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_UseValid {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UseValid" xs q) :
    (q = 69 ∧ xs = [cls m11.term, cls m5.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(69, [m11.term, m5.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem law_Equality : Models sourceTheory.sig (actionsTrace witness) MatterCASE.Equality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Eq" [cls msg_x, cls msg_y] time_i) → (EqE sourceTheory.sig.equations msg_x msg_y)))))
  intro msg_x _ msg_y _ time_i
  rintro h0
  have rows_h0 := possibilities_Eq h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have verified1 : cls m84.term = cls m83.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m69.term else m4.term))
  have verified2 : cls m82.term = cls m83.term :=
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

theorem proof : MatterCASE.attack_sk_R_IPK_peerNOsK := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m11.term, m11.built, m5.term, m5.built, m0.term, m0.built, m19.term, m19.built, m44.term, m44.built, m81.term, m81.built, 69, 76, 5, 13,
    ⟨(hasAction_sound (i := 68) (rep := rep) («as» := witness) (name := "SK_R") (args := [m11.term, m5.term, m0.term, m19.term, m44.term, m81.term]) (by decide +kernel)), ⟨(hasAction_sound (i := 75) (rep := rep) («as» := witness) (name := "K") (args := [m81.term]) (by decide +kernel)), ⟨(hasAction_sound (i := 4) (rep := rep) («as» := witness) (name := "Leak_IPK") (args := [m0.term]) (by decide +kernel)), ⟨(hasAction_sound (i := 12) (rep := rep) («as» := witness) (name := "Leak_NOsK") (args := [m5.term]) (by decide +kernel)), ⟨(by decide : (13 : Rat) < 69), ⟨(by
      change (¬ (∃ (time_m : Rat), (observed "Leak_NOsK" [cls m11.term] time_m)))
      rintro ⟨time_m, h0⟩
      have rows_h0 := possibilities_Leak_NOsK h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have apart0 : cls m11.term ≠ cls m5.term :=
        distinctFreeMessages m11.term m5.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      try simp only [← Msg.cls_eq_iff] at *
      grind), (by
      change (¬ (∃ (msg_p : Message), InDomain sourceTheory.sig .msg msg_p ∧ (∃ (time_m : Rat), (observed "Leak_Eph" [cls msg_p] time_m))))
      rintro ⟨msg_p, _, time_m, h0⟩
      exact (absent (steps := witness) (f := _) (by rfl) h0).elim)⟩⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end MatterCASE.attack_sk_R_IPK_peerNOsK
