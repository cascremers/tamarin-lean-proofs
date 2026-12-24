import TamarinDyLean.ProtocolProofs.GroundSingle
import External.matter_case.case.Variants.LKGT.Trace
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace MatterCASE.attack_expired_key_sk_I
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
private def m11 : Value sourceTheory.sig := .fresh 10
private def m12 : Value sourceTheory.sig := .fresh 9
private def m13 : Value sourceTheory.sig := .app "pk" [m11] (by decide)
private def m14 : Value sourceTheory.sig := .app "pair" [m0, m13] (by decide)
private def m15 : Value sourceTheory.sig := .app "pair" [m12, m14] (by decide)
private def m16 : Value sourceTheory.sig := .app "sign" [m15, m2] (by decide)
private def m17 : Value sourceTheory.sig := .app "pair" [m15, m16] (by decide)
private def m18 : Value sourceTheory.sig := .pub "Sigma1"
private def m19 : Value sourceTheory.sig := .fresh 27
private def m20 : Value sourceTheory.sig := .fresh 28
private def m21 : Value sourceTheory.sig := .app "pair" [m0, m5] (by decide)
private def m22 : Value sourceTheory.sig := .app "pair" [m3, m21] (by decide)
private def m23 : Value sourceTheory.sig := .app "pair" [m19, m22] (by decide)
private def m24 : Value sourceTheory.sig := .app "hmac" [m1, m23] (by decide)
private def m25 : Value sourceTheory.sig := .pub "g"
private def m26 : Value sourceTheory.sig := .fresh 26
private def m27 : Value sourceTheory.sig := .app "exp" [m25, m26] (by decide)
private def m28 : Value sourceTheory.sig := .pub "noResumption"
private def m29 : Value sourceTheory.sig := .app "pair" [m27, m28] (by decide)
private def m30 : Value sourceTheory.sig := .app "pair" [m24, m29] (by decide)
private def m31 : Value sourceTheory.sig := .app "pair" [m20, m30] (by decide)
private def m32 : Value sourceTheory.sig := .app "pair" [m19, m31] (by decide)
private def m33 : Value sourceTheory.sig := .app "pair" [m18, m32] (by decide)
private def m34 : Value sourceTheory.sig := .app "h" [m33] (by decide)
private def m35 : Value sourceTheory.sig := .pub "?rRand"
private def m36 : Value sourceTheory.sig := .app "pair" [m25, m34] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m35, m36] (by decide)
private def m38 : Value sourceTheory.sig := .app "pair" [m1, m37] (by decide)
private def m39 : Value sourceTheory.sig := .pub "Sigma2"
private def m40 : Value sourceTheory.sig := .app "pair" [m0, m3] (by decide)
private def m41 : Value sourceTheory.sig := .app "pair" [m25, m27] (by decide)
private def m42 : Value sourceTheory.sig := .app "pair" [m10, m41] (by decide)
private def m43 : Value sourceTheory.sig := .app "sign" [m42, m4] (by decide)
private def m44 : Value sourceTheory.sig := .pub "?resId"
private def m45 : Value sourceTheory.sig := .app "pair" [m43, m44] (by decide)
private def m46 : Value sourceTheory.sig := .app "kdf" [m27, m38, m39] (by decide)
private def m47 : Value sourceTheory.sig := .app "pair" [m10, m45] (by decide)
private def m48 : Value sourceTheory.sig := .pub "empty"
private def m49 : Value sourceTheory.sig := .pub "NCASE_Sigma2N"
private def m50 : Value sourceTheory.sig := .app "aead_enc" [m46, m47, m48, m49] (by decide)
private def m51 : Value sourceTheory.sig := .pub "?rSid"
private def m52 : Value sourceTheory.sig := .app "pair" [m25, m50] (by decide)
private def m53 : Value sourceTheory.sig := .app "pair" [m51, m52] (by decide)
private def m54 : Value sourceTheory.sig := .app "pair" [m35, m53] (by decide)
private def m55 : Value sourceTheory.sig := .app "pair" [m39, m54] (by decide)
private def m56 : Value sourceTheory.sig := .pub "Sigma3"
private def m57 : Value sourceTheory.sig := .app "pair" [m33, m55] (by decide)
private def m58 : Value sourceTheory.sig := .app "h" [m57] (by decide)
private def m59 : Value sourceTheory.sig := .app "pair" [m1, m58] (by decide)
private def m60 : Value sourceTheory.sig := .app "kdf" [m27, m59, m56] (by decide)
private def m61 : Value sourceTheory.sig := .app "pair" [m27, m25] (by decide)
private def m62 : Value sourceTheory.sig := .app "pair" [m17, m61] (by decide)
private def m63 : Value sourceTheory.sig := .app "sign" [m62, m11] (by decide)
private def m64 : Value sourceTheory.sig := .app "pair" [m17, m63] (by decide)
private def m65 : Value sourceTheory.sig := .pub "NCASE_Sigma3N"
private def m66 : Value sourceTheory.sig := .app "aead_enc" [m60, m64, m48, m65] (by decide)
private def m67 : Value sourceTheory.sig := .app "pair" [m56, m66] (by decide)
private def m68 : Value sourceTheory.sig := .app "pair" [m55, m67] (by decide)
private def m69 : Value sourceTheory.sig := .app "pair" [m33, m68] (by decide)
private def m70 : Value sourceTheory.sig := .app "h" [m69] (by decide)
private def m71 : Value sourceTheory.sig := .app "pair" [m1, m70] (by decide)
private def m72 : Value sourceTheory.sig := .pub "SessionKeys"
private def m73 : Value sourceTheory.sig := .app "kdf" [m27, m71, m72] (by decide)
private def m74 : Value sourceTheory.sig := .app "verify" [m9, m8, m3] (by decide)
private def m75 : Value sourceTheory.sig := .app "true" [] (by decide)
private def m76 : Value sourceTheory.sig := .app "verify" [m43, m42, m6] (by decide)
private def m77 : Value sourceTheory.sig := .pub "expire"
private def m78 : Value sourceTheory.sig := .app "pair" [m77, m5] (by decide)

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
    -- Expire_NOC
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        messages := [("NOsK", m4), ("fid", m0), ("nid", m5), ("noc", m10)] },
    -- NOsK_Leak
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        messages := [("NOsK", m4), ("fid", m0), ("nid", m5), ("noc", m10)] },
    fresh sourceTheory 26,
    fresh sourceTheory 27,
    fresh sourceTheory 28,
    -- I_Sigma1
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("fid", 1), ("iEphsK", 26), ("iRand", 27), ("iSid", 28)],
        messages := [("iNOsK", m11), ("iNid", m12), ("ipk", m1), ("nocI", m17), ("rNid", m5), ("rootPk", m3)] },
    -- NOsK_Leak
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        messages := [("NOsK", m4), ("fid", m0), ("nid", m5), ("noc", m10)] },
    publicName sourceTheory "Sigma2",
    publicName sourceTheory "?rRand",
    publicName sourceTheory "?rSid",
    publicName sourceTheory "g",
    observe sourceTheory m33,
    construct sourceTheory "snd" [m33] (by decide +kernel),
    construct sourceTheory "snd" [m32] (by decide +kernel),
    construct sourceTheory "snd" [m31] (by decide +kernel),
    construct sourceTheory "snd" [m30] (by decide +kernel),
    construct sourceTheory "fst" [m29] (by decide +kernel),
    observe sourceTheory m1,
    construct sourceTheory "h" [m33] (by decide +kernel),
    construct sourceTheory "pair" [m25, m34] (by decide +kernel),
    construct sourceTheory "pair" [m35, m36] (by decide +kernel),
    construct sourceTheory "pair" [m1, m37] (by decide +kernel),
    construct sourceTheory "kdf" [m27, m38, m39] (by decide +kernel),
    observe sourceTheory m10,
    construct sourceTheory "fst" [m10] (by decide +kernel),
    construct sourceTheory "fst" [m8] (by decide +kernel),
    observe sourceTheory m40,
    construct sourceTheory "fst" [m40] (by decide +kernel),
    construct sourceTheory "snd" [m8] (by decide +kernel),
    construct sourceTheory "snd" [m7] (by decide +kernel),
    construct sourceTheory "snd" [m10] (by decide +kernel),
    construct sourceTheory "pair" [m25, m27] (by decide +kernel),
    construct sourceTheory "pair" [m10, m41] (by decide +kernel),
    observe sourceTheory m4,
    construct sourceTheory "sign" [m42, m4] (by decide +kernel),
    publicName sourceTheory "?resId",
    construct sourceTheory "pair" [m43, m44] (by decide +kernel),
    construct sourceTheory "pair" [m10, m45] (by decide +kernel),
    publicName sourceTheory "empty",
    publicName sourceTheory "NCASE_Sigma2N",
    construct sourceTheory "aead_enc" [m46, m47, m48, m49] (by decide +kernel),
    construct sourceTheory "pair" [m25, m50] (by decide +kernel),
    construct sourceTheory "pair" [m51, m52] (by decide +kernel),
    construct sourceTheory "pair" [m35, m53] (by decide +kernel),
    construct sourceTheory "pair" [m39, m54] (by decide +kernel),
    send sourceTheory m55,
    -- I_Sigma3
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("fid", 1), ("iEphsK", 26)],
        messages := [("Msg1", m33), ("certSigR", m9), ("iNOsK", m11), ("iNid", m12), ("ipk", m1), ("nocI", m17), ("pkR", m6), ("rEphpK", m25), ("rNid", m5), ("rRand", m35), ("rSid", m51), ("resId", m44), ("rootPk", m3), ("sig2", m43)] },
    publicName sourceTheory "Sigma3",
    observe sourceTheory m67,
    construct sourceTheory "snd" [m67] (by decide +kernel),
    construct sourceTheory "pair" [m55, m67] (by decide +kernel),
    construct sourceTheory "pair" [m33, m68] (by decide +kernel),
    construct sourceTheory "h" [m69] (by decide +kernel),
    construct sourceTheory "pair" [m1, m70] (by decide +kernel),
    publicName sourceTheory "SessionKeys",
    construct sourceTheory "kdf" [m27, m71, m72] (by decide +kernel),
    send sourceTheory m73 ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Eq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Eq" xs q) :
    (q = 59 ∧ xs = [cls m74.term, cls m75.term]) ∨
    (q = 59 ∧ xs = [cls m76.term, cls m75.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(59, [m74.term, m75.term]), (59, [m76.term, m75.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_K {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "K" xs q) :
    (q = 58 ∧ xs = [cls m55.term]) ∨
    (q = 69 ∧ xs = [cls m73.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(58, [m55.term]), (69, [m73.term])] at hr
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

private theorem possibilities_Leak_NOsK {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Leak_NOsK" xs q) :
    (q = 14 ∧ xs = [cls m5.term]) ∨
    (q = 19 ∧ xs = [cls m5.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(14, [m5.term]), (19, [m5.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_NOC_Expired {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "NOC_Expired" xs q) :
    (q = 13 ∧ xs = [cls m5.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(13, [m5.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_OnlyOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyOnce" xs q) :
    (q = 13 ∧ xs = [cls m78.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(13, [m78.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_SK_I {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "SK_I" xs q) :
    (q = 59 ∧ xs = [cls m12.term, cls m5.term, cls m0.term, cls m27.term, cls m25.term, cls m73.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(59, [m12.term, m5.term, m0.term, m27.term, m25.term, m73.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_UseOwn {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UseOwn" xs q) :
    (q = 18 ∧ xs = [cls m12.term]) ∨
    (q = 59 ∧ xs = [cls m12.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(18, [m12.term]), (59, [m12.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_UseValid {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UseValid" xs q) :
    (q = 59 ∧ xs = [cls m12.term, cls m5.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(59, [m12.term, m5.term])] at hr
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
  have verified1 : cls m76.term = cls m75.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m42.term else m4.term))
  have verified2 : cls m74.term = cls m75.term :=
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
  have rows_h0 := possibilities_OnlyOnce h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_OnlyOnce h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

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

theorem proof : MatterCASE.attack_expired_key_sk_I := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m12.term, m12.built, m5.term, m5.built, m0.term, m0.built, m27.term, m27.built, m25.term, m25.built, m73.term, m73.built, 59, 69, 13, 14, 5,
    ⟨(hasAction_sound (i := 58) (rep := rep) («as» := witness) (name := "SK_I") (args := [m12.term, m5.term, m0.term, m27.term, m25.term, m73.term]) (by decide +kernel)), ⟨(hasAction_sound (i := 68) (rep := rep) («as» := witness) (name := "K") (args := [m73.term]) (by decide +kernel)), ⟨(hasAction_sound (i := 12) (rep := rep) («as» := witness) (name := "NOC_Expired") (args := [m5.term]) (by decide +kernel)), ⟨(hasAction_sound (i := 13) (rep := rep) («as» := witness) (name := "Leak_NOsK") (args := [m5.term]) (by decide +kernel)), ⟨(by decide : (13 : Rat) < 14), ⟨(by decide : (14 : Rat) < 59), ⟨(by
      change (¬ (∃ (time_k2 : Rat), ((observed "Leak_NOsK" [cls m5.term] time_k2) ∧ (time_k2 < 13))))
      rintro ⟨time_k2, ⟨h0, h1⟩⟩
      have rows_h0 := possibilities_Leak_NOsK h0
      simp only [List.cons.injEq, and_true] at rows_h0
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(hasAction_sound (i := 4) (rep := rep) («as» := witness) (name := "Leak_IPK") (args := [m0.term]) (by decide +kernel)), ⟨(by
      change (¬ (∃ (time_l : Rat), (observed "Leak_NOsK" [cls m12.term] time_l)))
      rintro ⟨time_l, h0⟩
      have rows_h0 := possibilities_Leak_NOsK h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have apart0 : cls m5.term ≠ cls m12.term :=
        distinctFreeMessages m5.term m12.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(by
      change (¬ (∃ (msg_p : Message), InDomain sourceTheory.sig .msg msg_p ∧ (∃ (time_l : Rat), (observed "Leak_Eph" [cls msg_p] time_l))))
      rintro ⟨msg_p, _, time_l, h0⟩
      exact (absent (steps := witness) (f := _) (by rfl) h0).elim), (by
      change (¬ (∃ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a ∧ (∃ (msg_b : Message), InDomain sourceTheory.sig .msg msg_b ∧ (∃ (msg_c : Message), InDomain sourceTheory.sig .msg msg_c ∧ (∃ (time_l : Rat), (observed "Eph_R" [cls msg_a, cls msg_b, cls msg_c] time_l))))))
      rintro ⟨msg_a, _, msg_b, _, msg_c, _, time_l, h0⟩
      exact (absent (steps := witness) (f := _) (by rfl) h0).elim)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end MatterCASE.attack_expired_key_sk_I
