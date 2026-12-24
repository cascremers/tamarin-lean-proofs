import TamarinDyLean.ProtocolProofs.GroundSingle
import External.matter_case.case.Variants.LKGT.Trace
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace MatterCASE.sk_R_leak_after_expiry_harmless
open Tamarin.Semantics GroundExecution
open MatterCASE

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private abbrev sourceTheory := MatterCASE.deep

private def m0 : Value sourceTheory.sig := .fresh 0
private def m1 : Value sourceTheory.sig := .fresh 8
private def m2 : Value sourceTheory.sig := .fresh 1
private def m3 : Value sourceTheory.sig := .fresh 7
private def m4 : Value sourceTheory.sig := .app "pk" [m1] (by decide)
private def m5 : Value sourceTheory.sig := .app "pair" [m2, m4] (by decide)
private def m6 : Value sourceTheory.sig := .app "pair" [m3, m5] (by decide)
private def m7 : Value sourceTheory.sig := .app "sign" [m6, m0] (by decide)
private def m8 : Value sourceTheory.sig := .app "pair" [m6, m7] (by decide)
private def m9 : Value sourceTheory.sig := .fresh 2
private def m10 : Value sourceTheory.sig := .app "pk" [m0] (by decide)
private def m11 : Value sourceTheory.sig := .fresh 15
private def m12 : Value sourceTheory.sig := .fresh 14
private def m13 : Value sourceTheory.sig := .app "pk" [m11] (by decide)
private def m14 : Value sourceTheory.sig := .app "pair" [m2, m13] (by decide)
private def m15 : Value sourceTheory.sig := .app "pair" [m12, m14] (by decide)
private def m16 : Value sourceTheory.sig := .app "sign" [m15, m0] (by decide)
private def m17 : Value sourceTheory.sig := .app "pair" [m15, m16] (by decide)
private def m18 : Value sourceTheory.sig := .pub "Sigma1"
private def m19 : Value sourceTheory.sig := .fresh 25
private def m20 : Value sourceTheory.sig := .fresh 26
private def m21 : Value sourceTheory.sig := .app "pair" [m2, m3] (by decide)
private def m22 : Value sourceTheory.sig := .app "pair" [m10, m21] (by decide)
private def m23 : Value sourceTheory.sig := .app "pair" [m19, m22] (by decide)
private def m24 : Value sourceTheory.sig := .app "hmac" [m9, m23] (by decide)
private def m25 : Value sourceTheory.sig := .pub "g"
private def m26 : Value sourceTheory.sig := .fresh 24
private def m27 : Value sourceTheory.sig := .app "exp" [m25, m26] (by decide)
private def m28 : Value sourceTheory.sig := .pub "noResumption"
private def m29 : Value sourceTheory.sig := .app "pair" [m27, m28] (by decide)
private def m30 : Value sourceTheory.sig := .app "pair" [m24, m29] (by decide)
private def m31 : Value sourceTheory.sig := .app "pair" [m20, m30] (by decide)
private def m32 : Value sourceTheory.sig := .app "pair" [m19, m31] (by decide)
private def m33 : Value sourceTheory.sig := .app "pair" [m18, m32] (by decide)
private def m34 : Value sourceTheory.sig := .app "pair" [m25, m28] (by decide)
private def m35 : Value sourceTheory.sig := .pub "?iSid"
private def m36 : Value sourceTheory.sig := .app "pair" [m24, m34] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m35, m36] (by decide)
private def m38 : Value sourceTheory.sig := .app "pair" [m19, m37] (by decide)
private def m39 : Value sourceTheory.sig := .app "pair" [m18, m38] (by decide)
private def m40 : Value sourceTheory.sig := .pub "Sigma2"
private def m41 : Value sourceTheory.sig := .fresh 34
private def m42 : Value sourceTheory.sig := .fresh 35
private def m43 : Value sourceTheory.sig := .fresh 33
private def m44 : Value sourceTheory.sig := .app "exp" [m25, m43] (by decide)
private def m45 : Value sourceTheory.sig := .app "h" [m39] (by decide)
private def m46 : Value sourceTheory.sig := .app "pair" [m44, m45] (by decide)
private def m47 : Value sourceTheory.sig := .app "pair" [m41, m46] (by decide)
private def m48 : Value sourceTheory.sig := .app "pair" [m9, m47] (by decide)
private def m49 : Value sourceTheory.sig := .app "kdf" [m44, m48, m40] (by decide)
private def m50 : Value sourceTheory.sig := .app "pair" [m44, m25] (by decide)
private def m51 : Value sourceTheory.sig := .app "pair" [m8, m50] (by decide)
private def m52 : Value sourceTheory.sig := .app "sign" [m51, m1] (by decide)
private def m53 : Value sourceTheory.sig := .fresh 36
private def m54 : Value sourceTheory.sig := .app "pair" [m52, m53] (by decide)
private def m55 : Value sourceTheory.sig := .app "pair" [m8, m54] (by decide)
private def m56 : Value sourceTheory.sig := .pub "empty"
private def m57 : Value sourceTheory.sig := .pub "NCASE_Sigma2N"
private def m58 : Value sourceTheory.sig := .app "aead_enc" [m49, m55, m56, m57] (by decide)
private def m59 : Value sourceTheory.sig := .app "pair" [m44, m58] (by decide)
private def m60 : Value sourceTheory.sig := .app "pair" [m42, m59] (by decide)
private def m61 : Value sourceTheory.sig := .app "pair" [m41, m60] (by decide)
private def m62 : Value sourceTheory.sig := .app "pair" [m40, m61] (by decide)
private def m63 : Value sourceTheory.sig := .app "pair" [m39, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "h" [m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "pair" [m9, m64] (by decide)
private def m66 : Value sourceTheory.sig := .pub "Sigma3"
private def m67 : Value sourceTheory.sig := .app "pair" [m2, m10] (by decide)
private def m68 : Value sourceTheory.sig := .app "pair" [m25, m44] (by decide)
private def m69 : Value sourceTheory.sig := .app "pair" [m8, m68] (by decide)
private def m70 : Value sourceTheory.sig := .app "sign" [m69, m1] (by decide)
private def m71 : Value sourceTheory.sig := .app "kdf" [m44, m65, m66] (by decide)
private def m72 : Value sourceTheory.sig := .app "pair" [m8, m70] (by decide)
private def m73 : Value sourceTheory.sig := .pub "NCASE_Sigma3N"
private def m74 : Value sourceTheory.sig := .app "aead_enc" [m71, m72, m56, m73] (by decide)
private def m75 : Value sourceTheory.sig := .app "pair" [m66, m74] (by decide)
private def m76 : Value sourceTheory.sig := .app "pair" [m62, m75] (by decide)
private def m77 : Value sourceTheory.sig := .app "pair" [m39, m76] (by decide)
private def m78 : Value sourceTheory.sig := .app "h" [m77] (by decide)
private def m79 : Value sourceTheory.sig := .app "pair" [m9, m78] (by decide)
private def m80 : Value sourceTheory.sig := .pub "SessionKeys"
private def m81 : Value sourceTheory.sig := .app "kdf" [m44, m79, m80] (by decide)
private def m82 : Value sourceTheory.sig := .app "verify" [m7, m6, m10] (by decide)
private def m83 : Value sourceTheory.sig := .app "true" [] (by decide)
private def m84 : Value sourceTheory.sig := .app "verify" [m70, m69, m4] (by decide)
private def m85 : Value sourceTheory.sig := .pub "expire"
private def m86 : Value sourceTheory.sig := .app "pair" [m85, m3] (by decide)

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
    fresh sourceTheory 7,
    fresh sourceTheory 8,
    -- Node_Commission
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("NOsK", 8), ("fid", 1), ("nid", 7)],
        messages := [("rootSk", m0)] },
    -- Expire_NOC
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        messages := [("NOsK", m1), ("fid", m2), ("nid", m3), ("noc", m8)] },
    fresh sourceTheory 14,
    fresh sourceTheory 15,
    -- Node_Commission
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("NOsK", 15), ("fid", 1), ("nid", 14)],
        messages := [("rootSk", m0)] },
    -- IPK_Leak
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        messages := [("fid", m2), ("ipk", m9), ("rootPk", m10)] },
    -- NOsK_Leak
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        messages := [("NOsK", m1), ("fid", m2), ("nid", m3), ("noc", m8)] },
    fresh sourceTheory 24,
    fresh sourceTheory 25,
    fresh sourceTheory 26,
    -- I_Sigma1
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("fid", 1), ("iEphsK", 24), ("iRand", 25), ("iSid", 26)],
        messages := [("iNOsK", m11), ("iNid", m12), ("ipk", m9), ("nocI", m17), ("rNid", m3), ("rootPk", m10)] },
    publicName sourceTheory "Sigma1",
    observe sourceTheory m33,
    construct sourceTheory "snd" [m33] (by decide +kernel),
    construct sourceTheory "fst" [m32] (by decide +kernel),
    publicName sourceTheory "?iSid",
    construct sourceTheory "snd" [m32] (by decide +kernel),
    construct sourceTheory "snd" [m31] (by decide +kernel),
    construct sourceTheory "fst" [m30] (by decide +kernel),
    publicName sourceTheory "g",
    publicName sourceTheory "noResumption",
    construct sourceTheory "pair" [m25, m28] (by decide +kernel),
    construct sourceTheory "pair" [m24, m34] (by decide +kernel),
    construct sourceTheory "pair" [m35, m36] (by decide +kernel),
    construct sourceTheory "pair" [m19, m37] (by decide +kernel),
    construct sourceTheory "pair" [m18, m38] (by decide +kernel),
    send sourceTheory m39,
    fresh sourceTheory 33,
    fresh sourceTheory 34,
    fresh sourceTheory 35,
    fresh sourceTheory 36,
    -- R_Sigma2
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("fid", 1), ("rEphsK", 33), ("rRand", 34), ("rSid", 35), ("resId", 36)],
        messages := [("iEphpK", m25), ("iRand", m19), ("iSid", m35), ("ipk", m9), ("nocR", m8), ("rNOsK", m1), ("rNid", m3), ("rootPk", m10)] },
    publicName sourceTheory "Sigma3",
    observe sourceTheory m62,
    construct sourceTheory "snd" [m62] (by decide +kernel),
    construct sourceTheory "snd" [m61] (by decide +kernel),
    construct sourceTheory "snd" [m60] (by decide +kernel),
    construct sourceTheory "fst" [m59] (by decide +kernel),
    observe sourceTheory m9,
    construct sourceTheory "pair" [m39, m62] (by decide +kernel),
    construct sourceTheory "h" [m63] (by decide +kernel),
    construct sourceTheory "pair" [m9, m64] (by decide +kernel),
    construct sourceTheory "kdf" [m44, m65, m66] (by decide +kernel),
    observe sourceTheory m8,
    construct sourceTheory "fst" [m8] (by decide +kernel),
    construct sourceTheory "fst" [m6] (by decide +kernel),
    observe sourceTheory m67,
    construct sourceTheory "fst" [m67] (by decide +kernel),
    construct sourceTheory "snd" [m6] (by decide +kernel),
    construct sourceTheory "snd" [m5] (by decide +kernel),
    construct sourceTheory "snd" [m8] (by decide +kernel),
    construct sourceTheory "pair" [m25, m44] (by decide +kernel),
    construct sourceTheory "pair" [m8, m68] (by decide +kernel),
    observe sourceTheory m1,
    construct sourceTheory "sign" [m69, m1] (by decide +kernel),
    construct sourceTheory "pair" [m8, m70] (by decide +kernel),
    publicName sourceTheory "empty",
    publicName sourceTheory "NCASE_Sigma3N",
    construct sourceTheory "aead_enc" [m71, m72, m56, m73] (by decide +kernel),
    construct sourceTheory "pair" [m66, m74] (by decide +kernel),
    send sourceTheory m75,
    -- R_Finish
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("fid", 1), ("rEphsK", 33), ("resId", 36)],
        messages := [("Msg1", m39), ("Msg2", m62), ("certSigI", m7), ("iEphpK", m25), ("iNid", m3), ("ipk", m9), ("pkI", m4), ("rNid", m3), ("rootPk", m10), ("s2k", m49), ("sig3", m70)] },
    construct sourceTheory "pair" [m62, m75] (by decide +kernel),
    construct sourceTheory "pair" [m39, m76] (by decide +kernel),
    construct sourceTheory "h" [m77] (by decide +kernel),
    construct sourceTheory "pair" [m9, m78] (by decide +kernel),
    publicName sourceTheory "SessionKeys",
    construct sourceTheory "kdf" [m44, m79, m80] (by decide +kernel),
    send sourceTheory m81 ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Eq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Eq" xs q) :
    (q = 68 ∧ xs = [cls m82.term, cls m83.term]) ∨
    (q = 68 ∧ xs = [cls m84.term, cls m83.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(68, [m82.term, m83.term]), (68, [m84.term, m83.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_K {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "K" xs q) :
    (q = 33 ∧ xs = [cls m39.term]) ∨
    (q = 67 ∧ xs = [cls m75.term]) ∨
    (q = 75 ∧ xs = [cls m81.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(33, [m39.term]), (67, [m75.term]), (75, [m81.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

private theorem possibilities_Leak_IPK {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Leak_IPK" xs q) :
    (q = 12 ∧ xs = [cls m2.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(12, [m2.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Leak_NOsK {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Leak_NOsK" xs q) :
    (q = 13 ∧ xs = [cls m3.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(13, [m3.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_NOC_Expired {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "NOC_Expired" xs q) :
    (q = 8 ∧ xs = [cls m3.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(8, [m3.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_OnlyOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyOnce" xs q) :
    (q = 8 ∧ xs = [cls m86.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(8, [m86.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_SK_R {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "SK_R" xs q) :
    (q = 68 ∧ xs = [cls m3.term, cls m3.term, cls m2.term, cls m25.term, cls m44.term, cls m81.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(68, [m3.term, m3.term, m2.term, m25.term, m44.term, m81.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_UseOwn {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UseOwn" xs q) :
    (q = 17 ∧ xs = [cls m12.term]) ∨
    (q = 38 ∧ xs = [cls m3.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(17, [m12.term]), (38, [m3.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_UseValid {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UseValid" xs q) :
    (q = 68 ∧ xs = [cls m3.term, cls m3.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(68, [m3.term, m3.term])] at hr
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
      (fun n => if n = 0 then m69.term else m1.term))
  have verified2 : cls m82.term = cls m83.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m6.term else m0.term))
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

private theorem rowsA_Leak_IPK {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Leak_IPK" [a0] q) :
    (q = 12 ∧ a0 = cls m2.term) := by
  rcases possibilities_Leak_IPK h with ⟨hq, hx⟩
  · injection hx with e0 hx; exact ⟨hq, e0⟩

private theorem rowsA_Leak_NOsK {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Leak_NOsK" [a0] q) :
    (q = 13 ∧ a0 = cls m3.term) := by
  rcases possibilities_Leak_NOsK h with ⟨hq, hx⟩
  · injection hx with e0 hx; exact ⟨hq, e0⟩

theorem refutation : ¬ MatterCASE.sk_R_leak_after_expiry_harmless := by
  intro claim
  let b : GroundBindings sourceTheory.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  have required := claim (actionsTrace witness) admissible θ b.sorted m3.term m3.built m3.term m3.built m2.term m2.built m25.term m25.built m44.term m44.built m81.term m81.built 68
    (by
      change ((observed "SK_R" [cls m3.term, cls m3.term, cls m2.term, cls m25.term, cls m44.term, cls m81.term] 68) ∧ (∀ (time_k : Rat), ((observed "Leak_NOsK" [cls m3.term] time_k) → (∃ (time_e : Rat), ((observed "NOC_Expired" [cls m3.term] time_e) ∧ (time_e < time_k))))))
      refine ⟨?_, ?_⟩
      · exact (hasAction_sound (i := 67) (rep := rep) («as» := witness) (name := "SK_R") (args := [m3.term, m3.term, m2.term, m25.term, m44.term, m81.term]) (by decide +kernel))
      · intro t_0
        rintro h_1
        rcases rowsA_Leak_NOsK h_1 with ⟨rfl, e_2⟩
        refine ⟨8, ?_⟩
        refine ⟨?_, ?_⟩
        · exact (hasAction_sound (i := 7) (rep := rep) («as» := witness) (name := "NOC_Expired") (args := [m3.term]) (by decide +kernel))
        · decide)
  revert required
  change (¬ ((¬ (∃ (time_j : Rat), (observed "K" [cls m81.term] time_j))) ∨ ((∃ (time_l : Rat), (observed "Leak_IPK" [cls m2.term] time_l)) ∧ ((∃ (time_l : Rat), (observed "Leak_Eph" [cls m25.term] time_l)) ∨ (∃ (time_l : Rat), (observed "Leak_Eph" [cls m44.term] time_l))))))
  rintro h_4
  rcases h_4 with h_5 | h_6
  · refine (h_5 ?_).elim
    refine ⟨75, ?_⟩
    exact (hasAction_sound (i := 74) (rep := rep) («as» := witness) (name := "K") (args := [m81.term]) (by decide +kernel))
  · obtain ⟨⟨t_7, h_8⟩, h_9⟩ := h_6
    rcases rowsA_Leak_IPK h_8 with ⟨rfl, e_10⟩
    rcases h_9 with h_11 | h_12
    · obtain ⟨t_13, h_14⟩ := h_11
      exact (absent (steps := witness) (f := _) (by rfl) h_14).elim
    · obtain ⟨t_15, h_16⟩ := h_12
      exact (absent (steps := witness) (f := _) (by rfl) h_16).elim

#tamarin_check_axioms refutation

end MatterCASE.sk_R_leak_after_expiry_harmless
