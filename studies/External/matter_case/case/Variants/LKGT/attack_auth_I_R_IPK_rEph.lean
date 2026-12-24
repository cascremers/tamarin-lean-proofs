import TamarinDyLean.ProtocolProofs.GroundSingle
import External.matter_case.case.Variants.LKGT.Trace
import TamarinDyLean.ProtocolProofs.GeneratorExponent
import TamarinDyLean.ProtocolProofs.FreeApart
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace MatterCASE.attack_auth_I_R_IPK_rEph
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
private def m11 : Value sourceTheory.sig := .pub "Sigma1"
private def m12 : Value sourceTheory.sig := .fresh 16
private def m13 : Value sourceTheory.sig := .fresh 17
private def m14 : Value sourceTheory.sig := .app "pair" [m0, m5] (by decide)
private def m15 : Value sourceTheory.sig := .app "pair" [m3, m14] (by decide)
private def m16 : Value sourceTheory.sig := .app "pair" [m12, m15] (by decide)
private def m17 : Value sourceTheory.sig := .app "hmac" [m1, m16] (by decide)
private def m18 : Value sourceTheory.sig := .pub "g"
private def m19 : Value sourceTheory.sig := .fresh 15
private def m20 : Value sourceTheory.sig := .app "exp" [m18, m19] (by decide)
private def m21 : Value sourceTheory.sig := .pub "noResumption"
private def m22 : Value sourceTheory.sig := .app "pair" [m20, m21] (by decide)
private def m23 : Value sourceTheory.sig := .app "pair" [m17, m22] (by decide)
private def m24 : Value sourceTheory.sig := .app "pair" [m13, m23] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m12, m24] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m11, m25] (by decide)
private def m27 : Value sourceTheory.sig := .pub "?iSid.1"
private def m28 : Value sourceTheory.sig := .app "pair" [m27, m23] (by decide)
private def m29 : Value sourceTheory.sig := .app "pair" [m12, m28] (by decide)
private def m30 : Value sourceTheory.sig := .app "pair" [m11, m29] (by decide)
private def m31 : Value sourceTheory.sig := .fresh 26
private def m32 : Value sourceTheory.sig := .app "exp" [m18, m31] (by decide)
private def m33 : Value sourceTheory.sig := .pub "Sigma2"
private def m34 : Value sourceTheory.sig := .fresh 27
private def m35 : Value sourceTheory.sig := .fresh 28
private def m36 : Value sourceTheory.sig := .app "mult" [m19, m31] (by decide)
private def m37 : Value sourceTheory.sig := .app "exp" [m18, m36] (by decide)
private def m38 : Value sourceTheory.sig := .app "h" [m30] (by decide)
private def m39 : Value sourceTheory.sig := .app "pair" [m32, m38] (by decide)
private def m40 : Value sourceTheory.sig := .app "pair" [m34, m39] (by decide)
private def m41 : Value sourceTheory.sig := .app "pair" [m1, m40] (by decide)
private def m42 : Value sourceTheory.sig := .app "kdf" [m37, m41, m33] (by decide)
private def m43 : Value sourceTheory.sig := .app "pair" [m32, m20] (by decide)
private def m44 : Value sourceTheory.sig := .app "pair" [m10, m43] (by decide)
private def m45 : Value sourceTheory.sig := .app "sign" [m44, m4] (by decide)
private def m46 : Value sourceTheory.sig := .fresh 29
private def m47 : Value sourceTheory.sig := .app "pair" [m45, m46] (by decide)
private def m48 : Value sourceTheory.sig := .app "pair" [m10, m47] (by decide)
private def m49 : Value sourceTheory.sig := .pub "empty"
private def m50 : Value sourceTheory.sig := .pub "NCASE_Sigma2N"
private def m51 : Value sourceTheory.sig := .app "aead_enc" [m42, m48, m49, m50] (by decide)
private def m52 : Value sourceTheory.sig := .app "pair" [m32, m51] (by decide)
private def m53 : Value sourceTheory.sig := .app "pair" [m35, m52] (by decide)
private def m54 : Value sourceTheory.sig := .app "pair" [m34, m53] (by decide)
private def m55 : Value sourceTheory.sig := .app "pair" [m33, m54] (by decide)
private def m56 : Value sourceTheory.sig := .app "h" [m26] (by decide)
private def m57 : Value sourceTheory.sig := .pub "?rRand"
private def m58 : Value sourceTheory.sig := .app "pair" [m32, m56] (by decide)
private def m59 : Value sourceTheory.sig := .app "pair" [m57, m58] (by decide)
private def m60 : Value sourceTheory.sig := .app "pair" [m1, m59] (by decide)
private def m61 : Value sourceTheory.sig := .app "pair" [m0, m3] (by decide)
private def m62 : Value sourceTheory.sig := .pub "?resId"
private def m63 : Value sourceTheory.sig := .app "pair" [m45, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "kdf" [m37, m60, m33] (by decide)
private def m65 : Value sourceTheory.sig := .app "pair" [m10, m63] (by decide)
private def m66 : Value sourceTheory.sig := .app "aead_enc" [m64, m65, m49, m50] (by decide)
private def m67 : Value sourceTheory.sig := .pub "?rSid"
private def m68 : Value sourceTheory.sig := .app "pair" [m32, m66] (by decide)
private def m69 : Value sourceTheory.sig := .app "pair" [m67, m68] (by decide)
private def m70 : Value sourceTheory.sig := .app "pair" [m57, m69] (by decide)
private def m71 : Value sourceTheory.sig := .app "pair" [m33, m70] (by decide)
private def m72 : Value sourceTheory.sig := .app "pair" [m57, m56] (by decide)
private def m73 : Value sourceTheory.sig := .app "pair" [m32, m72] (by decide)
private def m74 : Value sourceTheory.sig := .app "pair" [m20, m73] (by decide)
private def m75 : Value sourceTheory.sig := .app "verify" [m9, m8, m3] (by decide)
private def m76 : Value sourceTheory.sig := .app "true" [] (by decide)
private def m77 : Value sourceTheory.sig := .app "verify" [m45, m44, m6] (by decide)
private def m78 : Value sourceTheory.sig := .app "pair" [m34, m38] (by decide)
private def m79 : Value sourceTheory.sig := .app "pair" [m32, m78] (by decide)
private def m80 : Value sourceTheory.sig := .app "pair" [m20, m79] (by decide)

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
    fresh sourceTheory 15,
    fresh sourceTheory 16,
    fresh sourceTheory 17,
    -- I_Sigma1
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("fid", 1), ("iEphsK", 15), ("iRand", 16), ("iSid", 17)],
        messages := [("iNOsK", m4), ("iNid", m5), ("ipk", m1), ("nocI", m10), ("rNid", m5), ("rootPk", m3)] },
    -- IPK_Leak
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        messages := [("fid", m0), ("ipk", m1), ("rootPk", m3)] },
    publicName sourceTheory "Sigma1",
    observe sourceTheory m26,
    construct sourceTheory "snd" [m26] (by decide +kernel),
    construct sourceTheory "fst" [m25] (by decide +kernel),
    publicName sourceTheory "?iSid.1",
    construct sourceTheory "snd" [m25] (by decide +kernel),
    construct sourceTheory "snd" [m24] (by decide +kernel),
    construct sourceTheory "fst" [m23] (by decide +kernel),
    construct sourceTheory "snd" [m23] (by decide +kernel),
    construct sourceTheory "fst" [m22] (by decide +kernel),
    publicName sourceTheory "noResumption",
    construct sourceTheory "pair" [m27, m23] (by decide +kernel),
    construct sourceTheory "pair" [m12, m28] (by decide +kernel),
    construct sourceTheory "pair" [m11, m29] (by decide +kernel),
    send sourceTheory m30,
    fresh sourceTheory 26,
    fresh sourceTheory 27,
    fresh sourceTheory 28,
    fresh sourceTheory 29,
    -- R_Sigma2
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("fid", 1), ("rEphsK", 26), ("rRand", 27), ("rSid", 28), ("resId", 29)],
        messages := [("iEphpK", m20), ("iRand", m12), ("iSid", m27), ("ipk", m1), ("nocR", m10), ("rNOsK", m4), ("rNid", m5), ("rootPk", m3)] },
    -- rEphsk_Leak
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("rEphsK", 26)],
        messages := [("rEphpK", m32), ("rNid", m5)] },
    -- rEphsk_Leak
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("rEphsK", 26)],
        messages := [("rEphpK", m32), ("rNid", m5)] },
    publicName sourceTheory "Sigma2",
    publicName sourceTheory "?rRand",
    publicName sourceTheory "?rSid",
    observe sourceTheory m55,
    construct sourceTheory "snd" [m55] (by decide +kernel),
    construct sourceTheory "snd" [m54] (by decide +kernel),
    construct sourceTheory "snd" [m53] (by decide +kernel),
    construct sourceTheory "fst" [m52] (by decide +kernel),
    observe sourceTheory m31,
    construct sourceTheory "exp" [m20, m31] (by decide +kernel),
    observe sourceTheory m1,
    construct sourceTheory "h" [m26] (by decide +kernel),
    construct sourceTheory "pair" [m32, m56] (by decide +kernel),
    construct sourceTheory "pair" [m57, m58] (by decide +kernel),
    construct sourceTheory "pair" [m1, m59] (by decide +kernel),
    construct sourceTheory "kdf" [m37, m60, m33] (by decide +kernel),
    observe sourceTheory m10,
    construct sourceTheory "fst" [m10] (by decide +kernel),
    construct sourceTheory "fst" [m8] (by decide +kernel),
    observe sourceTheory m61,
    construct sourceTheory "fst" [m61] (by decide +kernel),
    construct sourceTheory "snd" [m8] (by decide +kernel),
    construct sourceTheory "snd" [m7] (by decide +kernel),
    construct sourceTheory "snd" [m10] (by decide +kernel),
    construct sourceTheory "fst" [m54] (by decide +kernel),
    construct sourceTheory "h" [m30] (by decide +kernel),
    construct sourceTheory "pair" [m32, m38] (by decide +kernel),
    construct sourceTheory "pair" [m34, m39] (by decide +kernel),
    construct sourceTheory "pair" [m1, m40] (by decide +kernel),
    construct sourceTheory "kdf" [m37, m41, m33] (by decide +kernel),
    construct sourceTheory "snd" [m52] (by decide +kernel),
    publicName sourceTheory "empty",
    publicName sourceTheory "NCASE_Sigma2N",
    construct sourceTheory "aead_dec" [m42, m51, m49, m50] (by decide +kernel),
    construct sourceTheory "snd" [m48] (by decide +kernel),
    construct sourceTheory "fst" [m47] (by decide +kernel),
    publicName sourceTheory "?resId",
    construct sourceTheory "pair" [m45, m62] (by decide +kernel),
    construct sourceTheory "pair" [m10, m63] (by decide +kernel),
    construct sourceTheory "aead_enc" [m64, m65, m49, m50] (by decide +kernel),
    construct sourceTheory "pair" [m32, m66] (by decide +kernel),
    construct sourceTheory "pair" [m67, m68] (by decide +kernel),
    construct sourceTheory "pair" [m57, m69] (by decide +kernel),
    construct sourceTheory "pair" [m33, m70] (by decide +kernel),
    send sourceTheory m71,
    -- I_Sigma3
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("fid", 1), ("iEphsK", 15)],
        messages := [("Msg1", m26), ("certSigR", m9), ("iNOsK", m4), ("iNid", m5), ("ipk", m1), ("nocI", m10), ("pkR", m6), ("rEphpK", m32), ("rNid", m5), ("rRand", m57), ("rSid", m67), ("resId", m62), ("rootPk", m3), ("sig2", m45)] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Commit_I {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Commit_I" xs q) :
    (q = 81 ∧ xs = [cls m5.term, cls m5.term, cls m0.term, cls m74.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(81, [m5.term, m5.term, m0.term, m74.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Eq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Eq" xs q) :
    (q = 81 ∧ xs = [cls m75.term, cls m76.term]) ∨
    (q = 81 ∧ xs = [cls m77.term, cls m76.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(81, [m75.term, m76.term]), (81, [m77.term, m76.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_Leak_Eph {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Leak_Eph" xs q) :
    (q = 34 ∧ xs = [cls m32.term]) ∨
    (q = 35 ∧ xs = [cls m32.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(34, [m32.term]), (35, [m32.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_Leak_IPK {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Leak_IPK" xs q) :
    (q = 5 ∧ xs = [cls m0.term]) ∨
    (q = 13 ∧ xs = [cls m0.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(5, [m0.term]), (13, [m0.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_Running_R_Sigma2 {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Running_R_Sigma2" xs q) :
    (q = 33 ∧ xs = [cls m5.term, cls m80.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(33, [m5.term, m80.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_UseOwn {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UseOwn" xs q) :
    (q = 12 ∧ xs = [cls m5.term]) ∨
    (q = 33 ∧ xs = [cls m5.term]) ∨
    (q = 81 ∧ xs = [cls m5.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(12, [m5.term]), (33, [m5.term]), (81, [m5.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

private theorem possibilities_UseValid {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UseValid" xs q) :
    (q = 81 ∧ xs = [cls m5.term, cls m5.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(81, [m5.term, m5.term])] at hr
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
  have verified1 : cls m77.term = cls m76.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m44.term else m4.term))
  have verified2 : cls m75.term = cls m76.term :=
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

theorem proof : MatterCASE.attack_auth_I_R_IPK_rEph := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m5.term, m5.built, m5.term, m5.built, m0.term, m0.built, m20.term, m20.built, m32.term, m32.built, m57.term, m57.built, m56.term, m56.built, 81, 5, 34,
    ⟨(hasAction_sound (i := 80) (rep := rep) («as» := witness) (name := "Commit_I") (args := [m5.term, m5.term, m0.term, m74.term]) (by decide +kernel)), ⟨(by
      change (¬ (∃ (time_j : Rat), (observed "Running_R_Sigma2" [cls m5.term, cls m74.term] time_j)))
      rintro ⟨time_j, h0⟩
      have rows_h0 := possibilities_Running_R_Sigma2 h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have apart0 : cls m80.term ≠ cls m74.term :=
        TamarinDyLean.cls_ne_of_freeApart sigOK (by decide +kernel) (by decide +kernel)
      try simp only [← Msg.cls_eq_iff] at *
      grind), ⟨(hasAction_sound (i := 4) (rep := rep) («as» := witness) (name := "Leak_IPK") (args := [m0.term]) (by decide +kernel)), ⟨(hasAction_sound (i := 33) (rep := rep) («as» := witness) (name := "Leak_Eph") (args := [m32.term]) (by decide +kernel)), ⟨(by
      change (¬ (∃ (msg_n : Message), InDomain sourceTheory.sig .msg msg_n ∧ (∃ (time_l : Rat), (observed "Leak_NOsK" [cls msg_n] time_l))))
      rintro ⟨msg_n, _, time_l, h0⟩
      exact (absent (steps := witness) (f := _) (by rfl) h0).elim), (by
      change (¬ (∃ (time_l : Rat), (observed "Leak_Eph" [cls m20.term] time_l)))
      rintro ⟨time_l, h0⟩
      have rows_h0 := possibilities_Leak_Eph h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have apart0 : cls m20.term ≠ cls m32.term :=
        powDistinct "g".toUTF8 15 26 (by decide)
      try simp only [← Msg.cls_eq_iff] at *
      grind)⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end MatterCASE.attack_auth_I_R_IPK_rEph
