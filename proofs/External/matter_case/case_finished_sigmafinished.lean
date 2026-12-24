import External.matter_case.case.Variants.LKGT.Trace
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality

namespace MatterCASE.case_finished_sigmafinished
open Tamarin.Semantics GroundExecution
open MatterCASE

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := MatterCASE.deep

private def m0 : Value sourceTheory.sig := .pub "SECURE_CHANNEL"
private def m1 : Value sourceTheory.sig := .pub "SESSION_ESTABLISHMENT_SUCCESS"
private def m2 : Value sourceTheory.sig := .pub "SUCCESS"
private def m3 : Value sourceTheory.sig := .app "pair" [m0, m1] (by decide)
private def m4 : Value sourceTheory.sig := .pub "StatusReport"
private def m5 : Value sourceTheory.sig := .app "pair" [m2, m3] (by decide)
private def m6 : Value sourceTheory.sig := .app "pair" [m4, m5] (by decide)
private def m7 : Value sourceTheory.sig := .fresh 2
private def m8 : Value sourceTheory.sig := .fresh 16
private def m9 : Value sourceTheory.sig := .fresh 15
private def m10 : Value sourceTheory.sig := .fresh 4
private def m11 : Value sourceTheory.sig := .fresh 3
private def m12 : Value sourceTheory.sig := .app "pk" [m8] (by decide)
private def m13 : Value sourceTheory.sig := .app "pair" [m11, m12] (by decide)
private def m14 : Value sourceTheory.sig := .app "pair" [m9, m13] (by decide)
private def m15 : Value sourceTheory.sig := .app "sign" [m14, m7] (by decide)
private def m16 : Value sourceTheory.sig := .app "pair" [m14, m15] (by decide)
private def m17 : Value sourceTheory.sig := .fresh 9
private def m18 : Value sourceTheory.sig := .app "pk" [m7] (by decide)
private def m19 : Value sourceTheory.sig := .pub "Sigma1"
private def m20 : Value sourceTheory.sig := .fresh 22
private def m21 : Value sourceTheory.sig := .fresh 23
private def m22 : Value sourceTheory.sig := .app "pair" [m11, m17] (by decide)
private def m23 : Value sourceTheory.sig := .app "pair" [m18, m22] (by decide)
private def m24 : Value sourceTheory.sig := .app "pair" [m20, m23] (by decide)
private def m25 : Value sourceTheory.sig := .app "hmac" [m10, m24] (by decide)
private def m26 : Value sourceTheory.sig := .pub "g"
private def m27 : Value sourceTheory.sig := .fresh 21
private def m28 : Value sourceTheory.sig := .app "exp" [m26, m27] (by decide)
private def m29 : Value sourceTheory.sig := .pub "noResumption"
private def m30 : Value sourceTheory.sig := .app "pair" [m28, m29] (by decide)
private def m31 : Value sourceTheory.sig := .app "pair" [m25, m30] (by decide)
private def m32 : Value sourceTheory.sig := .app "pair" [m21, m31] (by decide)
private def m33 : Value sourceTheory.sig := .app "pair" [m20, m32] (by decide)
private def m34 : Value sourceTheory.sig := .app "pair" [m19, m33] (by decide)
private def m35 : Value sourceTheory.sig := .fresh 10
private def m36 : Value sourceTheory.sig := .app "pk" [m35] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m11, m36] (by decide)
private def m38 : Value sourceTheory.sig := .app "pair" [m17, m37] (by decide)
private def m39 : Value sourceTheory.sig := .app "sign" [m38, m7] (by decide)
private def m40 : Value sourceTheory.sig := .app "pair" [m38, m39] (by decide)
private def m41 : Value sourceTheory.sig := .pub "Sigma2"
private def m42 : Value sourceTheory.sig := .fresh 31
private def m43 : Value sourceTheory.sig := .fresh 32
private def m44 : Value sourceTheory.sig := .fresh 30
private def m45 : Value sourceTheory.sig := .app "exp" [m26, m44] (by decide)
private def m46 : Value sourceTheory.sig := .app "exp" [m28, m44] (by decide)
private def m47 : Value sourceTheory.sig := .app "h" [m34] (by decide)
private def m48 : Value sourceTheory.sig := .app "pair" [m45, m47] (by decide)
private def m49 : Value sourceTheory.sig := .app "pair" [m42, m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "pair" [m10, m49] (by decide)
private def m51 : Value sourceTheory.sig := .app "kdf" [m46, m50, m41] (by decide)
private def m52 : Value sourceTheory.sig := .app "pair" [m45, m28] (by decide)
private def m53 : Value sourceTheory.sig := .app "pair" [m40, m52] (by decide)
private def m54 : Value sourceTheory.sig := .app "sign" [m53, m35] (by decide)
private def m55 : Value sourceTheory.sig := .fresh 33
private def m56 : Value sourceTheory.sig := .app "pair" [m54, m55] (by decide)
private def m57 : Value sourceTheory.sig := .app "pair" [m40, m56] (by decide)
private def m58 : Value sourceTheory.sig := .pub "empty"
private def m59 : Value sourceTheory.sig := .pub "NCASE_Sigma2N"
private def m60 : Value sourceTheory.sig := .app "aead_enc" [m51, m57, m58, m59] (by decide)
private def m61 : Value sourceTheory.sig := .app "pair" [m45, m60] (by decide)
private def m62 : Value sourceTheory.sig := .app "pair" [m43, m61] (by decide)
private def m63 : Value sourceTheory.sig := .app "pair" [m42, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "pair" [m41, m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "mult" [m27, m44] (by decide)
private def m66 : Value sourceTheory.sig := .app "exp" [m26, m65] (by decide)
private def m67 : Value sourceTheory.sig := .app "kdf" [m66, m50, m41] (by decide)
private def m68 : Value sourceTheory.sig := .app "aead_enc" [m67, m57, m58, m59] (by decide)
private def m69 : Value sourceTheory.sig := .app "pair" [m45, m68] (by decide)
private def m70 : Value sourceTheory.sig := .app "pair" [m43, m69] (by decide)
private def m71 : Value sourceTheory.sig := .app "pair" [m42, m70] (by decide)
private def m72 : Value sourceTheory.sig := .app "pair" [m41, m71] (by decide)
private def m73 : Value sourceTheory.sig := .pub "Sigma3"
private def m74 : Value sourceTheory.sig := .app "exp" [m45, m27] (by decide)
private def m75 : Value sourceTheory.sig := .app "kdf" [m74, m50, m41] (by decide)
private def m76 : Value sourceTheory.sig := .app "aead_enc" [m75, m57, m58, m59] (by decide)
private def m77 : Value sourceTheory.sig := .app "pair" [m45, m76] (by decide)
private def m78 : Value sourceTheory.sig := .app "pair" [m43, m77] (by decide)
private def m79 : Value sourceTheory.sig := .app "pair" [m42, m78] (by decide)
private def m80 : Value sourceTheory.sig := .app "pair" [m41, m79] (by decide)
private def m81 : Value sourceTheory.sig := .app "pair" [m34, m80] (by decide)
private def m82 : Value sourceTheory.sig := .app "h" [m81] (by decide)
private def m83 : Value sourceTheory.sig := .app "pair" [m10, m82] (by decide)
private def m84 : Value sourceTheory.sig := .app "kdf" [m74, m83, m73] (by decide)
private def m85 : Value sourceTheory.sig := .app "pair" [m28, m45] (by decide)
private def m86 : Value sourceTheory.sig := .app "pair" [m16, m85] (by decide)
private def m87 : Value sourceTheory.sig := .app "sign" [m86, m8] (by decide)
private def m88 : Value sourceTheory.sig := .app "pair" [m16, m87] (by decide)
private def m89 : Value sourceTheory.sig := .pub "NCASE_Sigma3N"
private def m90 : Value sourceTheory.sig := .app "aead_enc" [m84, m88, m58, m89] (by decide)
private def m91 : Value sourceTheory.sig := .app "pair" [m73, m90] (by decide)
private def m92 : Value sourceTheory.sig := .app "pair" [m34, m72] (by decide)
private def m93 : Value sourceTheory.sig := .app "h" [m92] (by decide)
private def m94 : Value sourceTheory.sig := .app "pair" [m10, m93] (by decide)
private def m95 : Value sourceTheory.sig := .app "kdf" [m66, m94, m73] (by decide)
private def m96 : Value sourceTheory.sig := .app "aead_enc" [m95, m88, m58, m89] (by decide)
private def m97 : Value sourceTheory.sig := .app "pair" [m73, m96] (by decide)
private def m98 : Value sourceTheory.sig := .app "kdf" [m46, m94, m73] (by decide)
private def m99 : Value sourceTheory.sig := .app "aead_enc" [m98, m88, m58, m89] (by decide)
private def m100 : Value sourceTheory.sig := .app "pair" [m73, m99] (by decide)
private def m101 : Value sourceTheory.sig := .app "pair" [m72, m100] (by decide)
private def m102 : Value sourceTheory.sig := .app "pair" [m34, m101] (by decide)
private def m103 : Value sourceTheory.sig := .app "h" [m102] (by decide)
private def m104 : Value sourceTheory.sig := .app "pair" [m10, m103] (by decide)
private def m105 : Value sourceTheory.sig := .pub "SessionKeys"
private def m106 : Value sourceTheory.sig := .app "kdf" [m46, m104, m105] (by decide)
private def m107 : Value sourceTheory.sig := .app "verify" [m39, m38, m18] (by decide)
private def m108 : Value sourceTheory.sig := .app "true" [] (by decide)
private def m109 : Value sourceTheory.sig := .app "verify" [m54, m53, m36] (by decide)
private def m110 : Value sourceTheory.sig := .app "verify" [m15, m14, m18] (by decide)
private def m111 : Value sourceTheory.sig := .app "verify" [m87, m86, m12] (by decide)

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.powers (GroundAC.extend (RootReducer.pairing (by decide +kernel) (by decide +kernel))
    "mult" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered) (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "StatusReport",
    publicName sourceTheory "SUCCESS",
    publicName sourceTheory "SECURE_CHANNEL",
    publicName sourceTheory "SESSION_ESTABLISHMENT_SUCCESS",
    construct sourceTheory "pair" [m0, m1] (by decide +kernel),
    construct sourceTheory "pair" [m2, m3] (by decide +kernel),
    construct sourceTheory "pair" [m4, m5] (by decide +kernel),
    send sourceTheory m6,
    fresh sourceTheory 2,
    fresh sourceTheory 3,
    fresh sourceTheory 4,
    -- Fabric_Setup
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("fid", 3), ("ipk", 4), ("rootSk", 2)] },
    fresh sourceTheory 9,
    fresh sourceTheory 10,
    -- Node_Commission
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("NOsK", 10), ("fid", 3), ("nid", 9)],
        messages := [("rootSk", m7)] },
    fresh sourceTheory 15,
    fresh sourceTheory 16,
    -- Node_Commission
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("NOsK", 16), ("fid", 3), ("nid", 15)],
        messages := [("rootSk", m7)] },
    fresh sourceTheory 21,
    fresh sourceTheory 22,
    fresh sourceTheory 23,
    -- I_Sigma1
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("fid", 3), ("iEphsK", 21), ("iRand", 22), ("iSid", 23)],
        messages := [("iNOsK", m8), ("iNid", m9), ("ipk", m10), ("nocI", m16), ("rNid", m17), ("rootPk", m18)] },
    observe sourceTheory m34,
    send sourceTheory m34,
    fresh sourceTheory 30,
    fresh sourceTheory 31,
    fresh sourceTheory 32,
    fresh sourceTheory 33,
    -- R_Sigma2
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("fid", 3), ("rEphsK", 30), ("rRand", 31), ("rSid", 32), ("resId", 33)],
        messages := [("iEphpK", m28), ("iRand", m20), ("iSid", m21), ("ipk", m10), ("nocR", m40), ("rNOsK", m35), ("rNid", m17), ("rootPk", m18)] },
    observe sourceTheory m64,
    send sourceTheory m72,
    -- I_Sigma3
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("fid", 3), ("iEphsK", 21)],
        messages := [("Msg1", m34), ("certSigR", m39), ("iNOsK", m8), ("iNid", m9), ("ipk", m10), ("nocI", m16), ("pkR", m36), ("rEphpK", m45), ("rNid", m17), ("rRand", m42), ("rSid", m43), ("resId", m55), ("rootPk", m18), ("sig2", m54)] },
    observe sourceTheory m91,
    send sourceTheory m97,
    -- R_Finish
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("fid", 3), ("rEphsK", 30), ("resId", 33)],
        messages := [("Msg1", m34), ("Msg2", m72), ("certSigI", m15), ("iEphpK", m28), ("iNid", m9), ("ipk", m10), ("pkI", m12), ("rNid", m17), ("rootPk", m18), ("s2k", m67), ("sig3", m87)] },
    -- I_Finished
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("fid", 3)],
        messages := [("SS", m66), ("iEphpK", m28), ("iNid", m9), ("rEphpK", m45), ("rNid", m17), ("resId", m55)] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Commit_R {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Commit_R" xs q) :
    (q = 35 ∧ xs = [cls m17.term, cls m9.term, cls m11.term, cls m28.term, cls m45.term, cls m106.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(35, [m17.term, m9.term, m11.term, m28.term, m45.term, m106.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Eq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Eq" xs q) :
    (q = 32 ∧ xs = [cls m107.term, cls m108.term]) ∨
    (q = 32 ∧ xs = [cls m109.term, cls m108.term]) ∨
    (q = 35 ∧ xs = [cls m110.term, cls m108.term]) ∨
    (q = 35 ∧ xs = [cls m111.term, cls m108.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(32, [m107.term, m108.term]), (32, [m109.term, m108.term]), (35, [m110.term, m108.term]), (35, [m111.term, m108.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))

private theorem possibilities_Established_I {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Established_I" xs q) :
    (q = 36 ∧ xs = [cls m9.term, cls m17.term, cls m11.term, cls m28.term, cls m45.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(36, [m9.term, m17.term, m11.term, m28.term, m45.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_UseOwn {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UseOwn" xs q) :
    (q = 22 ∧ xs = [cls m9.term]) ∨
    (q = 29 ∧ xs = [cls m17.term]) ∨
    (q = 32 ∧ xs = [cls m9.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(22, [m9.term]), (29, [m17.term]), (32, [m9.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

private theorem possibilities_UseValid {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UseValid" xs q) :
    (q = 32 ∧ xs = [cls m9.term, cls m17.term]) ∨
    (q = 35 ∧ xs = [cls m17.term, cls m9.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(32, [m9.term, m17.term]), (35, [m17.term, m9.term])] at hr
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
  have verified1 : cls m109.term = cls m108.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m53.term else m35.term))
  have verified2 : cls m111.term = cls m108.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m86.term else m8.term))
  have verified3 : cls m107.term = cls m108.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m38.term else m7.term))
  have verified4 : cls m110.term = cls m108.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m14.term else m7.term))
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

theorem proof : MatterCASE.case_finished_sigmafinished := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m17.term, m17.built, m9.term, m9.built, m11.term, m11.built, m28.term, m28.built, m45.term, m45.built, m106.term, m106.built, 35, 36,
    ⟨⟨35, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩, ⟨⟨36, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨(by decide : (35 : Rat) < 36), ⟨(by rintro ⟨_, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), ⟨(by rintro ⟨_, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred), (by rintro ⟨_, _, _, occurred⟩; exact absent (steps := witness) (by rfl) occurred)⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end MatterCASE.case_finished_sigmafinished
