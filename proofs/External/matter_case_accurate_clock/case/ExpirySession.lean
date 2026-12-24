import TamarinDyLean.ProtocolProofs.GroundSingle
import External.matter_case_accurate_clock.case.Trace
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality

namespace MatterCASE.ExpirySession
open Tamarin.Semantics GroundExecution
open MatterCASE

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

abbrev sourceTheory := MatterCASE.deep

def m0 : Value sourceTheory.sig := .fresh 0
def m1 : Value sourceTheory.sig := .fresh 14
def m2 : Value sourceTheory.sig := .fresh 13
def m3 : Value sourceTheory.sig := .fresh 2
def m4 : Value sourceTheory.sig := .fresh 1
def m5 : Value sourceTheory.sig := .app "pk" [m1] (by decide)
def m6 : Value sourceTheory.sig := .app "pair" [m4, m5] (by decide)
def m7 : Value sourceTheory.sig := .app "pair" [m2, m6] (by decide)
def m8 : Value sourceTheory.sig := .app "sign" [m7, m0] (by decide)
def m9 : Value sourceTheory.sig := .app "pair" [m7, m8] (by decide)
def m10 : Value sourceTheory.sig := .fresh 7
def m11 : Value sourceTheory.sig := .app "pk" [m0] (by decide)
def m12 : Value sourceTheory.sig := .pub "Sigma1"
def m13 : Value sourceTheory.sig := .fresh 20
def m14 : Value sourceTheory.sig := .fresh 21
def m15 : Value sourceTheory.sig := .app "pair" [m4, m10] (by decide)
def m16 : Value sourceTheory.sig := .app "pair" [m11, m15] (by decide)
def m17 : Value sourceTheory.sig := .app "pair" [m13, m16] (by decide)
def m18 : Value sourceTheory.sig := .app "hmac" [m3, m17] (by decide)
def m19 : Value sourceTheory.sig := .pub "g"
def m20 : Value sourceTheory.sig := .fresh 19
def m21 : Value sourceTheory.sig := .app "exp" [m19, m20] (by decide)
def m22 : Value sourceTheory.sig := .pub "noResumption"
def m23 : Value sourceTheory.sig := .app "pair" [m21, m22] (by decide)
def m24 : Value sourceTheory.sig := .app "pair" [m18, m23] (by decide)
def m25 : Value sourceTheory.sig := .app "pair" [m14, m24] (by decide)
def m26 : Value sourceTheory.sig := .app "pair" [m13, m25] (by decide)
def m27 : Value sourceTheory.sig := .app "pair" [m12, m26] (by decide)
def m28 : Value sourceTheory.sig := .fresh 8
def m29 : Value sourceTheory.sig := .app "pk" [m28] (by decide)
def m30 : Value sourceTheory.sig := .app "pair" [m4, m29] (by decide)
def m31 : Value sourceTheory.sig := .app "pair" [m10, m30] (by decide)
def m32 : Value sourceTheory.sig := .app "sign" [m31, m0] (by decide)
def m33 : Value sourceTheory.sig := .app "pair" [m31, m32] (by decide)
def m34 : Value sourceTheory.sig := .pub "Sigma2"
def m35 : Value sourceTheory.sig := .fresh 29
def m36 : Value sourceTheory.sig := .fresh 30
def m37 : Value sourceTheory.sig := .fresh 28
def m38 : Value sourceTheory.sig := .app "exp" [m19, m37] (by decide)
def m39 : Value sourceTheory.sig := .app "exp" [m21, m37] (by decide)
def m40 : Value sourceTheory.sig := .app "h" [m27] (by decide)
def m41 : Value sourceTheory.sig := .app "pair" [m38, m40] (by decide)
def m42 : Value sourceTheory.sig := .app "pair" [m35, m41] (by decide)
def m43 : Value sourceTheory.sig := .app "pair" [m3, m42] (by decide)
def m44 : Value sourceTheory.sig := .app "kdf" [m39, m43, m34] (by decide)
def m45 : Value sourceTheory.sig := .app "pair" [m38, m21] (by decide)
def m46 : Value sourceTheory.sig := .app "pair" [m33, m45] (by decide)
def m47 : Value sourceTheory.sig := .app "sign" [m46, m28] (by decide)
def m48 : Value sourceTheory.sig := .fresh 31
def m49 : Value sourceTheory.sig := .app "pair" [m47, m48] (by decide)
def m50 : Value sourceTheory.sig := .app "pair" [m33, m49] (by decide)
def m51 : Value sourceTheory.sig := .pub "empty"
def m52 : Value sourceTheory.sig := .pub "NCASE_Sigma2N"
def m53 : Value sourceTheory.sig := .app "aead_enc" [m44, m50, m51, m52] (by decide)
def m54 : Value sourceTheory.sig := .app "pair" [m38, m53] (by decide)
def m55 : Value sourceTheory.sig := .app "pair" [m36, m54] (by decide)
def m56 : Value sourceTheory.sig := .app "pair" [m35, m55] (by decide)
def m57 : Value sourceTheory.sig := .app "pair" [m34, m56] (by decide)
def m58 : Value sourceTheory.sig := .app "mult" [m20, m37] (by decide)
def m59 : Value sourceTheory.sig := .app "exp" [m19, m58] (by decide)
def m60 : Value sourceTheory.sig := .app "kdf" [m59, m43, m34] (by decide)
def m61 : Value sourceTheory.sig := .app "aead_enc" [m60, m50, m51, m52] (by decide)
def m62 : Value sourceTheory.sig := .app "pair" [m38, m61] (by decide)
def m63 : Value sourceTheory.sig := .app "pair" [m36, m62] (by decide)
def m64 : Value sourceTheory.sig := .app "pair" [m35, m63] (by decide)
def m65 : Value sourceTheory.sig := .app "pair" [m34, m64] (by decide)
def m66 : Value sourceTheory.sig := .pub "Sigma3"
def m67 : Value sourceTheory.sig := .app "exp" [m38, m20] (by decide)
def m68 : Value sourceTheory.sig := .app "kdf" [m67, m43, m34] (by decide)
def m69 : Value sourceTheory.sig := .app "aead_enc" [m68, m50, m51, m52] (by decide)
def m70 : Value sourceTheory.sig := .app "pair" [m38, m69] (by decide)
def m71 : Value sourceTheory.sig := .app "pair" [m36, m70] (by decide)
def m72 : Value sourceTheory.sig := .app "pair" [m35, m71] (by decide)
def m73 : Value sourceTheory.sig := .app "pair" [m34, m72] (by decide)
def m74 : Value sourceTheory.sig := .app "pair" [m27, m73] (by decide)
def m75 : Value sourceTheory.sig := .app "h" [m74] (by decide)
def m76 : Value sourceTheory.sig := .app "pair" [m3, m75] (by decide)
def m77 : Value sourceTheory.sig := .app "kdf" [m67, m76, m66] (by decide)
def m78 : Value sourceTheory.sig := .app "pair" [m21, m38] (by decide)
def m79 : Value sourceTheory.sig := .app "pair" [m9, m78] (by decide)
def m80 : Value sourceTheory.sig := .app "sign" [m79, m1] (by decide)
def m81 : Value sourceTheory.sig := .app "pair" [m9, m80] (by decide)
def m82 : Value sourceTheory.sig := .pub "NCASE_Sigma3N"
def m83 : Value sourceTheory.sig := .app "aead_enc" [m77, m81, m51, m82] (by decide)
def m84 : Value sourceTheory.sig := .app "pair" [m66, m83] (by decide)
def m85 : Value sourceTheory.sig := .app "pair" [m27, m65] (by decide)
def m86 : Value sourceTheory.sig := .app "h" [m85] (by decide)
def m87 : Value sourceTheory.sig := .app "pair" [m3, m86] (by decide)
def m88 : Value sourceTheory.sig := .app "kdf" [m59, m87, m66] (by decide)
def m89 : Value sourceTheory.sig := .app "aead_enc" [m88, m81, m51, m82] (by decide)
def m90 : Value sourceTheory.sig := .app "pair" [m66, m89] (by decide)
def m91 : Value sourceTheory.sig := .app "kdf" [m39, m87, m66] (by decide)
def m92 : Value sourceTheory.sig := .app "aead_enc" [m91, m81, m51, m82] (by decide)
def m93 : Value sourceTheory.sig := .app "pair" [m66, m92] (by decide)
def m98 : Value sourceTheory.sig := .pub "SessionKeys"
def m100 : Value sourceTheory.sig := .app "verify" [m32, m31, m11] (by decide)
def m101 : Value sourceTheory.sig := .app "true" [] (by decide)
def m102 : Value sourceTheory.sig := .app "verify" [m47, m46, m29] (by decide)
def m103 : Value sourceTheory.sig := .app "verify" [m8, m7, m11] (by decide)
def m104 : Value sourceTheory.sig := .app "verify" [m80, m79, m5] (by decide)
def m105 : Value sourceTheory.sig := .pub "expire"
def m106 : Value sourceTheory.sig := .app "pair" [m105, m2] (by decide)
def m107 : Value sourceTheory.sig := .app "pair" [m105, m10] (by decide)
def m113 : Value sourceTheory.sig := .app "pair" [m65, m90] (by decide)
def m114 : Value sourceTheory.sig := .app "pair" [m27, m113] (by decide)
def m115 : Value sourceTheory.sig := .app "h" [m114] (by decide)
def m116 : Value sourceTheory.sig := .app "pair" [m3, m115] (by decide)
def m117 : Value sourceTheory.sig := .app "kdf" [m59, m116, m98] (by decide)

def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.powers (GroundAC.extend (RootReducer.pairing (by decide +kernel) (by decide +kernel))
    "mult" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered) (by decide +kernel)).representatives

private def status : Value sourceTheory.sig :=
  .app "pair" [.pub "StatusReport", .app "pair" [.pub "SUCCESS",
    .app "pair" [.pub "SECURE_CHANNEL", .pub "SESSION_ESTABLISHMENT_SUCCESS"] (by decide)]
    (by decide)] (by decide)

/-- Both participants finish the exchange before either certificate expires. -/
def witness : List (Application sourceTheory) :=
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
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("fid", 1), ("iEphsK", 19), ("iRand", 20), ("iSid", 21)],
        messages := [("iNOsK", m1), ("iNid", m2), ("ipk", m3), ("nocI", m9), ("rNid", m10), ("rootPk", m11)] },
    observe sourceTheory m27,
    send sourceTheory m27,
    fresh sourceTheory 28,
    fresh sourceTheory 29,
    fresh sourceTheory 30,
    fresh sourceTheory 31,
    -- R_Sigma2
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("fid", 1), ("rEphsK", 28), ("rRand", 29), ("rSid", 30), ("resId", 31)],
        messages := [("iEphpK", m21), ("iRand", m13), ("iSid", m14), ("ipk", m3), ("nocR", m33), ("rNOsK", m28), ("rNid", m10), ("rootPk", m11)] },
    observe sourceTheory m57,
    send sourceTheory m65,
    -- I_Sigma3
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        fresh := [("fid", 1), ("iEphsK", 19)],
        messages := [("Msg1", m27), ("certSigR", m32), ("iNOsK", m1), ("iNid", m2), ("ipk", m3), ("nocI", m9), ("pkR", m29), ("rEphpK", m38), ("rNid", m10), ("rRand", m35), ("rSid", m36), ("resId", m48), ("rootPk", m11), ("sig2", m47)] },
    observe sourceTheory m84,
    send sourceTheory m90,
    -- R_Finish
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        fresh := [("fid", 1), ("rEphsK", 28), ("resId", 31)],
        messages := [("Msg1", m27), ("Msg2", m65), ("certSigI", m8), ("iEphpK", m21), ("iNid", m2), ("ipk", m3), ("pkI", m5), ("rNid", m10), ("rootPk", m11), ("s2k", m60), ("sig3", m80)] },
    observe sourceTheory status,
    send sourceTheory status,
    -- I_Finished
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("fid", 1)],
        messages := [("SS", m59), ("iEphpK", m21), ("iNid", m2), ("rEphpK", m38), ("rNid", m10), ("resId", m48)] },
    -- Expire_NOC
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        messages := [("NOsK", m1), ("fid", m4), ("nid", m2), ("noc", m9)] },
    -- Expire_NOC
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        messages := [("NOsK", m28), ("fid", m4), ("nid", m10), ("noc", m33)] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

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

private theorem possibilities_OnlyOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyOnce" xs q) :
    (q = 31 ∧ xs = [cls m106.term]) ∨
    (q = 32 ∧ xs = [cls m107.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(31, [m106.term]), (32, [m107.term])] at hr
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
  have verified1 : cls m104.term = cls m101.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m79.term else m1.term))
  have verified2 : cls m102.term = cls m101.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m46.term else m28.term))
  have verified3 : cls m103.term = cls m101.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m7.term else m0.term))
  have verified4 : cls m100.term = cls m101.term :=
    Msg.cls_eq_iff.mpr (EqE.inst (E := sourceTheory.sig.equations)
      (e := Tamarin.Semantics.Signature.signing.rules[0]) (by decide +kernel)
      (fun n => if n = 0 then m31.term else m0.term))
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
  have apart0 : cls m106.term ≠ cls m107.term :=
    distinctFreeMessages m106.term m107.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_own : Models sourceTheory.sig (actionsTrace witness) MatterCASE.own_not_expired.deep := by
  rintro θ _ n _ e u ⟨expired, used⟩
  change u < e
  obtain ⟨i, hi, rfl⟩ := position_of_occurs expired
  obtain ⟨j, hj, rfl⟩ := position_of_occurs used
  change i ∈ [30, 31] at hi
  change j ∈ [13, 20, 23] at hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> decide

private theorem law_peer : Models sourceTheory.sig (actionsTrace witness) MatterCASE.peer_not_expired.deep := by
  rintro θ _ v _ n _ e u ⟨expired, used⟩
  change u < e
  obtain ⟨i, hi, rfl⟩ := position_of_occurs expired
  obtain ⟨j, hj, rfl⟩ := position_of_occurs used
  change i ∈ [30, 31] at hi
  change j ∈ [23, 26] at hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide

theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [MatterCASE.Equality.deep, MatterCASE.OnlyOnce.deep,
    MatterCASE.own_not_expired.deep, MatterCASE.peer_not_expired.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact law_Equality
  · exact law_OnlyOnce
  · exact law_own
  · exact law_peer

end MatterCASE.ExpirySession
