import TamarinDyLean.ProtocolProofs.GroundSingle
import External.matter_case_accurate_clock.case.Trace
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace MatterCASE.attack_destId_IPK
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
private def m4 : Value sourceTheory.sig := .app "pair" [m0, m3] (by decide)
private def m5 : Value sourceTheory.sig := .fresh 9
private def m6 : Value sourceTheory.sig := .fresh 10
private def m7 : Value sourceTheory.sig := .app "pk" [m6] (by decide)
private def m8 : Value sourceTheory.sig := .app "pair" [m0, m7] (by decide)
private def m9 : Value sourceTheory.sig := .app "pair" [m5, m8] (by decide)
private def m10 : Value sourceTheory.sig := .app "sign" [m9, m2] (by decide)
private def m11 : Value sourceTheory.sig := .app "pair" [m9, m10] (by decide)
private def m12 : Value sourceTheory.sig := .app "pair" [m0, m5] (by decide)
private def m13 : Value sourceTheory.sig := .pub "?iRand"
private def m14 : Value sourceTheory.sig := .app "pair" [m3, m12] (by decide)
private def m15 : Value sourceTheory.sig := .app "pair" [m13, m14] (by decide)
private def m16 : Value sourceTheory.sig := .pub "?iEphpK"
private def m17 : Value sourceTheory.sig := .pub "noResumption"
private def m18 : Value sourceTheory.sig := .app "hmac" [m1, m15] (by decide)
private def m19 : Value sourceTheory.sig := .app "pair" [m16, m17] (by decide)
private def m20 : Value sourceTheory.sig := .pub "?iSid"
private def m21 : Value sourceTheory.sig := .app "pair" [m18, m19] (by decide)
private def m22 : Value sourceTheory.sig := .app "pair" [m20, m21] (by decide)
private def m23 : Value sourceTheory.sig := .pub "Sigma1"
private def m24 : Value sourceTheory.sig := .app "pair" [m13, m22] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m23, m24] (by decide)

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
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        messages := [("fid", m0), ("ipk", m1), ("rootPk", m3)] },
    fresh sourceTheory 9,
    fresh sourceTheory 10,
    -- Node_Commission
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("NOsK", 10), ("fid", 1), ("nid", 9)],
        messages := [("rootSk", m2)] },
    -- IPK_Leak
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        messages := [("fid", m0), ("ipk", m1), ("rootPk", m3)] },
    publicName sourceTheory "Sigma1",
    publicName sourceTheory "?iRand",
    publicName sourceTheory "?iSid",
    observe sourceTheory m1,
    observe sourceTheory m4,
    construct sourceTheory "snd" [m4] (by decide +kernel),
    construct sourceTheory "fst" [m4] (by decide +kernel),
    observe sourceTheory m11,
    construct sourceTheory "fst" [m11] (by decide +kernel),
    construct sourceTheory "fst" [m9] (by decide +kernel),
    construct sourceTheory "pair" [m0, m5] (by decide +kernel),
    construct sourceTheory "pair" [m3, m12] (by decide +kernel),
    construct sourceTheory "pair" [m13, m14] (by decide +kernel),
    construct sourceTheory "hmac" [m1, m15] (by decide +kernel),
    publicName sourceTheory "?iEphpK",
    publicName sourceTheory "noResumption",
    construct sourceTheory "pair" [m16, m17] (by decide +kernel),
    construct sourceTheory "pair" [m18, m19] (by decide +kernel),
    construct sourceTheory "pair" [m20, m21] (by decide +kernel),
    construct sourceTheory "pair" [m13, m22] (by decide +kernel),
    construct sourceTheory "pair" [m23, m24] (by decide +kernel),
    send sourceTheory m25,
    fresh sourceTheory 19,
    fresh sourceTheory 20,
    fresh sourceTheory 21,
    fresh sourceTheory 22,
    -- R_Sigma2
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("fid", 1), ("rEphsK", 19), ("rRand", 20), ("rSid", 21), ("resId", 22)],
        messages := [("iEphpK", m16), ("iRand", m13), ("iSid", m20), ("ipk", m1), ("nocR", m11), ("rNOsK", m6), ("rNid", m5), ("rootPk", m3)] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem law_Equality : Models sourceTheory.sig (actionsTrace witness) MatterCASE.Equality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Eq" [cls msg_x, cls msg_y] time_i) → (EqE sourceTheory.sig.equations msg_x msg_y)))))
  intro msg_x _ msg_y _ time_i
  rintro h0
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_OnlyOnce : Models sourceTheory.sig (actionsTrace witness) MatterCASE.OnlyOnce.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyOnce" [cls msg_x] time_i) ∧ (observed "OnlyOnce" [cls msg_x] time_j)) → (time_i = time_j)))))
  intro msg_x _ time_i time_j
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_own_not_expired : Models sourceTheory.sig (actionsTrace witness) MatterCASE.own_not_expired.deep := by
  rintro θ _ n _ e u ⟨h0, _⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_peer_not_expired : Models sourceTheory.sig (actionsTrace witness) MatterCASE.peer_not_expired.deep := by
  rintro θ _ v _ n _ e c ⟨h0, _⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [MatterCASE.Equality.deep, MatterCASE.OnlyOnce.deep, MatterCASE.own_not_expired.deep, MatterCASE.peer_not_expired.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact law_Equality
  · exact law_OnlyOnce
  · exact law_own_not_expired
  · exact law_peer_not_expired

theorem proof : MatterCASE.attack_destId_IPK := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m5.term, m5.built, m0.term, m0.built, m18.term, m18.built, 36, 5,
    ⟨(hasAction_sound (i := 35) (rep := rep) («as» := witness) (name := "R_ValidSigma1") (args := [m5.term, m0.term, m18.term]) (by decide +kernel)), ⟨(by
      change (¬ (∃ (msg_iNid : Message), InDomain sourceTheory.sig .msg msg_iNid ∧ (∃ (time_s : Rat), (observed "I_Sent1" [cls msg_iNid, cls m5.term, cls m18.term] time_s))))
      rintro ⟨msg_iNid, _, time_s, h0⟩
      exact (absent (steps := witness) (f := _) (by rfl) h0).elim), ⟨(hasAction_sound (i := 4) (rep := rep) («as» := witness) (name := "Leak_IPK") (args := [m0.term]) (by decide +kernel)), ⟨(by decide : (5 : Rat) < 36), ⟨(by
      change (¬ (∃ (msg_n : Message), InDomain sourceTheory.sig .msg msg_n ∧ (∃ (time_l : Rat), (observed "Leak_NOsK" [cls msg_n] time_l))))
      rintro ⟨msg_n, _, time_l, h0⟩
      exact (absent (steps := witness) (f := _) (by rfl) h0).elim), (by
      change (¬ (∃ (msg_p : Message), InDomain sourceTheory.sig .msg msg_p ∧ (∃ (time_l : Rat), (observed "Leak_Eph" [cls msg_p] time_l))))
      rintro ⟨msg_p, _, time_l, h0⟩
      exact (absent (steps := witness) (f := _) (by rfl) h0).elim)⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end MatterCASE.attack_destId_IPK
