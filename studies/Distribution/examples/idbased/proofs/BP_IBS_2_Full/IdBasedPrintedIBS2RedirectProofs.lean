import Distribution.examples.idbased.proofs.BP_IBS_2_Full.Theory
import TamarinDyLean.Replay.Semantics
import Distribution.examples.idbased.Shared.IdBasedIBSRedirectSteps

/- Only C's signing key is revealed. A accepts a response signed as C
carrying B's share. In versions 0–3 the signature returned by A also
completes B's session, whose first share has a known scalar. In version 4
the signature binds the peer, so B's separate session uses C as initiator.
The two aliveness claims still fail, without any AUTH reveal. -/
set_option tamarin.corpusLemmas true

#tamarin_dylean BP_IBS_2.deep as BP_IBS_2.Redirect
namespace BP_IBS_2.Redirect
open DY Tamarin
set_option maxRecDepth 8192
def version : Nat := 2
def printed : Bool := true
#ibs_redirect

#tamarin_model_correspondence
theorem reachable : s14.Reachable transition := r14
theorem linear : Linear TamarinDyLean.DFact s14 := linear_of_nodup s14 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s14 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem alivenessResponderNoAuthReveal_refutation : ¬ alivenessResponderNoAuthReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s14) (by native_decide)
    (((semantics_iff BP_IBS_2.alivenessResponderNoAuthReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s14 reachable linear restrictions_hold)

theorem alivenessInitiatorNoAuthReveal_refutation : ¬ alivenessInitiatorNoAuthReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s14) (by native_decide)
    (((semantics_iff BP_IBS_2.alivenessInitiatorNoAuthReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s14 reachable linear restrictions_hold)

theorem weakagreementResponderNoSignReveal_refutation : ¬ weakagreementResponderNoSignReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s14) (by native_decide)
    (((semantics_iff BP_IBS_2.weakagreementResponderNoSignReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s14 reachable linear restrictions_hold)

theorem noninjectiveagreemenResponderNoSignReveal_refutation : ¬ noninjectiveagreemenResponderNoSignReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s14) (by native_decide)
    (((semantics_iff BP_IBS_2.noninjectiveagreemenResponderNoSignReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s14 reachable linear restrictions_hold)

theorem injectiveagreementResponderNoSignReveal_refutation : ¬ injectiveagreementResponderNoSignReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s14) (by native_decide)
    (((semantics_iff BP_IBS_2.injectiveagreementResponderNoSignReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s14 reachable linear restrictions_hold)

theorem Weak_Forward_Secrecy_key_refutation : ¬ Weak_Forward_Secrecy_key := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s14) (by native_decide)
    (((semantics_iff BP_IBS_2.Weak_Forward_Secrecy_key.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s14 reachable linear restrictions_hold)

theorem Strong_Forward_Secrecy_key_refutation : ¬ Strong_Forward_Secrecy_key := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s14) (by native_decide)
    (((semantics_iff BP_IBS_2.Strong_Forward_Secrecy_key.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s14 reachable linear restrictions_hold)

end BP_IBS_2.Redirect
