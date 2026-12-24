import Distribution.examples.idbased.proofs.BP_IBS_2_Full.Theory
import Distribution.examples.idbased.proofs.BP_IBS_2_Full.IdBasedIBS2PeerSteps
import TamarinDyLean.Replay.Semantics

/- Replace A with C in the first message. B signs the two shares,
so A accepts although B only logged a run with C. -/
set_option tamarin.corpusLemmas true

#tamarin_dylean BP_IBS_2.deep as BP_IBS_2.Peer
namespace BP_IBS_2.Peer
open DY Tamarin

#ibs_peer

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s9 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)


theorem weakagreementInitiatorNoSignReveal_refutation : ¬ weakagreementInitiatorNoSignReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s9) (by native_decide)
    (((semantics_iff BP_IBS_2.weakagreementInitiatorNoSignReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s9 reachable linear restrictions_hold)

theorem noninjectiveagreemenInitiatorNoSignReveal_refutation : ¬ noninjectiveagreemenInitiatorNoSignReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s9) (by native_decide)
    (((semantics_iff BP_IBS_2.noninjectiveagreemenInitiatorNoSignReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s9 reachable linear restrictions_hold)

theorem injectiveagreementInitiatorNoSignReveal_refutation : ¬ injectiveagreementInitiatorNoSignReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s9) (by native_decide)
    (((semantics_iff BP_IBS_2.injectiveagreementInitiatorNoSignReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s9 reachable linear restrictions_hold)

end BP_IBS_2.Peer
