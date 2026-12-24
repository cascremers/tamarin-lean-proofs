import Distribution.examples.idbased.proofs.BP_IBS_1_full_without_secrecy.Theory
import TamarinDyLean.Replay.Semantics

import Distribution.examples.idbased.Shared.IdBasedIBS1InitiatorSteps

set_option tamarin.corpusLemmas true

#tamarin_dylean BP_IBS_1__BPIBS_1_ORACLE_auth_4004.deep as BP_IBS_1__BPIBS_1_ORACLE_auth_4004.Initiator
namespace BP_IBS_1__BPIBS_1_ORACLE_auth_4004.Initiator
open DY Tamarin
set_option maxRecDepth 8192
#ibs1_initiator
#tamarin_model_correspondence
namespace At12
theorem reachable : s12.Reachable transition := r12
theorem linear : Linear TamarinDyLean.DFact s12 := linear_of_nodup s12 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s12 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem alivenessInitiatorNoAuthReveal_refutation : ¬ alivenessInitiatorNoAuthReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s12) (by native_decide)
    (((semantics_iff BP_IBS_1__BPIBS_1_ORACLE_auth_4004.alivenessInitiatorNoAuthReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s12 reachable linear restrictions_hold)
end At12
namespace At14
theorem reachable : s14.Reachable transition := r14
theorem linear : Linear TamarinDyLean.DFact s14 := linear_of_nodup s14 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s14 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem alivenessInitiatorNoSignReveal_refutation : ¬ alivenessInitiatorNoSignReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s14) (by native_decide)
    (((semantics_iff BP_IBS_1__BPIBS_1_ORACLE_auth_4004.alivenessInitiatorNoSignReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s14 reachable linear restrictions_hold)

theorem weakagreementInitiatorNoSignReveal_refutation : ¬ weakagreementInitiatorNoSignReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s14) (by native_decide)
    (((semantics_iff BP_IBS_1__BPIBS_1_ORACLE_auth_4004.weakagreementInitiatorNoSignReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s14 reachable linear restrictions_hold)

theorem noninjectiveagreemenInitiatorNoSignReveal_refutation : ¬ noninjectiveagreemenInitiatorNoSignReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s14) (by native_decide)
    (((semantics_iff BP_IBS_1__BPIBS_1_ORACLE_auth_4004.noninjectiveagreemenInitiatorNoSignReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s14 reachable linear restrictions_hold)

theorem injectiveagreementInitiatorNoSignReveal_refutation : ¬ injectiveagreementInitiatorNoSignReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s14) (by native_decide)
    (((semantics_iff BP_IBS_1__BPIBS_1_ORACLE_auth_4004.injectiveagreementInitiatorNoSignReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s14 reachable linear restrictions_hold)
end At14
end BP_IBS_1__BPIBS_1_ORACLE_auth_4004.Initiator
