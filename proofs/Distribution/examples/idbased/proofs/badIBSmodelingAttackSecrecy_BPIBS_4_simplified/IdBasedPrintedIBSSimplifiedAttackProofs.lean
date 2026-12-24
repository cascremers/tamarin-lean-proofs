import ProofReuse.IBS.PrintedSimplifiedAttack
import Distribution.examples.idbased.proofs.badIBSmodelingAttackSecrecy_BPIBS_4_simplified.Theory
import Distribution.Shared.ReplaySteps
import TamarinDyLean.Replay.Semantics

set_option tamarin.corpusLemmas true

#tamarin_dylean BP_IBS_BPIBS_4_simplified__BPIBS_v15_simplified_4002.deep as BP_IBS_BPIBS_4_simplified__BPIBS_v15_simplified_4002.ForgeAttack
namespace BP_IBS_BPIBS_4_simplified__BPIBS_v15_simplified_4002.ForgeAttack
open DY Tamarin
set_option maxRecDepth 8192

run_cmd ReplaySteps.elaborate (ProofReuse.IBS.PrintedSimplifiedAttack.source)

#tamarin_model_correspondence

theorem reachable : s10.Reachable transition := r10
theorem linear : Linear TamarinDyLean.DFact s10 := linear_of_nodup s10 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s10 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem secrecy_session_key_refutation : ¬ secrecy_session_key := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s10) (by native_decide)
    (((semantics_iff secrecy_session_key.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s10 reachable linear restrictions_hold)

theorem Weak_Forward_Secrecy_key_refutation : ¬ Weak_Forward_Secrecy_key := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s10) (by native_decide)
    (((semantics_iff Weak_Forward_Secrecy_key.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s10 reachable linear restrictions_hold)

theorem Strong_Forward_Secrecy_key_refutation : ¬ Strong_Forward_Secrecy_key := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s10) (by native_decide)
    (((semantics_iff Strong_Forward_Secrecy_key.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s10 reachable linear restrictions_hold)

theorem weakagreementInitiatorNoSignReveal_refutation : ¬ weakagreementInitiatorNoSignReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s10) (by native_decide)
    (((semantics_iff weakagreementInitiatorNoSignReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s10 reachable linear restrictions_hold)

theorem noninjectiveagreemenInitiatorNoSignReveal_refutation : ¬ noninjectiveagreemenInitiatorNoSignReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s10) (by native_decide)
    (((semantics_iff noninjectiveagreemenInitiatorNoSignReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s10 reachable linear restrictions_hold)

theorem injectiveagreementInitiatorNoSignReveal_refutation : ¬ injectiveagreementInitiatorNoSignReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s10) (by native_decide)
    (((semantics_iff injectiveagreementInitiatorNoSignReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s10 reachable linear restrictions_hold)

end BP_IBS_BPIBS_4_simplified__BPIBS_v15_simplified_4002.ForgeAttack
