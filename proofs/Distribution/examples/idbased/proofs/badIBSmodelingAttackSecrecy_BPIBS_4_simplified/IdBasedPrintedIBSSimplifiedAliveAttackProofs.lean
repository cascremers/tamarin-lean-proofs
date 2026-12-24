import ProofReuse.IBS.PrintedSimplifiedAliveAttack
import Distribution.examples.idbased.proofs.badIBSmodelingAttackSecrecy_BPIBS_4_simplified.Theory
import Distribution.Shared.ReplaySteps
import TamarinDyLean.Replay.Semantics

set_option tamarin.corpusLemmas true

#tamarin_dylean BP_IBS_BPIBS_4_simplified__BPIBS_v15_simplified_4002.deep as BP_IBS_BPIBS_4_simplified__BPIBS_v15_simplified_4002.AliveAttack
namespace BP_IBS_BPIBS_4_simplified__BPIBS_v15_simplified_4002.AliveAttack
open DY Tamarin
set_option maxRecDepth 8192

run_cmd ReplaySteps.elaborate (ProofReuse.IBS.PrintedSimplifiedAliveAttack.source)

#tamarin_model_correspondence

theorem reachable : s8.Reachable transition := r8
theorem linear : Linear TamarinDyLean.DFact s8 := linear_of_nodup s8 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s8 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem alivenessInitiatorNoAuthReveal_refutation : ¬ alivenessInitiatorNoAuthReveal := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s8) (by native_decide)
    (((semantics_iff alivenessInitiatorNoAuthReveal.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s8 reachable linear restrictions_hold)

end BP_IBS_BPIBS_4_simplified__BPIBS_v15_simplified_4002.AliveAttack
