import Distribution.examples.features.noise.secrecy_2_IK_proof.Theory
import Distribution.Shared.ReplaySteps
import TamarinDyLean.Replay.Semantics

set_option tamarin.corpusLemmas true

#tamarin_dylean secrecy_2_IK.deep as secrecy_2_IK.Replay
namespace secrecy_2_IK.Replay
open DY Tamarin

-- Re-elaborate the original witness against the printed theory.
run_cmd ReplaySteps.elaborate (include_str "../../../../../TamarinReplay/examples/features/noise/secrecy_2_IK/executabilityPassiveAdv.lean")

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s44 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem executabilityPassiveAdv_proof : executabilityPassiveAdv := by
  apply (semantics_iff executabilityPassiveAdv.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s44, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s44) (by native_decide)⟩

end secrecy_2_IK.Replay
