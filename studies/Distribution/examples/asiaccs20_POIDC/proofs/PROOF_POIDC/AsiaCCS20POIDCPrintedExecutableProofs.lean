import Distribution.examples.asiaccs20_POIDC.proofs.PROOF_POIDC.Theory
import Distribution.Shared.ReplaySteps
import TamarinDyLean.Replay.Semantics

set_option tamarin.corpusLemmas true

#tamarin_dylean POIDC.deep as POIDC.Replay
namespace POIDC.Replay
open DY Tamarin

-- Re-elaborate the original witness against the printed theory.
run_cmd ReplaySteps.elaborate (include_str "../../../../../TamarinReplay/examples/asiaccs20_POIDC/POIDC/executable.lean")

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s15 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem executable_proof : executable := by
  apply (semantics_iff executable.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s15, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s15) (by native_decide)⟩

end POIDC.Replay
