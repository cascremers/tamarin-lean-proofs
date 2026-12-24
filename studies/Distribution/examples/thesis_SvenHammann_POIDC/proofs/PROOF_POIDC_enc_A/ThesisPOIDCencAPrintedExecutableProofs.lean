import Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_POIDC_enc_A.Theory
import Distribution.Shared.ReplaySteps
import TamarinDyLean.Replay.Semantics

set_option tamarin.corpusLemmas true

#tamarin_dylean POIDC_enc_A.deep as POIDC_enc_A.Replay
namespace POIDC_enc_A.Replay
open DY Tamarin

-- Re-elaborate the original witness against the printed theory.
run_cmd ReplaySteps.elaborate (include_str "../../../../../TamarinReplay/examples/thesis_SvenHammann_POIDC/POIDC_enc_A/executable.lean")

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s15 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem executable_proof : executable := by
  apply (semantics_iff executable.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s15, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s15) (by native_decide)⟩

end POIDC_enc_A.Replay
