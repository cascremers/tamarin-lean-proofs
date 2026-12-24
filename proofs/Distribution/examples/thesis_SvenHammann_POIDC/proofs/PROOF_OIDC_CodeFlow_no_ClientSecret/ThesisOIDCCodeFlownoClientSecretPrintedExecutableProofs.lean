import ProofReuse.POIDC.Thesis.OIDCCodeFlowNoClientSecretSteps
import Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_OIDC_CodeFlow_no_ClientSecret.Theory
import Distribution.Shared.ReplaySteps
import TamarinDyLean.Replay.Semantics

set_option tamarin.corpusLemmas true

#tamarin_dylean OIDC_CodeFlow_no_ClientSecret.deep as OIDC_CodeFlow_no_ClientSecret.Replay
namespace OIDC_CodeFlow_no_ClientSecret.Replay
open DY Tamarin

-- Re-elaborate the original witness against the printed theory.
run_cmd ReplaySteps.elaborate (ProofReuse.POIDC.Thesis.OIDCCodeFlowNoClientSecretSteps.source)

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s28 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem executable_proof : executable := by
  apply (semantics_iff executable.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s28, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s28) (by native_decide)⟩

end OIDC_CodeFlow_no_ClientSecret.Replay
