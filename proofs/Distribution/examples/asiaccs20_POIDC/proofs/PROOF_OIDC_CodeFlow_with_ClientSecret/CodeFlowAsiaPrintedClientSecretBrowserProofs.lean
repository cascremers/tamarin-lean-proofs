import Distribution.examples.asiaccs20_POIDC.proofs.PROOF_OIDC_CodeFlow_with_ClientSecret.Theory
import ProofReuse.POIDC.CodeFlow

run_cmd CodeFlowProofCommands.check true false (clientSecret := true)

namespace OIDC_CodeFlow_with_ClientSecret

theorem Intent_Consent_and_Correct_Browser_proof : Intent_Consent_and_Correct_Browser := authorizationCodeLogin

end OIDC_CodeFlow_with_ClientSecret
