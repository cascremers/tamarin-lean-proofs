import Distribution.examples.asiaccs20_POIDC.OIDC_CodeFlow_with_ClientSecret.ReplayModel
import ProofReuse.POIDC.CodeFlow

run_cmd CodeFlowProofCommands.check false false (clientSecret := true)

namespace OIDC_CodeFlow_with_ClientSecret

theorem Intent_Consent_and_Correct_Browser_proof : Intent_Consent_and_Correct_Browser := authorizationCodeLogin

end OIDC_CodeFlow_with_ClientSecret
