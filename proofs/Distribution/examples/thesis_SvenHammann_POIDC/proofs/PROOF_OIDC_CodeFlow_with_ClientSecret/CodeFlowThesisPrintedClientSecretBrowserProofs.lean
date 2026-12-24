import Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_OIDC_CodeFlow_with_ClientSecret.Theory
import Distribution.Shared.CodeFlowProofCommands

run_cmd CodeFlowProofCommands.check true true (clientSecret := true)

namespace OIDC_CodeFlow_with_ClientSecret

theorem User_Authentication_proof : User_Authentication := authorizationCodeLogin

end OIDC_CodeFlow_with_ClientSecret
