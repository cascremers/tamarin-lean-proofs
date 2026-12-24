import Distribution.examples.thesis_SvenHammann_POIDC.OIDC_CodeFlow_with_ClientSecret.ReplayModel
import Distribution.Shared.CodeFlowProofCommands

run_cmd CodeFlowProofCommands.check false true (clientSecret := true)

namespace OIDC_CodeFlow_with_ClientSecret

theorem User_Authentication_proof : User_Authentication := authorizationCodeLogin

end OIDC_CodeFlow_with_ClientSecret
