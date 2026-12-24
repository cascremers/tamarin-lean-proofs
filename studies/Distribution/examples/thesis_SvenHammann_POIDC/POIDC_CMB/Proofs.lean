import Distribution.examples.thesis_SvenHammann_POIDC.POIDC_CMB.ReplayModel
import Distribution.Shared.PrivateLoginProofCommands

run_cmd PrivateLoginProofCommands.check false true .combined

namespace POIDC_CMB

theorem User_Authentication_proof : User_Authentication := privateLogin

end POIDC_CMB
