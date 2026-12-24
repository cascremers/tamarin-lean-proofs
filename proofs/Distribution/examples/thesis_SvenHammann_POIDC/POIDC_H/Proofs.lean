import Distribution.examples.thesis_SvenHammann_POIDC.POIDC_H.ReplayModel
import Distribution.Shared.PrivateLoginProofCommands

run_cmd PrivateLoginProofCommands.check false true

namespace POIDC_H

theorem User_Authentication_proof : User_Authentication := privateLogin

end POIDC_H
