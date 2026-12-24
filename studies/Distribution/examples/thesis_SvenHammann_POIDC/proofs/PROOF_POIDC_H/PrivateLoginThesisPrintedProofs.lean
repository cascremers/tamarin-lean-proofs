import Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_POIDC_H.Theory
import Distribution.Shared.PrivateLoginProofCommands

run_cmd PrivateLoginProofCommands.check true true

namespace POIDC_H

theorem User_Authentication_proof : User_Authentication := privateLogin

end POIDC_H
