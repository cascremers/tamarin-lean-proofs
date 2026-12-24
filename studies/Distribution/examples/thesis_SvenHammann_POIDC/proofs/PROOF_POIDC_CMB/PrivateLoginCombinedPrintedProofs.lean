import Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_POIDC_CMB.Theory
import Distribution.Shared.PrivateLoginProofCommands

run_cmd PrivateLoginProofCommands.check true true .combined

namespace POIDC_CMB

theorem User_Authentication_proof : User_Authentication := privateLogin

end POIDC_CMB
