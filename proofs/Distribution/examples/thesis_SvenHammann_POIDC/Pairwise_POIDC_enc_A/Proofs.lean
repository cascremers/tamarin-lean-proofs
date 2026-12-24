import Distribution.examples.thesis_SvenHammann_POIDC.Pairwise_POIDC_enc_A.ReplayModel
import ProofReuse.POIDC.PairwiseLogin

run_cmd PairwiseLoginProofCommands.check false false true

namespace Pairwise_POIDC_enc_A

theorem User_Authentication_proof : User_Authentication := pairwiseLogin

end Pairwise_POIDC_enc_A
