import Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_Pairwise_POIDC_enc_A.Theory
import ProofReuse.POIDC.PairwiseLogin

run_cmd PairwiseLoginProofCommands.check true false true

namespace Pairwise_POIDC_enc_A

theorem User_Authentication_proof : User_Authentication := pairwiseLogin

end Pairwise_POIDC_enc_A
