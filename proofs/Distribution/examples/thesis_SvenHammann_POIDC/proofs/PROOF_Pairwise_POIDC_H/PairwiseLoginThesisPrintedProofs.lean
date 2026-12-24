import Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_Pairwise_POIDC_H.Theory
import Distribution.Shared.PairwiseLoginProofCommands

run_cmd PairwiseLoginProofCommands.check true false

namespace Pairwise_POIDC_H

theorem User_Authentication_proof : User_Authentication := pairwiseLogin

end Pairwise_POIDC_H
