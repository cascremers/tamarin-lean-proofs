import Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_POIDC_enc_A.Theory
import Distribution.Shared.PrivateLoginProofCommands

run_cmd PrivateLoginProofCommands.check true true .aggregator

namespace POIDC_enc_A

theorem User_Authentication_proof : User_Authentication := privateLogin

end POIDC_enc_A
