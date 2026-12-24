import Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_POIDC_enc_U.Theory
import ProofReuse.POIDC.PrivateLogin

run_cmd PrivateLoginProofCommands.check true true .user

namespace POIDC_enc_U

theorem User_Authentication_proof : User_Authentication := privateLogin

end POIDC_enc_U
