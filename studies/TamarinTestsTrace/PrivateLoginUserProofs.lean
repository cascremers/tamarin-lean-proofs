import TamarinCorpus.examples.thesis_SvenHammann_POIDC.POIDC_enc_U
import TamarinTestsTrace.PrivateLoginProofCommands

run_cmd PrivateLoginProofCommands.check false true .user

namespace POIDC_enc_U

theorem User_Authentication_proof : User_Authentication := privateLogin

end POIDC_enc_U
