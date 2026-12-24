import TamarinTestsTrace.ThesisPOIDCencUPrinted
import TamarinTestsTrace.PrivateLoginProofCommands

run_cmd PrivateLoginProofCommands.check true true .user

namespace POIDC_enc_U

theorem User_Authentication_proof : User_Authentication := privateLogin

end POIDC_enc_U
