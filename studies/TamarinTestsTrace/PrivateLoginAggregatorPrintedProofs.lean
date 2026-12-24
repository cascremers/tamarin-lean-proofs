import TamarinTestsTrace.ThesisPOIDCencAPrinted
import TamarinTestsTrace.PrivateLoginProofCommands

run_cmd PrivateLoginProofCommands.check true true .aggregator

namespace POIDC_enc_A

theorem User_Authentication_proof : User_Authentication := privateLogin

end POIDC_enc_A
