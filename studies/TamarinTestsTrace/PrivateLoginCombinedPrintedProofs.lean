import TamarinTestsTrace.ThesisPOIDCCMBPrinted
import TamarinTestsTrace.PrivateLoginProofCommands

run_cmd PrivateLoginProofCommands.check true true .combined

namespace POIDC_CMB

theorem User_Authentication_proof : User_Authentication := privateLogin

end POIDC_CMB
