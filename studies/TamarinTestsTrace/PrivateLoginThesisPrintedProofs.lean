import TamarinTestsTrace.ThesisPOIDCHPrinted
import TamarinTestsTrace.PrivateLoginProofCommands

run_cmd PrivateLoginProofCommands.check true true

namespace POIDC_H

theorem User_Authentication_proof : User_Authentication := privateLogin

end POIDC_H
