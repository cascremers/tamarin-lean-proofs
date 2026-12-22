import TamarinCorpus.examples.thesis_SvenHammann_POIDC.POIDC_enc_A
import TamarinTestsTrace.PrivateLoginProofCommands

run_cmd PrivateLoginProofCommands.check false true .aggregator

namespace POIDC_enc_A

theorem User_Authentication_proof : User_Authentication := privateLogin

end POIDC_enc_A
