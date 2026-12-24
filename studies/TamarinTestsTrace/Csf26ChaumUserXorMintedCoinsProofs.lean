import TamarinTestsTrace.Csf26ChaumOfflineAnonymity
import TamarinTestsTrace.ChaumUserXorMinting
import Tamarin.Proofs.Restrictions

namespace Chaum_Offline_Anonymity

theorem coins_proof : coins :=
  ChaumUserXorWitness.minted_coins.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end Chaum_Offline_Anonymity
