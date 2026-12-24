import Distribution.examples.csf26_ac.fast.chaum_offline_anonymity.Theory
import Distribution.examples.csf26_ac.Shared.ChaumUserXorMinting
import Tamarin.Proofs.Restrictions

namespace Chaum_Offline_Anonymity

theorem coins_proof : coins :=
  ChaumUserXorWitness.minted_coins.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end Chaum_Offline_Anonymity
