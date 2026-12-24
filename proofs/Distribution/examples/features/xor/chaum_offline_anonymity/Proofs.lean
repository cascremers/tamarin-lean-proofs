import Distribution.examples.features.xor.chaum_offline_anonymity.ReplayModel
import Distribution.Shared.Chaum.Minting
import Tamarin.Proofs.Restrictions

namespace Chaum_Offline_Anonymity

/-- Each coin accepted with a customer's blinding factor was minted with that factor. -/
theorem coins_proof : coins :=
  ChaumMintWitness.minted_coins.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end Chaum_Offline_Anonymity
