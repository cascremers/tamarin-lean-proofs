import Distribution.examples.features.auto_sources.spore.Yahalom_BAN.ReplayModel
import Distribution.examples.features.auto_sources.spore.Yahalom_BAN.YahalomBanKeyInvariant
import Tamarin.Proofs.Restrictions

namespace Yahalom_BAN

theorem secrecy_proof : secrecy :=
  YahalomBanTickets.session_key_secrecy.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end Yahalom_BAN
