import Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK.ReplayModel
import Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK.DenningSaccoTicketInvariant
import Tamarin.Proofs.Restrictions

namespace Denning_Sacco_SK

/-- A secret session key remains unknown unless one of the two peers is compromised. -/
theorem secrecy_proof : secrecy :=
  DenningSaccoTickets.session_key_secrecy.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end Denning_Sacco_SK
