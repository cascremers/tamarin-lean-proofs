import Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK_Lowe.ReplayModel
import Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK_Lowe.DenningSaccoLoweTicketInvariant
import Tamarin.Proofs.Restrictions

namespace Denning_Sacco_Lowe_SK

/-- A secret session key remains unknown unless one of the two peers is compromised. -/
theorem secrecy_proof : secrecy :=
  DenningSaccoLoweTickets.session_key_secrecy.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end Denning_Sacco_Lowe_SK
