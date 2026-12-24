import Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK.ReplayModel
import Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK.DenningSaccoForwardedTickets
import Tamarin.Proofs.Restrictions

namespace Denning_Sacco_SK

theorem noninjectiveagreement_B_proof : noninjectiveagreement_B :=
  DenningSaccoForwarding.responder_agreement.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end Denning_Sacco_SK
