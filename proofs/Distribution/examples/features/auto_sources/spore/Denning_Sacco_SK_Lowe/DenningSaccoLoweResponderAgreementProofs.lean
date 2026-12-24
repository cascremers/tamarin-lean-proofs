import Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK_Lowe.ReplayModel
import Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK_Lowe.DenningSaccoLoweAuthenticationIff
import Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK_Lowe.DenningSaccoLoweResponderOrigin
import Tamarin.Proofs.Restrictions

namespace DenningSaccoLoweAuth

theorem noninjectiveagreement_B_checked : Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep noninjectiveagreement_B.deep :=
  noninjectiveagreement_B.semantics_iff.2 matched_B

end DenningSaccoLoweAuth

namespace Denning_Sacco_Lowe_SK

theorem noninjectiveagreement_B_proof : noninjectiveagreement_B :=
  DenningSaccoLoweAuth.noninjectiveagreement_B_checked.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end Denning_Sacco_Lowe_SK
