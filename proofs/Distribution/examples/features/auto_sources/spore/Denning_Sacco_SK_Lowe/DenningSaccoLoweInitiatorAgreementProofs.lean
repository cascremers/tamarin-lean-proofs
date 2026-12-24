import Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK_Lowe.ReplayModel
import Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK_Lowe.DenningSaccoLoweAuthenticationIff
import Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK_Lowe.DenningSaccoLoweInitiatorOrigin
import Tamarin.Proofs.Restrictions

namespace DenningSaccoLoweAuth

theorem noninjectiveagreement_A_checked : Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep noninjectiveagreement_A.deep :=
  noninjectiveagreement_A.semantics_iff.2 matched_A

end DenningSaccoLoweAuth

namespace Denning_Sacco_Lowe_SK

theorem noninjectiveagreement_A_proof : noninjectiveagreement_A :=
  DenningSaccoLoweAuth.noninjectiveagreement_A_checked.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end Denning_Sacco_Lowe_SK
