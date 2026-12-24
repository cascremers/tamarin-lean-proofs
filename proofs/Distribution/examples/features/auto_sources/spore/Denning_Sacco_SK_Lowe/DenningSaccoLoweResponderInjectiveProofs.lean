import Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK_Lowe.ReplayModel
import Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK_Lowe.DenningSaccoLoweResponderAgreementProofs
import Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK_Lowe.DenningSaccoLoweUniqueChallenge

namespace DenningSaccoLoweAuth.ResponderUniqueness

theorem checked : Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep injectiveagreement_B.deep :=
  injectiveagreement_B.semantics_iff.2 authenticated

end DenningSaccoLoweAuth.ResponderUniqueness

namespace Denning_Sacco_Lowe_SK

theorem injectiveagreement_B_proof : injectiveagreement_B :=
  DenningSaccoLoweAuth.ResponderUniqueness.checked.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end Denning_Sacco_Lowe_SK
