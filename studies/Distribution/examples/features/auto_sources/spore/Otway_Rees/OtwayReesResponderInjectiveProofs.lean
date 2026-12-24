import Distribution.examples.features.auto_sources.spore.Otway_Rees.ReplayModel
import Distribution.examples.features.auto_sources.spore.Otway_Rees.OtwayReesIff
import Distribution.examples.features.auto_sources.spore.Otway_Rees.OtwayReesResponderInjectiveOrigin
import Tamarin.Proofs.Restrictions

namespace OtwayChecked

theorem injectiveagreement_B_checked : Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep injectiveagreement_B.deep :=
  injectiveagreement_B.semantics_iff.2 ResponderUniqueness.authenticated

end OtwayChecked

namespace Otway_Rees

theorem injectiveagreement_B_proof : injectiveagreement_B :=
  OtwayChecked.injectiveagreement_B_checked.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end Otway_Rees
