import Distribution.examples.features.auto_sources.spore.Otway_Rees.ReplayModel
import Distribution.examples.features.auto_sources.spore.Otway_Rees.OtwayReesIff
import Distribution.examples.features.auto_sources.spore.Otway_Rees.OtwayReesInitiatorInjectiveOrigin
import Tamarin.Proofs.Restrictions

namespace OtwayChecked

theorem injectiveagreement_A_checked : Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep injectiveagreement_A.deep :=
  injectiveagreement_A.semantics_iff.2 InitiatorUniqueness.authenticated

end OtwayChecked

namespace Otway_Rees

theorem injectiveagreement_A_proof : injectiveagreement_A :=
  OtwayChecked.injectiveagreement_A_checked.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end Otway_Rees
