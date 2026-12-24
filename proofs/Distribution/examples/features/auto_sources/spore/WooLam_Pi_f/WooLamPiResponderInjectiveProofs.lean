import Distribution.examples.features.auto_sources.spore.WooLam_Pi_f.ReplayModel
import Distribution.examples.features.auto_sources.spore.WooLam_Pi_f.WooLamPiIff
import Distribution.examples.features.auto_sources.spore.WooLam_Pi_f.WooLamPiResponderInjectiveOrigin
import Tamarin.Proofs.Restrictions

namespace WooLamChecked

theorem injectiveagreement_B_checked : Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep injectiveagreement_B.deep :=
  injectiveagreement_B.semantics_iff.2 ResponderUniqueness.authenticated

end WooLamChecked

namespace WooLamPi_f

theorem injectiveagreement_B_proof : injectiveagreement_B :=
  WooLamChecked.injectiveagreement_B_checked.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end WooLamPi_f
