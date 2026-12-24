import Distribution.examples.features.auto_sources.spore.WooLam_Pi_f.ReplayModel
import Distribution.examples.features.auto_sources.spore.WooLam_Pi_f.WooLamPiIff
import Distribution.examples.features.auto_sources.spore.WooLam_Pi_f.WooLamPiResponderAgreementOrigin
import Tamarin.Proofs.Restrictions

namespace WooLamChecked

theorem agreement_B_checked : Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep agreement_B.deep :=
  agreement_B.semantics_iff.2 matched_B

end WooLamChecked

namespace WooLamPi_f

theorem agreement_B_proof : agreement_B :=
  WooLamChecked.agreement_B_checked.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end WooLamPi_f
