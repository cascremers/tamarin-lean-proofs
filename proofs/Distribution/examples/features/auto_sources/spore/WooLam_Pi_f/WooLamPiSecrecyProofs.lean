import Distribution.examples.features.auto_sources.spore.WooLam_Pi_f.ReplayModel
import Distribution.examples.features.auto_sources.spore.WooLam_Pi_f.WooLamPiIff
import Distribution.examples.features.auto_sources.spore.WooLam_Pi_f.WooLamPiSecrecyOrigin
import Tamarin.Proofs.Restrictions

namespace WooLamChecked

theorem Secrecy_checked : Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep Secrecy.deep :=
  Secrecy.semantics_iff.2 confidential

end WooLamChecked

namespace WooLamPi_f

theorem Secrecy_proof : Secrecy :=
  WooLamChecked.Secrecy_checked.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end WooLamPi_f
