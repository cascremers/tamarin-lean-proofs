import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.ReplayModel
import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.WideMouthedFrogIff
import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.WideMouthedFrogSecrecyOrigin
import Tamarin.Proofs.Restrictions

namespace FrogChecked

theorem Secrecy_checked : Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep Secrecy.deep :=
  Secrecy.semantics_iff.2 confidential

end FrogChecked

namespace WmFrog

theorem Secrecy_proof : Secrecy :=
  FrogChecked.Secrecy_checked.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end WmFrog
