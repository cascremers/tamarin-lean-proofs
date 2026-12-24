import Distribution.examples.features.auto_sources.spore.Otway_Rees.ReplayModel
import Distribution.examples.features.auto_sources.spore.Otway_Rees.OtwayReesIff
import Distribution.examples.features.auto_sources.spore.Otway_Rees.OtwayReesSecrecyOrigin
import Tamarin.Proofs.Restrictions

namespace OtwayChecked

theorem Secrecy_checked : Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep Secrecy.deep :=
  Secrecy.semantics_iff.2 confidential

end OtwayChecked

namespace Otway_Rees

theorem Secrecy_proof : Secrecy :=
  OtwayChecked.Secrecy_checked.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end Otway_Rees
