import Distribution.examples.features.auto_sources.spore.Otway_Rees.ReplayModel
import Distribution.examples.features.auto_sources.spore.Otway_Rees.OtwayReesIff
import Distribution.examples.features.auto_sources.spore.Otway_Rees.OtwayReesServerAgreementOrigin
import Tamarin.Proofs.Restrictions

namespace OtwayChecked

theorem agreement_S_checked : Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep agreement_S.deep :=
  agreement_S.semantics_iff.2 matched_S

end OtwayChecked

namespace Otway_Rees

theorem agreement_S_proof : agreement_S :=
  OtwayChecked.agreement_S_checked.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end Otway_Rees
