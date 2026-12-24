import Distribution.examples.features.auto_sources.spore.Otway_Rees.ReplayModel
import Distribution.examples.features.auto_sources.spore.Otway_Rees.OtwayReesIff
import Distribution.examples.features.auto_sources.spore.Otway_Rees.OtwayReesResponderAgreementOrigin
import Tamarin.Proofs.Restrictions

namespace OtwayChecked

theorem agreement_B_checked : Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep agreement_B.deep :=
  agreement_B.semantics_iff.2 matched_B

end OtwayChecked

namespace Otway_Rees

theorem agreement_B_proof : agreement_B :=
  OtwayChecked.agreement_B_checked.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end Otway_Rees
