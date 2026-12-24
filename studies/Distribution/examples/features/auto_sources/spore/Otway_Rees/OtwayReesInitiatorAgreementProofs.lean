import Distribution.examples.features.auto_sources.spore.Otway_Rees.ReplayModel
import Distribution.examples.features.auto_sources.spore.Otway_Rees.OtwayReesIff
import Distribution.examples.features.auto_sources.spore.Otway_Rees.OtwayReesInitiatorAgreementOrigin
import Tamarin.Proofs.Restrictions

namespace OtwayChecked

theorem agreement_A_checked : Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep agreement_A.deep :=
  agreement_A.semantics_iff.2 matched_A

end OtwayChecked

namespace Otway_Rees

theorem agreement_A_proof : agreement_A :=
  OtwayChecked.agreement_A_checked.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end Otway_Rees
