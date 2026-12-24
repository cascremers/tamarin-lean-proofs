import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.ReplayModel
import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.WideMouthedFrogIff
import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.WideMouthedFrogServerAgreementOrigin
import Tamarin.Proofs.Restrictions

namespace FrogChecked

theorem agreement_S_checked : Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep agreement_S.deep :=
  agreement_S.semantics_iff.2 matched_S

end FrogChecked

namespace WmFrog

theorem agreement_S_proof : agreement_S :=
  FrogChecked.agreement_S_checked.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end WmFrog
