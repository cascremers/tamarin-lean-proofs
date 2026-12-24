import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.ReplayModel
import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.WideMouthedFrogIff
import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.WideMouthedFrogResponderAgreementOrigin
import Tamarin.Proofs.Restrictions

namespace FrogChecked

theorem agreement_B_checked : Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep agreement_B.deep :=
  agreement_B.semantics_iff.2 matched_B

end FrogChecked

namespace WmFrog

theorem agreement_B_proof : agreement_B :=
  FrogChecked.agreement_B_checked.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end WmFrog
