import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.WideMouthedFrogResponderAgreementProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WmFrog.agreement_B` of `examples/features/auto-sources/spore/Wide_Mouthed_Frog.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.agreement_B.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WmFrog.deep _root_.WmFrog.agreement_B.deep :=
  WmFrog.agreement_B_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.agreement_B.holds via WmFrog.agreement_B_proof
