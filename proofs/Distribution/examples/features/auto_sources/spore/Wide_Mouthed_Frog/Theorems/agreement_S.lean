import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.WideMouthedFrogServerAgreementProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WmFrog.agreement_S` of `examples/features/auto-sources/spore/Wide_Mouthed_Frog.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.agreement_S.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WmFrog.deep _root_.WmFrog.agreement_S.deep :=
  WmFrog.agreement_S_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.agreement_S.holds via WmFrog.agreement_S_proof
