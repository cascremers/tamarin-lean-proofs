import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.WideMouthedFrogLoweServerAgreementProofs
import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WmFrogLowe.agreement_S` of `examples/features/auto-sources/spore/Wide_Mouthed_Frog_Lowe.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.agreement_S.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WmFrogLowe.deep _root_.WmFrogLowe.agreement_S.deep :=
  WmFrogLowe.agreement_S.semantics_iff.2 WmFrogLowe.agreement_S_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.agreement_S.holds via WmFrogLowe.agreement_S_proof
