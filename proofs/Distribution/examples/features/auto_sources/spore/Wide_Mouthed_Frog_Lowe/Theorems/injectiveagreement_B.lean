import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.WideMouthedFrogLoweResponderInjectiveProofs
import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WmFrogLowe.injectiveagreement_B` of `examples/features/auto-sources/spore/Wide_Mouthed_Frog_Lowe.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.injectiveagreement_B.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WmFrogLowe.deep _root_.WmFrogLowe.injectiveagreement_B.deep :=
  WmFrogLowe.injectiveagreement_B.semantics_iff.2 WmFrogLowe.injectiveagreement_B_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.injectiveagreement_B.holds via WmFrogLowe.injectiveagreement_B_proof
