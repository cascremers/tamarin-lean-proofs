import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.WideMouthedFrogLoweInitiatorInjectiveProofs
import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WmFrogLowe.injectiveagreement_A` of `examples/features/auto-sources/spore/Wide_Mouthed_Frog_Lowe.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.injectiveagreement_A.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WmFrogLowe.deep _root_.WmFrogLowe.injectiveagreement_A.deep :=
  WmFrogLowe.injectiveagreement_A.semantics_iff.2 WmFrogLowe.injectiveagreement_A_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.injectiveagreement_A.holds via WmFrogLowe.injectiveagreement_A_proof
