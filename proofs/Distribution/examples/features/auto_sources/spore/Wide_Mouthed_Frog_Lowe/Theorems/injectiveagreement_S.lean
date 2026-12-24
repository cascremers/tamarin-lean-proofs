import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.BeyondWideMouthedFrogLoweAutoSrcProofs
import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WmFrogLowe.injectiveagreement_S` of `examples/features/auto-sources/spore/Wide_Mouthed_Frog_Lowe.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.injectiveagreement_S.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WmFrogLowe.deep _root_.WmFrogLowe.injectiveagreement_S.deep :=
  fun h => WmFrogLowe.injectiveagreement_S_refutation (WmFrogLowe.injectiveagreement_S.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.injectiveagreement_S.fails via WmFrogLowe.injectiveagreement_S_refutation
