import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.WideMouthedFrogLoweSecrecyProofs
import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WmFrogLowe.Secrecy` of `examples/features/auto-sources/spore/Wide_Mouthed_Frog_Lowe.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.Secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WmFrogLowe.deep _root_.WmFrogLowe.Secrecy.deep :=
  WmFrogLowe.Secrecy.semantics_iff.2 WmFrogLowe.Secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.Secrecy.holds via WmFrogLowe.Secrecy_proof
