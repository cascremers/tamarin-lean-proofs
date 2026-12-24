import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.WideMouthedFrogSecrecyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WmFrog.Secrecy` of `examples/features/auto-sources/spore/Wide_Mouthed_Frog.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.Secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WmFrog.deep _root_.WmFrog.Secrecy.deep :=
  WmFrog.Secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.Secrecy.holds via WmFrog.Secrecy_proof
