import Distribution.examples.features.auto_sources.spore.Otway_Rees.OtwayReesSecrecyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Otway_Rees.Secrecy` of `examples/features/auto-sources/spore/Otway-Rees.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Otway_Rees.Secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Otway_Rees.deep _root_.Otway_Rees.Secrecy.deep :=
  Otway_Rees.Secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Otway_Rees.Secrecy.holds via Otway_Rees.Secrecy_proof
