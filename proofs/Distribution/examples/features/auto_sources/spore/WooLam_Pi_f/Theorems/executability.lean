import Distribution.examples.features.auto_sources.spore.WooLam_Pi_f.Replay.executability
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WooLamPi_f.executability` of `examples/features/auto-sources/spore/WooLam_Pi_f.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.WooLam_Pi_f.executability.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WooLamPi_f.deep _root_.WooLamPi_f.executability.deep :=
  WooLamPi_f.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.WooLam_Pi_f.executability.holds via WooLamPi_f.Replay.proof
