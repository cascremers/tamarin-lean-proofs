import Distribution.examples.features.auto_sources.spore.Nssk.BeyondNsskAutoSrcProofs
import Distribution.examples.features.auto_sources.spore.Nssk.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Nssk.executability` of `examples/features/auto-sources/spore/Nssk.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Nssk.executability.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Nssk.deep _root_.Nssk.executability.deep :=
  Nssk.executability.semantics_iff.2 Nssk.executability_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Nssk.executability.holds via Nssk.executability_proof
