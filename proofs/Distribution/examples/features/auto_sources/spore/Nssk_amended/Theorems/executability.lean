import Distribution.examples.features.auto_sources.spore.Nssk_amended.BeyondNsskAmendedAutoSrcProofs
import Distribution.examples.features.auto_sources.spore.Nssk_amended.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Nssk_amended.executability` of `examples/features/auto-sources/spore/Nssk_amended.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Nssk_amended.executability.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Nssk_amended.deep _root_.Nssk_amended.executability.deep :=
  Nssk_amended.executability.semantics_iff.2 Nssk_amended.executability_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Nssk_amended.executability.holds via Nssk_amended.executability_proof
