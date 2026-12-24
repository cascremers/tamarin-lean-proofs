import Distribution.examples.features.auto_sources.spore.Nssk_amended.NsskAmendedSecrecyProofs
import Distribution.examples.features.auto_sources.spore.Nssk_amended.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Nssk_amended.Secrecy` of `examples/features/auto-sources/spore/Nssk_amended.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Nssk_amended.Secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Nssk_amended.deep _root_.Nssk_amended.Secrecy.deep :=
  Nssk_amended.Secrecy.semantics_iff.2 Nssk_amended.Secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Nssk_amended.Secrecy.holds via Nssk_amended.Secrecy_proof
