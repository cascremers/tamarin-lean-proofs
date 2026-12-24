import Distribution.examples.features.auto_sources.spore.Nssk.NsskSecrecyProofs
import Distribution.examples.features.auto_sources.spore.Nssk.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Nssk.Secrecy` of `examples/features/auto-sources/spore/Nssk.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Nssk.Secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Nssk.deep _root_.Nssk.Secrecy.deep :=
  Nssk.Secrecy.semantics_iff.2 Nssk.Secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Nssk.Secrecy.holds via Nssk.Secrecy_proof
