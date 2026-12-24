import Distribution.examples.features.xor.obsolete.KCL07desired.KCL07DesiredExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `KCL07desired.executablesimplifiedsearch` of `examples/features/xor/obsolete/KCL07desired.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.obsolete.KCL07desired.executablesimplifiedsearch.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.KCL07desired.deep _root_.KCL07desired.executablesimplifiedsearch.deep :=
  KCL07desired.Replay.executablesimplifiedsearch_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.obsolete.KCL07desired.executablesimplifiedsearch.holds via KCL07desired.Replay.executablesimplifiedsearch_proof
