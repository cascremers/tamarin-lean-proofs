import Distribution.examples.regression.trace.seqdfsneeded.Proofs
import Distribution.examples.regression.trace.seqdfsneeded.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `seqdfsneeded.slow` of `examples/regression/trace/seqdfsneeded.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.seqdfsneeded.slow.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.seqdfsneeded.deep _root_.seqdfsneeded.slow.deep :=
  seqdfsneeded.slow.semantics_iff.2 seqdfsneeded.slow_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.seqdfsneeded.slow.holds via seqdfsneeded.slow_proof
