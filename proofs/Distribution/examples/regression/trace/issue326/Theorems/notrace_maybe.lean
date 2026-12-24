import Distribution.examples.regression.trace.issue326.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MINIMAL.notrace_maybe` of `examples/regression/trace/issue326.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.issue326.notrace_maybe.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MINIMAL.deep _root_.MINIMAL.notrace_maybe.deep :=
  MINIMAL.notrace_maybe_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.issue326.notrace_maybe.fails via MINIMAL.notrace_maybe_refutation
