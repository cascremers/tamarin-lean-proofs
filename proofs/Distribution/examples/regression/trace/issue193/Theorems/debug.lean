import Distribution.examples.regression.trace.issue193.Replay.debug
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `RevealingSignatures.debug` of `examples/regression/trace/issue193.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.issue193.debug.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.RevealingSignatures.deep _root_.RevealingSignatures.debug.deep :=
  RevealingSignatures.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.issue193.debug.holds via RevealingSignatures.Replay.proof
