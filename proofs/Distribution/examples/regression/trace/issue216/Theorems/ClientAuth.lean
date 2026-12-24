import Distribution.examples.regression.trace.issue216.Replay.ClientAuth
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CTA.ClientAuth` of `examples/regression/trace/issue216.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.issue216.ClientAuth.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CTA.deep _root_.CTA.ClientAuth.deep :=
  CTA.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.issue216.ClientAuth.holds via CTA.Replay.proof
