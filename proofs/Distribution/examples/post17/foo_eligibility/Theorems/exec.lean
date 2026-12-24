import Distribution.examples.post17.foo_eligibility.Replay.exec
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `FOO_Eligibility.exec` of `examples/post17/foo_eligibility.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.post17.foo_eligibility.exec.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.FOO_Eligibility.deep _root_.FOO_Eligibility.exec.deep :=
  FOO_Eligibility.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.post17.foo_eligibility.exec.holds via FOO_Eligibility.Replay.proof
