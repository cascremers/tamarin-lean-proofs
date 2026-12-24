import Distribution.examples.loops.Minimal_KeyRenegotiation.Replay.Secret_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `KeyRenegotiation_Minimal.Secret_reachable` of `examples/loops/Minimal_KeyRenegotiation.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.loops.Minimal_KeyRenegotiation.Secret_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.KeyRenegotiation_Minimal.deep _root_.KeyRenegotiation_Minimal.Secret_reachable.deep :=
  KeyRenegotiation_Minimal.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.loops.Minimal_KeyRenegotiation.Secret_reachable.holds via KeyRenegotiation_Minimal.Replay.proof
