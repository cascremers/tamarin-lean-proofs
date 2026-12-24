import Distribution.examples.sapic.fast.statVerifLeftRight.stateverif_left_right.Replay.reachability_left
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `StatVerifSecurityDevice.reachability_left` of `examples/sapic/fast/statVerifLeftRight/stateverif_left_right.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.statVerifLeftRight.stateverif_left_right.reachability_left.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.StatVerifSecurityDevice.deep _root_.StatVerifSecurityDevice.reachability_left.deep :=
  StatVerifSecurityDevice.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.statVerifLeftRight.stateverif_left_right.reachability_left.holds via StatVerifSecurityDevice.Replay.proof
