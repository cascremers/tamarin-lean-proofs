import Distribution.examples.sapic.fast.basic.running_example.Replay.can_obtain_wrapping
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `RunningExample.can_obtain_wrapping` of `examples/sapic/fast/basic/running-example.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.running_example.can_obtain_wrapping.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.RunningExample.deep _root_.RunningExample.can_obtain_wrapping.deep :=
  RunningExample.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.running_example.can_obtain_wrapping.holds via RunningExample.Replay.proof
