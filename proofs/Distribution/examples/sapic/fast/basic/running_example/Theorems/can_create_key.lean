import Distribution.examples.sapic.fast.basic.running_example.Replay.can_create_key
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `RunningExample.can_create_key` of `examples/sapic/fast/basic/running-example.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.running_example.can_create_key.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.RunningExample.deep _root_.RunningExample.can_create_key.deep :=
  RunningExample.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.running_example.can_create_key.holds via RunningExample.Replay.proof
