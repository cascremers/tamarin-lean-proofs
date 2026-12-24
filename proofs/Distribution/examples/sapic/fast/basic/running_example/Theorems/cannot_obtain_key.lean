import Distribution.examples.sapic.fast.basic.running_example.Proofs
import Distribution.examples.sapic.fast.basic.running_example.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `RunningExample.cannot_obtain_key` of `examples/sapic/fast/basic/running-example.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.running_example.cannot_obtain_key.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.RunningExample.deep _root_.RunningExample.cannot_obtain_key.deep :=
  RunningExample.cannot_obtain_key.semantics_iff.2 RunningExample.cannot_obtain_key_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.running_example.cannot_obtain_key.holds via RunningExample.cannot_obtain_key_proof
