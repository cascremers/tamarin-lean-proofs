import Distribution.examples.loops.Minimal_Loop_Example.Proofs
import Distribution.examples.loops.Minimal_Loop_Example.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Minimal_Loop_Example.Start_before_Stop` of `examples/loops/Minimal_Loop_Example.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.loops.Minimal_Loop_Example.Start_before_Stop.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Minimal_Loop_Example.deep _root_.Minimal_Loop_Example.Start_before_Stop.deep :=
  Minimal_Loop_Example.Start_before_Stop.semantics_iff.2 Minimal_Loop_Example.Start_before_Stop_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.loops.Minimal_Loop_Example.Start_before_Stop.holds via Minimal_Loop_Example.Start_before_Stop_proof
