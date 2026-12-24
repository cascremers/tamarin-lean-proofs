import Distribution.examples.loops.Axioms_and_Induction.Replay.Exists_test
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Axioms_and_Induction.Exists_test` of `examples/loops/Axioms_and_Induction.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.loops.Axioms_and_Induction.Exists_test.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Axioms_and_Induction.deep _root_.Axioms_and_Induction.Exists_test.deep :=
  Axioms_and_Induction.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.loops.Axioms_and_Induction.Exists_test.holds via Axioms_and_Induction.Replay.proof
