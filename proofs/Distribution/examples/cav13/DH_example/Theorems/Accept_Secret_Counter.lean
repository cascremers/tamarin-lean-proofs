import Distribution.examples.cav13.DH_example.Replay.Accept_Secret_Counter
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ex1.Accept_Secret_Counter` of `examples/cav13/DH_example.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.cav13.DH_example.Accept_Secret_Counter.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ex1.deep _root_.ex1.Accept_Secret_Counter.deep :=
  ex1.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.cav13.DH_example.Accept_Secret_Counter.fails via ex1.Replay.refutation
