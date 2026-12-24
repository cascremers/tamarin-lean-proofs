import Distribution.examples.loops.Axioms_and_Induction.Replay.NoStep_without_induction
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Axioms_and_Induction.NoStep_without_induction` of `examples/loops/Axioms_and_Induction.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.loops.Axioms_and_Induction.NoStep_without_induction.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Axioms_and_Induction.deep _root_.Axioms_and_Induction.NoStep_without_induction.deep :=
  Axioms_and_Induction.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.loops.Axioms_and_Induction.NoStep_without_induction.fails via Axioms_and_Induction.Replay.refutation
