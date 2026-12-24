import Distribution.examples.features.macros.MacroTestWithOracleRanking.Replay.oracle2
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OracleRanking.oracle2` of `examples/features/macros/MacroTestWithOracleRanking.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.macros.MacroTestWithOracleRanking.oracle2.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OracleRanking.deep _root_.OracleRanking.oracle2.deep :=
  OracleRanking.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.macros.MacroTestWithOracleRanking.oracle2.holds via OracleRanking.Replay.proof
