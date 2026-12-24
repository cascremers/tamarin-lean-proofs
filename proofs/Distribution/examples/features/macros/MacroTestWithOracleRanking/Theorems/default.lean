import Distribution.examples.features.macros.MacroTestWithOracleRanking.Replay.default
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OracleRanking.default` of `examples/features/macros/MacroTestWithOracleRanking.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.macros.MacroTestWithOracleRanking.default.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OracleRanking.deep _root_.OracleRanking.default.deep :=
  OracleRanking.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.macros.MacroTestWithOracleRanking.default.holds via OracleRanking.Replay.proof
