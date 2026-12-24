import Distribution.examples.features.heuristic.OracleRanking.Replay.oracle1
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OracleRanking.oracle1` of `examples/features/heuristic/OracleRanking.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.heuristic.OracleRanking.oracle1.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OracleRanking.deep _root_.OracleRanking.oracle1.deep :=
  OracleRanking.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.heuristic.OracleRanking.oracle1.holds via OracleRanking.Replay.proof
