import Distribution.examples.features.heuristic.OracleRanking.Replay.default
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OracleRanking.default` of `examples/features/heuristic/OracleRanking.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.heuristic.OracleRanking.default.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OracleRanking.deep _root_.OracleRanking.default.deep :=
  OracleRanking.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.heuristic.OracleRanking.default.holds via OracleRanking.Replay.proof
