import Distribution.examples.sapic.fast.basic.operator_precedence_1.Replay.semicolon_binds_stronger_than_parallel
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OperatorPrecedencePar.semicolon_binds_stronger_than_parallel` of `examples/sapic/fast/basic/operator-precedence-1.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.operator_precedence_1.semicolon_binds_stronger_than_parallel.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OperatorPrecedencePar.deep _root_.OperatorPrecedencePar.semicolon_binds_stronger_than_parallel.deep :=
  OperatorPrecedencePar.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.operator_precedence_1.semicolon_binds_stronger_than_parallel.holds via OperatorPrecedencePar.Replay.proof
