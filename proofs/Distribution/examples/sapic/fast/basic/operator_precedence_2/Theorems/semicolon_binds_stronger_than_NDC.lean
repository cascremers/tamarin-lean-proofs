import Distribution.examples.sapic.fast.basic.operator_precedence_2.Replay.semicolon_binds_stronger_than_NDC
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OperatorPrecedenceNDC.semicolon_binds_stronger_than_NDC` of `examples/sapic/fast/basic/operator-precedence-2.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.operator_precedence_2.semicolon_binds_stronger_than_NDC.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OperatorPrecedenceNDC.deep _root_.OperatorPrecedenceNDC.semicolon_binds_stronger_than_NDC.deep :=
  OperatorPrecedenceNDC.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.operator_precedence_2.semicolon_binds_stronger_than_NDC.holds via OperatorPrecedenceNDC.Replay.proof
