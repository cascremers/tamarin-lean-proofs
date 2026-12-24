import Distribution.examples.sapic.fast.basic.operator_precedence_3.Replay.elseIsResolvedInnerFirst
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OperatorPrecedenceLookup.elseIsResolvedInnerFirst` of `examples/sapic/fast/basic/operator-precedence-3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.operator_precedence_3.elseIsResolvedInnerFirst.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OperatorPrecedenceLookup.deep _root_.OperatorPrecedenceLookup.elseIsResolvedInnerFirst.deep :=
  OperatorPrecedenceLookup.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.operator_precedence_3.elseIsResolvedInnerFirst.holds via OperatorPrecedenceLookup.Replay.proof
