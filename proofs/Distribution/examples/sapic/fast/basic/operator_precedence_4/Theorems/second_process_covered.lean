import Distribution.examples.sapic.fast.basic.operator_precedence_4.Proofs
import Distribution.examples.sapic.fast.basic.operator_precedence_4.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OperatorPrecedenceLet.second_process_covered` of `examples/sapic/fast/basic/operator-precedence-4.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.operator_precedence_4.second_process_covered.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OperatorPrecedenceLet.deep _root_.OperatorPrecedenceLet.second_process_covered.deep :=
  OperatorPrecedenceLet.second_process_covered.semantics_iff.2 OperatorPrecedenceLet.second_process_covered_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.operator_precedence_4.second_process_covered.holds via OperatorPrecedenceLet.second_process_covered_proof
