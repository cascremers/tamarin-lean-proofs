import Distribution.examples.sapic.fast.basic.operator_precedence_5.Proofs
import Generated.Correspondence.Distribution.examples.sapic.fast.basic.operator_precedence_5.Theory
import TamarinDyLean.SemanticsHolds

/-- `OperatorPrecedenceLetTriple.second_process_covered` of `examples/sapic/fast/basic/operator-precedence-5.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.operator_precedence_5.second_process_covered.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OperatorPrecedenceLetTriple.deep _root_.OperatorPrecedenceLetTriple.second_process_covered.deep :=
  OperatorPrecedenceLetTriple.second_process_covered.semantics_iff.2 OperatorPrecedenceLetTriple.second_process_covered_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.operator_precedence_5.second_process_covered.holds via OperatorPrecedenceLetTriple.second_process_covered_proof
