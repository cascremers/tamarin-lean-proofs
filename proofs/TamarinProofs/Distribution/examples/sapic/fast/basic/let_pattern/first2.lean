import Distribution.examples.sapic.fast.basic.let_pattern.Proofs
import Generated.Correspondence.Distribution.examples.sapic.fast.basic.let_pattern.Theory
import TamarinDyLean.SemanticsHolds

/-- `PatternMatchLet.first2` of `examples/sapic/fast/basic/let_pattern.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.let_pattern.first2.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PatternMatchLet.deep _root_.PatternMatchLet.first2.deep :=
  PatternMatchLet.first2.semantics_iff.2 PatternMatchLet.first2_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.let_pattern.first2.holds via PatternMatchLet.first2_proof
