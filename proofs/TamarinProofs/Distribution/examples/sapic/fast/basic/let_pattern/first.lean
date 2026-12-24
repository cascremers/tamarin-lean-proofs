import Distribution.examples.sapic.fast.basic.let_pattern.Proofs
import Generated.Correspondence.Distribution.examples.sapic.fast.basic.let_pattern.Theory
import TamarinDyLean.SemanticsHolds

/-- `PatternMatchLet.first` of `examples/sapic/fast/basic/let_pattern.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.let_pattern.first.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PatternMatchLet.deep _root_.PatternMatchLet.first.deep :=
  PatternMatchLet.first.semantics_iff.2 PatternMatchLet.first_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.let_pattern.first.holds via PatternMatchLet.first_proof
