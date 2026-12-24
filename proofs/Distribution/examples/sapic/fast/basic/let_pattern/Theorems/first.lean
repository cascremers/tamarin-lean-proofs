import Distribution.examples.sapic.fast.basic.let_pattern.Proofs
import Distribution.examples.sapic.fast.basic.let_pattern.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PatternMatchLet.first` of `examples/sapic/fast/basic/let_pattern.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.let_pattern.first.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PatternMatchLet.deep _root_.PatternMatchLet.first.deep :=
  PatternMatchLet.first.semantics_iff.2 PatternMatchLet.first_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.let_pattern.first.holds via PatternMatchLet.first_proof
