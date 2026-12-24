import Distribution.examples.loops.Minimal_HashChain.Proofs
import Distribution.examples.loops.Minimal_HashChain.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Minimal_HashChain.Helper_Loop_and_success` of `examples/loops/Minimal_HashChain.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.loops.Minimal_HashChain.Helper_Loop_and_success.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Minimal_HashChain.deep _root_.Minimal_HashChain.Helper_Loop_and_success.deep :=
  Minimal_HashChain.Helper_Loop_and_success.semantics_iff.2 Minimal_HashChain.Helper_Loop_and_success_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.loops.Minimal_HashChain.Helper_Loop_and_success.holds via Minimal_HashChain.Helper_Loop_and_success_proof
