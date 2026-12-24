import Distribution.examples.loops.Minimal_HashChain.Proofs
import Distribution.examples.loops.Minimal_HashChain.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Minimal_HashChain.Loop_Success_ord` of `examples/loops/Minimal_HashChain.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.loops.Minimal_HashChain.Loop_Success_ord.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Minimal_HashChain.deep _root_.Minimal_HashChain.Loop_Success_ord.deep :=
  Minimal_HashChain.Loop_Success_ord.semantics_iff.2 Minimal_HashChain.Loop_Success_ord_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.loops.Minimal_HashChain.Loop_Success_ord.holds via Minimal_HashChain.Loop_Success_ord_proof
