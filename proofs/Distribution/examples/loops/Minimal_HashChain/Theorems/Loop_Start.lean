import Distribution.examples.loops.Minimal_HashChain.Proofs
import Distribution.examples.loops.Minimal_HashChain.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Minimal_HashChain.Loop_Start` of `examples/loops/Minimal_HashChain.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.loops.Minimal_HashChain.Loop_Start.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Minimal_HashChain.deep _root_.Minimal_HashChain.Loop_Start.deep :=
  Minimal_HashChain.Loop_Start.semantics_iff.2 Minimal_HashChain.Loop_Start_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.loops.Minimal_HashChain.Loop_Start.holds via Minimal_HashChain.Loop_Start_proof
