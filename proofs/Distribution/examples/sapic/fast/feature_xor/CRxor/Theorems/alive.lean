import Distribution.examples.sapic.fast.feature_xor.CRxor.Proofs
import Distribution.examples.sapic.fast.feature_xor.CRxor.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CRXOR.alive` of `examples/sapic/fast/feature-xor/CRxor.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_xor.CRxor.alive.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CRXOR.deep _root_.CRXOR.alive.deep :=
  CRXOR.alive.semantics_iff.2 CRXOR.alive_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_xor.CRxor.alive.holds via CRXOR.alive_proof
