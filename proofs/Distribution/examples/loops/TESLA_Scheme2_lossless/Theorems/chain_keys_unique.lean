import Distribution.examples.loops.TESLA_Scheme2_lossless.TeslaScheme2Proofs
import Distribution.examples.loops.TESLA_Scheme2_lossless.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TESLA_Scheme2_lossless.chain_keys_unique` of `examples/loops/TESLA_Scheme2_lossless.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.loops.TESLA_Scheme2_lossless.chain_keys_unique.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TESLA_Scheme2_lossless.deep _root_.TESLA_Scheme2_lossless.chain_keys_unique.deep :=
  TESLA_Scheme2_lossless.chain_keys_unique.semantics_iff.2 TESLA_Scheme2_lossless.chain_keys_unique_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.loops.TESLA_Scheme2_lossless.chain_keys_unique.holds via TESLA_Scheme2_lossless.chain_keys_unique_proof
