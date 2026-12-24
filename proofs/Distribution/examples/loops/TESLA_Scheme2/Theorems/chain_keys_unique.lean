import Distribution.examples.loops.TESLA_Scheme2.TeslaFullChainKeysUniqueProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TESLA_Scheme2.chain_keys_unique` of `examples/loops/TESLA_Scheme2.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.loops.TESLA_Scheme2.chain_keys_unique.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TESLA_Scheme2.deep _root_.TESLA_Scheme2.chain_keys_unique.deep :=
  TESLA_Scheme2.DyLean.chain_keys_unique_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.loops.TESLA_Scheme2.chain_keys_unique.holds via TESLA_Scheme2.DyLean.chain_keys_unique_proof
