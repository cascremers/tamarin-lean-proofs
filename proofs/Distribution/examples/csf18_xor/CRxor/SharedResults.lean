import Distribution.examples.csf18_xor.CRxor.Proofs
import Distribution.examples.csf18_xor.CRxor.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf18_xor.CRxor.Proofs` as statements of Tamarin's trace semantics (D402). -/

/-- `CRXOR.alive` of `examples/csf18-xor/CRxor.spthy`, `examples/features/xor/CRxor.spthy`, `examples/jcs19-xor/CRxor.spthy` holds in Tamarin's trace semantics. -/
theorem CRXOR.alive.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV CRXOR.deep CRXOR.alive.deep :=
  CRXOR.alive.semantics_iff.2 CRXOR.alive_proof
#semantics_holds_axioms CRXOR.alive.holds via CRXOR.alive_proof
