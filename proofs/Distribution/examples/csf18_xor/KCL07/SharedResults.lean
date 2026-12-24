import Distribution.examples.csf18_xor.KCL07.Proofs
import Distribution.examples.csf18_xor.KCL07.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf18_xor.KCL07.Proofs` as statements of Tamarin's trace semantics (D402). -/

/-- `KCL07.recentalive_tag` of `examples/csf18-xor/KCL07.spthy`, `examples/features/xor/KCL07.spthy`, `examples/jcs19-xor/KCL07.spthy` holds in Tamarin's trace semantics. -/
theorem KCL07.recentalive_tag.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV KCL07.deep KCL07.recentalive_tag.deep :=
  KCL07.recentalive_tag.semantics_iff.2 KCL07.recentalive_tag_proof
#semantics_holds_axioms KCL07.recentalive_tag.holds via KCL07.recentalive_tag_proof
