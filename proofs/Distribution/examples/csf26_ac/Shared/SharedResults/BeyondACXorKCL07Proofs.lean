import Distribution.examples.csf26_ac.Shared.BeyondACXorKCL07Proofs
import Distribution.examples.csf26_ac.Shared.Correspondence.BeyondACXorKCL07
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf26_ac.Shared.BeyondACXorKCL07Proofs` as statements of Tamarin's trace semantics (D402). -/

/-- `KCL07.recentalive_tag` of `examples/csf26-ac/fast/KCL07.spthy`, `examples/csf26-ac/jcs19-xor-UD/KCL07.spthy` holds in Tamarin's trace semantics. -/
theorem KCL07.recentalive_tag.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV KCL07.deep KCL07.recentalive_tag.deep :=
  KCL07.recentalive_tag.semantics_iff.2 KCL07.recentalive_tag_proof
#semantics_holds_axioms KCL07.recentalive_tag.holds via KCL07.recentalive_tag_proof
