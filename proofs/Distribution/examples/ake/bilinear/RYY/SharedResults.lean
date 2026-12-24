import Distribution.examples.ake.bilinear.RYY.Proofs
import Distribution.examples.ake.bilinear.RYY.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.ake.bilinear.RYY.Proofs` as statements of Tamarin's trace semantics (D402). -/

/-- `RYY.key_secrecy_WPFS` of `examples/ake/bilinear/RYY.spthy` holds in Tamarin's trace semantics. -/
theorem RYY.key_secrecy_WPFS.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV RYY.deep RYY.key_secrecy_WPFS.deep :=
  RYY.key_secrecy_WPFS.semantics_iff.2 RYY.key_secrecy_WPFS_proof
#semantics_holds_axioms RYY.key_secrecy_WPFS.holds via RYY.key_secrecy_WPFS_proof
