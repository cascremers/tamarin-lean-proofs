import Distribution.examples.classic.NSLPK3_untagged.Proofs
import Distribution.examples.classic.NSLPK3_untagged.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.classic.NSLPK3_untagged.Proofs` as statements of Tamarin's trace semantics (D402). -/

/-- `NSLPK3_untagged.nonce_secrecy` of `examples/classic/NSLPK3_untagged.spthy`, `examples/features/auto-sources/tamarin-repo/classic/NSLPK3_untagged.spthy` holds in Tamarin's trace semantics. -/
theorem NSLPK3_untagged.nonce_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV NSLPK3_untagged.deep NSLPK3_untagged.nonce_secrecy.deep :=
  NSLPK3_untagged.nonce_secrecy.semantics_iff.2 NSLPK3_untagged.nonce_secrecy_proof
#semantics_holds_axioms NSLPK3_untagged.nonce_secrecy.holds via NSLPK3_untagged.nonce_secrecy_proof
