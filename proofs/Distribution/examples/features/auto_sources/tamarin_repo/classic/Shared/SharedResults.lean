import Distribution.examples.features.auto_sources.tamarin_repo.classic.Shared.BeyondNSLPK3UntaggedNoSLProofs
import Distribution.examples.features.auto_sources.tamarin_repo.classic.Shared.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.features.auto_sources.tamarin_repo.classic.Shared.BeyondNSLPK3UntaggedNoSLProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `NSLPK3_untagged.nonce_secrecy` of `examples/features/auto-sources/tamarin-repo/classic/NSLPK3_untagged-without-SL-manual.spthy`, `examples/features/auto-sources/tamarin-repo/classic/NSLPK3_untagged-without-SL.spthy` holds in Tamarin's trace semantics. -/
theorem NSLPK3_untagged.nonce_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV NSLPK3_untagged.deep NSLPK3_untagged.nonce_secrecy.deep :=
  NSLPK3_untagged.nonce_secrecy.semantics_iff.2 NSLPK3_untagged.nonce_secrecy_proof
#semantics_holds_axioms NSLPK3_untagged.nonce_secrecy.holds via NSLPK3_untagged.nonce_secrecy_proof
