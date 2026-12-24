import Distribution.examples.classic.NSLPK3.Proofs
import Distribution.examples.classic.NSLPK3.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.classic.NSLPK3.Proofs` as statements of Tamarin's trace semantics (D402). -/

/-- `NSLPK3.injective_agree` of `examples/classic/NSLPK3.spthy`, `examples/features/auto-sources/tamarin-repo/classic/NSLPK3.spthy` holds in Tamarin's trace semantics. -/
theorem NSLPK3.injective_agree.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV NSLPK3.deep NSLPK3.injective_agree.deep :=
  NSLPK3.injective_agree.semantics_iff.2 NSLPK3.injective_agree_proof
#semantics_holds_axioms NSLPK3.injective_agree.holds via NSLPK3.injective_agree_proof

/-- `NSLPK3.nonce_secrecy` of `examples/classic/NSLPK3.spthy`, `examples/features/auto-sources/tamarin-repo/classic/NSLPK3.spthy` holds in Tamarin's trace semantics. -/
theorem NSLPK3.nonce_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV NSLPK3.deep NSLPK3.nonce_secrecy.deep :=
  NSLPK3.nonce_secrecy.semantics_iff.2 NSLPK3.nonce_secrecy_proof
#semantics_holds_axioms NSLPK3.nonce_secrecy.holds via NSLPK3.nonce_secrecy_proof
