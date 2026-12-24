import Distribution.examples.csf26_ac.Shared.ACCounterDYProofs
import Distribution.examples.csf26_ac.Shared.Correspondence.ACCounter
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf26_ac.Shared.ACCounterDYProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `counter.lesser_senc_secret` of `examples/csf26-ac/fast/counter.spthy`, `examples/csf26-ac/multiset-UD/multiset/counter.spthy` holds in Tamarin's trace semantics. -/
theorem counter.lesser_senc_secret.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV counter.deep counter.lesser_senc_secret.deep :=
  counter.lesser_senc_secret.semantics_iff.2 counter.lesser_senc_secret_proof
#semantics_holds_axioms counter.lesser_senc_secret.holds via counter.lesser_senc_secret_proof
