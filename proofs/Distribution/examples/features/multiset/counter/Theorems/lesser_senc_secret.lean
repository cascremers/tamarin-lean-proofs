import Distribution.examples.features.multiset.counter.MultisetCounterDYProofs
import Distribution.examples.features.multiset.counter.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `counter.lesser_senc_secret` of `examples/features/multiset/counter.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.multiset.counter.lesser_senc_secret.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.counter.deep _root_.counter.lesser_senc_secret.deep :=
  counter.lesser_senc_secret.semantics_iff.2 counter.lesser_senc_secret_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.multiset.counter.lesser_senc_secret.holds via counter.lesser_senc_secret_proof
