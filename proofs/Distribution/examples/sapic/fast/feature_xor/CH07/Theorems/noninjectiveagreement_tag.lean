import Distribution.examples.sapic.fast.feature_xor.CH07.Proofs
import Distribution.examples.sapic.fast.feature_xor.CH07.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CH07.noninjectiveagreement_tag` of `examples/sapic/fast/feature-xor/CH07.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_xor.CH07.noninjectiveagreement_tag.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CH07.deep _root_.CH07.noninjectiveagreement_tag.deep :=
  CH07.noninjectiveagreement_tag.semantics_iff.2 CH07.noninjectiveagreement_tag_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_xor.CH07.noninjectiveagreement_tag.holds via CH07.noninjectiveagreement_tag_proof
