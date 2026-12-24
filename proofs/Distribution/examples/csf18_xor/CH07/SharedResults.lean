import Distribution.examples.csf18_xor.CH07.Proofs
import Distribution.examples.csf18_xor.CH07.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf18_xor.CH07.Proofs` as statements of Tamarin's trace semantics (D402). -/

/-- `CH07.noninjectiveagreement_reader` of `examples/csf18-xor/CH07.spthy`, `examples/features/xor/CH07.spthy`, `examples/jcs19-xor/CH07.spthy` holds in Tamarin's trace semantics. -/
theorem CH07.noninjectiveagreement_reader.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV CH07.deep CH07.noninjectiveagreement_reader.deep :=
  CH07.noninjectiveagreement_reader.semantics_iff.2 CH07.noninjectiveagreement_reader_proof
#semantics_holds_axioms CH07.noninjectiveagreement_reader.holds via CH07.noninjectiveagreement_reader_proof

/-- `CH07.noninjectiveagreement_tag` of `examples/csf18-xor/CH07.spthy`, `examples/features/xor/CH07.spthy`, `examples/jcs19-xor/CH07.spthy` holds in Tamarin's trace semantics. -/
theorem CH07.noninjectiveagreement_tag.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV CH07.deep CH07.noninjectiveagreement_tag.deep :=
  CH07.noninjectiveagreement_tag.semantics_iff.2 CH07.noninjectiveagreement_tag_proof
#semantics_holds_axioms CH07.noninjectiveagreement_tag.holds via CH07.noninjectiveagreement_tag_proof

/-- `CH07.recentalive_reader` of `examples/csf18-xor/CH07.spthy`, `examples/features/xor/CH07.spthy`, `examples/jcs19-xor/CH07.spthy` holds in Tamarin's trace semantics. -/
theorem CH07.recentalive_reader.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV CH07.deep CH07.recentalive_reader.deep :=
  CH07.recentalive_reader.semantics_iff.2 CH07.recentalive_reader_proof
#semantics_holds_axioms CH07.recentalive_reader.holds via CH07.recentalive_reader_proof
