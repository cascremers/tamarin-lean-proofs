import Distribution.examples.regression.trace.issue446_1.Proofs
import Distribution.examples.regression.trace.issue446_1.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `lemma_falsified_verified.lemma_falsified` of `examples/regression/trace/issue446-1.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.issue446_1.lemma_falsified.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.lemma_falsified_verified.deep _root_.lemma_falsified_verified.lemma_falsified.deep :=
  lemma_falsified_verified.lemma_falsified.semantics_iff.2 lemma_falsified_verified.lemma_falsified_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.issue446_1.lemma_falsified.holds via lemma_falsified_verified.lemma_falsified_proof
