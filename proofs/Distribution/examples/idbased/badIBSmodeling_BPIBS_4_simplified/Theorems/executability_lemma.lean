import Distribution.examples.idbased.badIBSmodeling_BPIBS_4_simplified.IdBasedIBSSimplifiedExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_BPIBS_4.executability_lemma` of `examples/idbased/badIBSmodeling_BPIBS-4-simplified.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.badIBSmodeling_BPIBS_4_simplified.executability_lemma.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_BPIBS_4.deep _root_.BP_IBS_BPIBS_4.executability_lemma.deep :=
  BP_IBS_BPIBS_4.Replay.executability_lemma_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.badIBSmodeling_BPIBS_4_simplified.executability_lemma.holds via BP_IBS_BPIBS_4.Replay.executability_lemma_proof
