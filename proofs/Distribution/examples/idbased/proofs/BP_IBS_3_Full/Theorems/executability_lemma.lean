import Distribution.examples.idbased.proofs.BP_IBS_3_Full.IdBasedPrintedIBS3ExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_3.executability_lemma` of `examples/idbased/proofs/BP_IBS_3_Full.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_3_Full.executability_lemma.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_3.deep _root_.BP_IBS_3.executability_lemma.deep :=
  BP_IBS_3.Replay.executability_lemma_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_3_Full.executability_lemma.holds via BP_IBS_3.Replay.executability_lemma_proof
