import Distribution.examples.idbased.BP_IBS_2.IdBasedIBS2ExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_2.executability_lemma` of `examples/idbased/BP_IBS_2.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.BP_IBS_2.executability_lemma.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_2.deep _root_.BP_IBS_2.executability_lemma.deep :=
  BP_IBS_2.Replay.executability_lemma_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.BP_IBS_2.executability_lemma.holds via BP_IBS_2.Replay.executability_lemma_proof
