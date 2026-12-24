import Distribution.examples.idbased.BP_PRECISE_IBE_toyExample.IdBasedIbeExampleExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_PRECISE_IBE_toyExample.executability_lemma` of `examples/idbased/BP_PRECISE_IBE_toyExample.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.BP_PRECISE_IBE_toyExample.executability_lemma.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_PRECISE_IBE_toyExample.deep _root_.BP_PRECISE_IBE_toyExample.executability_lemma.deep :=
  BP_PRECISE_IBE_toyExample.Replay.executability_lemma_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.BP_PRECISE_IBE_toyExample.executability_lemma.holds via BP_PRECISE_IBE_toyExample.Replay.executability_lemma_proof
