import Distribution.examples.idbased.BP_ABSTRACT_IBE_toyExample.Replay.executability_lemma
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_ABSTRACT_IBE_toyExample.executability_lemma` of `examples/idbased/BP_ABSTRACT_IBE_toyExample.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.BP_ABSTRACT_IBE_toyExample.executability_lemma.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_ABSTRACT_IBE_toyExample.deep _root_.BP_ABSTRACT_IBE_toyExample.executability_lemma.deep :=
  BP_ABSTRACT_IBE_toyExample.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.BP_ABSTRACT_IBE_toyExample.executability_lemma.holds via BP_ABSTRACT_IBE_toyExample.Replay.proof
