import Distribution.examples.idbased.BP_IBS_4.IdBasedIBS4NoninjectiveInitiatorProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_4.noninjectiveagreemenInitiatorNoSignReveal` of `examples/idbased/BP_IBS_4.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.BP_IBS_4.noninjectiveagreemenInitiatorNoSignReveal.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_4.deep _root_.BP_IBS_4.noninjectiveagreemenInitiatorNoSignReveal.deep :=
  BP_IBS_4.noninjectiveagreemenInitiatorNoSignReveal_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.BP_IBS_4.noninjectiveagreemenInitiatorNoSignReveal.holds via BP_IBS_4.noninjectiveagreemenInitiatorNoSignReveal_proof
