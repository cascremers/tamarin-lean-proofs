import Distribution.examples.idbased.BP_IBS_1.IdBasedIBS1InitiatorProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_1.noninjectiveagreemenInitiatorNoSignReveal` of `examples/idbased/BP_IBS_1.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.BP_IBS_1.noninjectiveagreemenInitiatorNoSignReveal.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_1.deep _root_.BP_IBS_1.noninjectiveagreemenInitiatorNoSignReveal.deep :=
  BP_IBS_1.Initiator.At14.noninjectiveagreemenInitiatorNoSignReveal_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.BP_IBS_1.noninjectiveagreemenInitiatorNoSignReveal.fails via BP_IBS_1.Initiator.At14.noninjectiveagreemenInitiatorNoSignReveal_refutation
