import Distribution.examples.idbased.BP_IBS_1.IdBasedIBS1RedirectProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_1.noninjectiveagreemenResponderNoSignReveal` of `examples/idbased/BP_IBS_1.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.BP_IBS_1.noninjectiveagreemenResponderNoSignReveal.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_1.deep _root_.BP_IBS_1.noninjectiveagreemenResponderNoSignReveal.deep :=
  BP_IBS_1.Redirect.noninjectiveagreemenResponderNoSignReveal_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.BP_IBS_1.noninjectiveagreemenResponderNoSignReveal.fails via BP_IBS_1.Redirect.noninjectiveagreemenResponderNoSignReveal_refutation
