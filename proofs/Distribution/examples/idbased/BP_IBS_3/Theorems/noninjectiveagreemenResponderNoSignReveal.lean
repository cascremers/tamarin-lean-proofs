import Distribution.examples.idbased.BP_IBS_3.IdBasedIBS3RedirectProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_3.noninjectiveagreemenResponderNoSignReveal` of `examples/idbased/BP_IBS_3.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.BP_IBS_3.noninjectiveagreemenResponderNoSignReveal.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_3.deep _root_.BP_IBS_3.noninjectiveagreemenResponderNoSignReveal.deep :=
  BP_IBS_3.Redirect.noninjectiveagreemenResponderNoSignReveal_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.BP_IBS_3.noninjectiveagreemenResponderNoSignReveal.fails via BP_IBS_3.Redirect.noninjectiveagreemenResponderNoSignReveal_refutation
