import Distribution.examples.idbased.BP_IBS_2.IdBasedIBS2RedirectProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_2.noninjectiveagreemenResponderNoSignReveal` of `examples/idbased/BP_IBS_2.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.BP_IBS_2.noninjectiveagreemenResponderNoSignReveal.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_2.deep _root_.BP_IBS_2.noninjectiveagreemenResponderNoSignReveal.deep :=
  BP_IBS_2.Redirect.noninjectiveagreemenResponderNoSignReveal_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.BP_IBS_2.noninjectiveagreemenResponderNoSignReveal.fails via BP_IBS_2.Redirect.noninjectiveagreemenResponderNoSignReveal_refutation
