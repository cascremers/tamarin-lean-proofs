import Distribution.examples.idbased.BP_IBS_1.IdBasedIBS1RedirectProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_1.injectiveagreementResponderNoSignReveal` of `examples/idbased/BP_IBS_1.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.BP_IBS_1.injectiveagreementResponderNoSignReveal.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_1.deep _root_.BP_IBS_1.injectiveagreementResponderNoSignReveal.deep :=
  BP_IBS_1.Redirect.injectiveagreementResponderNoSignReveal_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.BP_IBS_1.injectiveagreementResponderNoSignReveal.fails via BP_IBS_1.Redirect.injectiveagreementResponderNoSignReveal_refutation
