import Distribution.examples.idbased.proofs.BP_IBS_2_Full.IdBasedPrintedIBS2RedirectProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_2.noninjectiveagreemenResponderNoSignReveal` of `examples/idbased/proofs/BP_IBS_2_Full.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_2_Full.noninjectiveagreemenResponderNoSignReveal.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_2.deep _root_.BP_IBS_2.noninjectiveagreemenResponderNoSignReveal.deep :=
  BP_IBS_2.Redirect.noninjectiveagreemenResponderNoSignReveal_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_2_Full.noninjectiveagreemenResponderNoSignReveal.fails via BP_IBS_2.Redirect.noninjectiveagreemenResponderNoSignReveal_refutation
