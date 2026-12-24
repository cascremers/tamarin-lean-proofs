import Distribution.examples.idbased.proofs.BP_IBS_3_Full.IdBasedPrintedIBS3RedirectProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_3.noninjectiveagreemenResponderNoSignReveal` of `examples/idbased/proofs/BP_IBS_3_Full.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_3_Full.noninjectiveagreemenResponderNoSignReveal.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_3.deep _root_.BP_IBS_3.noninjectiveagreemenResponderNoSignReveal.deep :=
  BP_IBS_3.Redirect.noninjectiveagreemenResponderNoSignReveal_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_3_Full.noninjectiveagreemenResponderNoSignReveal.fails via BP_IBS_3.Redirect.noninjectiveagreemenResponderNoSignReveal_refutation
