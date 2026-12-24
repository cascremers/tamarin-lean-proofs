import Distribution.examples.idbased.BP_IBS_1.IdBasedIBS1RedirectProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_1.weakagreementResponderNoSignReveal` of `examples/idbased/BP_IBS_1.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.BP_IBS_1.weakagreementResponderNoSignReveal.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_1.deep _root_.BP_IBS_1.weakagreementResponderNoSignReveal.deep :=
  BP_IBS_1.Redirect.weakagreementResponderNoSignReveal_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.BP_IBS_1.weakagreementResponderNoSignReveal.fails via BP_IBS_1.Redirect.weakagreementResponderNoSignReveal_refutation
