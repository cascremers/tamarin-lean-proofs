import Distribution.examples.idbased.BP_IBS_0.IdBasedIBS0RedirectProofs
import TamarinDyLean.SemanticsHolds

/-- `BP_IBS_0.weakagreementResponderNoSignReveal` of `examples/idbased/BP_IBS_0.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.BP_IBS_0.weakagreementResponderNoSignReveal.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_0.deep _root_.BP_IBS_0.weakagreementResponderNoSignReveal.deep :=
  BP_IBS_0.Redirect.weakagreementResponderNoSignReveal_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.BP_IBS_0.weakagreementResponderNoSignReveal.fails via BP_IBS_0.Redirect.weakagreementResponderNoSignReveal_refutation
