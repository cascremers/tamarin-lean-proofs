import Distribution.examples.idbased.proofs.BP_IBS_2_Full.IdBasedPrintedIBS2RedirectProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_2.weakagreementResponderNoSignReveal` of `examples/idbased/proofs/BP_IBS_2_Full.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_2_Full.weakagreementResponderNoSignReveal.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_2.deep _root_.BP_IBS_2.weakagreementResponderNoSignReveal.deep :=
  BP_IBS_2.Redirect.weakagreementResponderNoSignReveal_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_2_Full.weakagreementResponderNoSignReveal.fails via BP_IBS_2.Redirect.weakagreementResponderNoSignReveal_refutation
