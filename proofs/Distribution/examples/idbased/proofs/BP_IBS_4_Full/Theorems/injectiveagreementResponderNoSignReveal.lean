import Distribution.examples.idbased.proofs.BP_IBS_4_Full.IdBasedPrintedIBS4InjectiveResponderProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_4.injectiveagreementResponderNoSignReveal` of `examples/idbased/proofs/BP_IBS_4_Full.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_4_Full.injectiveagreementResponderNoSignReveal.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_4.deep _root_.BP_IBS_4.injectiveagreementResponderNoSignReveal.deep :=
  BP_IBS_4.injectiveagreementResponderNoSignReveal_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_4_Full.injectiveagreementResponderNoSignReveal.holds via BP_IBS_4.injectiveagreementResponderNoSignReveal_proof
