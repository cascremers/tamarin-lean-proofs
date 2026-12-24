import Distribution.examples.idbased.proofs.BP_IBS_4_Full.IdBasedPrintedIBS4WeakagreementResponderProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_4.weakagreementResponderNoSignReveal` of `examples/idbased/proofs/BP_IBS_4_Full.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_4_Full.weakagreementResponderNoSignReveal.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_4.deep _root_.BP_IBS_4.weakagreementResponderNoSignReveal.deep :=
  BP_IBS_4.weakagreementResponderNoSignReveal_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_4_Full.weakagreementResponderNoSignReveal.holds via BP_IBS_4.weakagreementResponderNoSignReveal_proof
