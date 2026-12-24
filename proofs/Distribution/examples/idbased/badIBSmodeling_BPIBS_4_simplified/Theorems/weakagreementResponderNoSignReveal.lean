import Distribution.examples.idbased.badIBSmodeling_BPIBS_4_simplified.IBSSimplifiedResponderWeakAgreementProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_BPIBS_4.weakagreementResponderNoSignReveal` of `examples/idbased/badIBSmodeling_BPIBS-4-simplified.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.badIBSmodeling_BPIBS_4_simplified.weakagreementResponderNoSignReveal.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_BPIBS_4.deep _root_.BP_IBS_BPIBS_4.weakagreementResponderNoSignReveal.deep :=
  BP_IBS_BPIBS_4.weakagreementResponderNoSignReveal_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.badIBSmodeling_BPIBS_4_simplified.weakagreementResponderNoSignReveal.holds via BP_IBS_BPIBS_4.weakagreementResponderNoSignReveal_proof
