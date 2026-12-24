import Distribution.examples.idbased.badIBSmodeling_BPIBS_4_simplified.IBSSimplifiedInitiatorAliveSignProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_BPIBS_4.alivenessInitiatorNoSignReveal` of `examples/idbased/badIBSmodeling_BPIBS-4-simplified.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.badIBSmodeling_BPIBS_4_simplified.alivenessInitiatorNoSignReveal.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_BPIBS_4.deep _root_.BP_IBS_BPIBS_4.alivenessInitiatorNoSignReveal.deep :=
  BP_IBS_BPIBS_4.alivenessInitiatorNoSignReveal_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.badIBSmodeling_BPIBS_4_simplified.alivenessInitiatorNoSignReveal.holds via BP_IBS_BPIBS_4.alivenessInitiatorNoSignReveal_proof
