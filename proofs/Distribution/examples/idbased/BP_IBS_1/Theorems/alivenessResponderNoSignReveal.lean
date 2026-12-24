import Distribution.examples.idbased.BP_IBS_1.IdBasedIBS1AlivenessResponderProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_1.alivenessResponderNoSignReveal` of `examples/idbased/BP_IBS_1.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.BP_IBS_1.alivenessResponderNoSignReveal.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_1.deep _root_.BP_IBS_1.alivenessResponderNoSignReveal.deep :=
  BP_IBS_1.alivenessResponderNoSignReveal_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.BP_IBS_1.alivenessResponderNoSignReveal.holds via BP_IBS_1.alivenessResponderNoSignReveal_proof
