import Distribution.examples.idbased.BP_IBS_4.IdBasedIBS4AlivenessResponderProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_4.alivenessResponderNoSignReveal` of `examples/idbased/BP_IBS_4.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.BP_IBS_4.alivenessResponderNoSignReveal.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_4.deep _root_.BP_IBS_4.alivenessResponderNoSignReveal.deep :=
  BP_IBS_4.alivenessResponderNoSignReveal_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.BP_IBS_4.alivenessResponderNoSignReveal.holds via BP_IBS_4.alivenessResponderNoSignReveal_proof
