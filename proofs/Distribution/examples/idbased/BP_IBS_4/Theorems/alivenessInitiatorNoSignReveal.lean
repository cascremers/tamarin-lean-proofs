import Distribution.examples.idbased.BP_IBS_4.IdBasedIBS4AlivenessInitiatorProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_4.alivenessInitiatorNoSignReveal` of `examples/idbased/BP_IBS_4.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.BP_IBS_4.alivenessInitiatorNoSignReveal.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_4.deep _root_.BP_IBS_4.alivenessInitiatorNoSignReveal.deep :=
  BP_IBS_4.alivenessInitiatorNoSignReveal_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.BP_IBS_4.alivenessInitiatorNoSignReveal.holds via BP_IBS_4.alivenessInitiatorNoSignReveal_proof
