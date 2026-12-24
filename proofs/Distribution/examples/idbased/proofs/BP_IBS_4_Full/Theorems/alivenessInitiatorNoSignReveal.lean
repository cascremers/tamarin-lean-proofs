import Distribution.examples.idbased.proofs.BP_IBS_4_Full.IdBasedPrintedIBS4AlivenessInitiatorProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_4.alivenessInitiatorNoSignReveal` of `examples/idbased/proofs/BP_IBS_4_Full.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_4_Full.alivenessInitiatorNoSignReveal.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_4.deep _root_.BP_IBS_4.alivenessInitiatorNoSignReveal.deep :=
  BP_IBS_4.alivenessInitiatorNoSignReveal_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_4_Full.alivenessInitiatorNoSignReveal.holds via BP_IBS_4.alivenessInitiatorNoSignReveal_proof
