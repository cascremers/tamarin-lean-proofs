import Distribution.examples.idbased.BP_IBS_1.IdBasedIBS1InitiatorProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_1.alivenessInitiatorNoAuthReveal` of `examples/idbased/BP_IBS_1.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.BP_IBS_1.alivenessInitiatorNoAuthReveal.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_1.deep _root_.BP_IBS_1.alivenessInitiatorNoAuthReveal.deep :=
  BP_IBS_1.Initiator.At12.alivenessInitiatorNoAuthReveal_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.BP_IBS_1.alivenessInitiatorNoAuthReveal.fails via BP_IBS_1.Initiator.At12.alivenessInitiatorNoAuthReveal_refutation
