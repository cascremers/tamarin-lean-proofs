import Distribution.examples.idbased.proofs.BP_IBS_4_Full.IdBasedPrintedIBS4RedirectProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_4.alivenessInitiatorNoAuthReveal` of `examples/idbased/proofs/BP_IBS_4_Full.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_4_Full.alivenessInitiatorNoAuthReveal.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_4.deep _root_.BP_IBS_4.alivenessInitiatorNoAuthReveal.deep :=
  BP_IBS_4.Redirect.alivenessInitiatorNoAuthReveal_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_4_Full.alivenessInitiatorNoAuthReveal.fails via BP_IBS_4.Redirect.alivenessInitiatorNoAuthReveal_refutation
