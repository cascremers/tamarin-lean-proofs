import Distribution.examples.idbased.BP_IBS_3.IdBasedIBS3RedirectProofs
import TamarinDyLean.SemanticsHolds

/-- `BP_IBS_3.alivenessResponderNoAuthReveal` of `examples/idbased/BP_IBS_3.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.BP_IBS_3.alivenessResponderNoAuthReveal.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_3.deep _root_.BP_IBS_3.alivenessResponderNoAuthReveal.deep :=
  BP_IBS_3.Redirect.alivenessResponderNoAuthReveal_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.BP_IBS_3.alivenessResponderNoAuthReveal.fails via BP_IBS_3.Redirect.alivenessResponderNoAuthReveal_refutation
