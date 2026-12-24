import Distribution.examples.idbased.BP_IBS_0.IdBasedIBS0RedirectProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_0.Strong_Forward_Secrecy_key` of `examples/idbased/BP_IBS_0.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.BP_IBS_0.Strong_Forward_Secrecy_key.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_0.deep _root_.BP_IBS_0.Strong_Forward_Secrecy_key.deep :=
  BP_IBS_0.Redirect.Strong_Forward_Secrecy_key_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.BP_IBS_0.Strong_Forward_Secrecy_key.fails via BP_IBS_0.Redirect.Strong_Forward_Secrecy_key_refutation
