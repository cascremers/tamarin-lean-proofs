import Distribution.examples.idbased.BP_IBS_0.IdBasedIBS0SessionSecrecyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_0.secrecy_session_key` of `examples/idbased/BP_IBS_0.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.BP_IBS_0.secrecy_session_key.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_0.deep _root_.BP_IBS_0.secrecy_session_key.deep :=
  BP_IBS_0.secrecy_session_key_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.BP_IBS_0.secrecy_session_key.holds via BP_IBS_0.secrecy_session_key_proof
