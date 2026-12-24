import Distribution.examples.idbased.BP_PRECISE_IBE_toyExample.IbeChallengeSecrecyNoIndProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_PRECISE_IBE_toyExample.secrecy_session_key_noInd` of `examples/idbased/BP_PRECISE_IBE_toyExample.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.BP_PRECISE_IBE_toyExample.secrecy_session_key_noInd.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_PRECISE_IBE_toyExample.deep _root_.BP_PRECISE_IBE_toyExample.secrecy_session_key_noInd.deep :=
  BP_PRECISE_IBE_toyExample.secrecy_session_key_noInd_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.BP_PRECISE_IBE_toyExample.secrecy_session_key_noInd.holds via BP_PRECISE_IBE_toyExample.secrecy_session_key_noInd_proof
