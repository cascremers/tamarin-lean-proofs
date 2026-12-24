import Distribution.examples.idbased.BP_ABSTRACT_IBE_toyExample.Proofs
import Distribution.examples.idbased.BP_ABSTRACT_IBE_toyExample.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_ABSTRACT_IBE_toyExample.secrecy_session_key` of `examples/idbased/BP_ABSTRACT_IBE_toyExample.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.BP_ABSTRACT_IBE_toyExample.secrecy_session_key.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_ABSTRACT_IBE_toyExample.deep _root_.BP_ABSTRACT_IBE_toyExample.secrecy_session_key.deep :=
  BP_ABSTRACT_IBE_toyExample.secrecy_session_key.semantics_iff.2 BP_ABSTRACT_IBE_toyExample.secrecy_session_key_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.BP_ABSTRACT_IBE_toyExample.secrecy_session_key.holds via BP_ABSTRACT_IBE_toyExample.secrecy_session_key_proof
