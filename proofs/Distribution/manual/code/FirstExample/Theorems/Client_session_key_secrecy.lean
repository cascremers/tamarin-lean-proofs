import Distribution.manual.code.FirstExample.Proofs
import Distribution.manual.code.FirstExample.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `FirstExample.Client_session_key_secrecy` of `manual/code/FirstExample.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.FirstExample.Client_session_key_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.FirstExample.deep _root_.FirstExample.Client_session_key_secrecy.deep :=
  FirstExample.Client_session_key_secrecy.semantics_iff.2 FirstExample.client_session_key_secrecy
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.FirstExample.Client_session_key_secrecy.holds via FirstExample.client_session_key_secrecy
