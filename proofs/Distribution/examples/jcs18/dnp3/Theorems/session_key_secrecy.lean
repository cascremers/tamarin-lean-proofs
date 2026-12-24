import Distribution.examples.jcs18.dnp3.Dnp3DYProofs
import Distribution.examples.jcs18.dnp3.Correspondence.DyLeanTheory
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3Asymm.session_key_secrecy` of `examples/jcs18/dnp3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.dnp3.session_key_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3Asymm.deep _root_.DNP3Asymm.session_key_secrecy.deep :=
  DNP3Asymm.session_key_secrecy.semantics_iff.2 DNP3Asymm.session_key_secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.dnp3.session_key_secrecy.holds via DNP3Asymm.session_key_secrecy_proof
