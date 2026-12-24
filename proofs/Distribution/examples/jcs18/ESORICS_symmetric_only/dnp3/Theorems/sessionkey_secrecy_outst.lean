import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.Dnp3SymmDYProofs
import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.Correspondence.DyLeanTheory
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3.sessionkey_secrecy_outst` of `examples/jcs18/ESORICS-symmetric-only/dnp3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.sessionkey_secrecy_outst.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3.deep _root_.DNP3.sessionkey_secrecy_outst.deep :=
  DNP3.sessionkey_secrecy_outst.semantics_iff.2 DNP3.sessionkey_secrecy_outst_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.sessionkey_secrecy_outst.holds via DNP3.sessionkey_secrecy_outst_proof
