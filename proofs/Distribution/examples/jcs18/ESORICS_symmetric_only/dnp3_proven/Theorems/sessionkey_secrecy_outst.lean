import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_proven.Dnp3SymmetricPrintedSessionkeySecrecyOutstProofs
import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_proven.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3_proven.sessionkey_secrecy_outst` of `examples/jcs18/ESORICS-symmetric-only/dnp3-proven.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_proven.sessionkey_secrecy_outst.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3_proven.deep _root_.DNP3_proven.sessionkey_secrecy_outst.deep :=
  DNP3_proven.sessionkey_secrecy_outst.semantics_iff.2 DNP3_proven.sessionkey_secrecy_outst_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_proven.sessionkey_secrecy_outst.holds via DNP3_proven.sessionkey_secrecy_outst_proof
