import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.Dnp3SymmDYProofs
import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.Correspondence.DyLeanTheory
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3.update_key_secrecy` of `examples/jcs18/ESORICS-symmetric-only/dnp3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.update_key_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3.deep _root_.DNP3.update_key_secrecy.deep :=
  DNP3.update_key_secrecy.semantics_iff.2 DNP3.update_key_secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.update_key_secrecy.holds via DNP3.update_key_secrecy_proof
