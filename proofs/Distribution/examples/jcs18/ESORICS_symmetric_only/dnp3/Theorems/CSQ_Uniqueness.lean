import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.BeyondDnp3SymmCSQProofs
import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.Correspondence.Dnp3Symm
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3.CSQ_Uniqueness` of `examples/jcs18/ESORICS-symmetric-only/dnp3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.CSQ_Uniqueness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3.deep _root_.DNP3.CSQ_Uniqueness.deep :=
  DNP3.CSQ_Uniqueness.semantics_iff.2 DNP3.CSQ_Uniqueness_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.CSQ_Uniqueness.holds via DNP3.CSQ_Uniqueness_proof
