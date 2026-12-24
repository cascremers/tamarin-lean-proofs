import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_proven.BeyondDnp3SymmProvenUniqueProofs
import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_proven.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3_proven.CSQ_Uniqueness` of `examples/jcs18/ESORICS-symmetric-only/dnp3-proven.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_proven.CSQ_Uniqueness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3_proven.deep _root_.DNP3_proven.CSQ_Uniqueness.deep :=
  DNP3_proven.CSQ_Uniqueness.semantics_iff.2 DNP3_proven.CSQ_Uniqueness_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_proven.CSQ_Uniqueness.holds via DNP3_proven.CSQ_Uniqueness_proof
