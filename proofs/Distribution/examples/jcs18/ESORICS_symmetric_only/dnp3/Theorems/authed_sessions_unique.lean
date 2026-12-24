import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.Dnp3SymmUniqueProofs
import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.Correspondence.Dnp3Symm
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3.authed_sessions_unique` of `examples/jcs18/ESORICS-symmetric-only/dnp3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.authed_sessions_unique.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3.deep _root_.DNP3.authed_sessions_unique.deep :=
  DNP3.authed_sessions_unique.semantics_iff.2 DNP3.authed_sessions_unique_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.authed_sessions_unique.holds via DNP3.authed_sessions_unique_proof
