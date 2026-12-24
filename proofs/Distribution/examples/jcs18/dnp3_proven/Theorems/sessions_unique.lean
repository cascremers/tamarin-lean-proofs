import Distribution.examples.jcs18.dnp3_proven.BeyondDnp3ProvenUniqueProofs
import Distribution.examples.jcs18.dnp3_proven.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3AsymmProven.sessions_unique` of `examples/jcs18/dnp3-proven.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.dnp3_proven.sessions_unique.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3AsymmProven.deep _root_.DNP3AsymmProven.sessions_unique.deep :=
  DNP3AsymmProven.sessions_unique.semantics_iff.2 DNP3AsymmProven.sessions_unique_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.dnp3_proven.sessions_unique.holds via DNP3AsymmProven.sessions_unique_proof
