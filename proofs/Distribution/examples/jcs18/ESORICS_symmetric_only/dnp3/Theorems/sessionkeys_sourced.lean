import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.Dnp3SymmDYProofs
import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.Correspondence.DyLeanTheory
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3.sessionkeys_sourced` of `examples/jcs18/ESORICS-symmetric-only/dnp3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.sessionkeys_sourced.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3.deep _root_.DNP3.sessionkeys_sourced.deep :=
  DNP3.sessionkeys_sourced.semantics_iff.2 DNP3.sessionkeys_sourced_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.sessionkeys_sourced.holds via DNP3.sessionkeys_sourced_proof
