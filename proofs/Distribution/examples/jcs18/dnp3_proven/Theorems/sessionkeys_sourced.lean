import Distribution.examples.jcs18.dnp3_proven.Dnp3PrintedSessionkeysSourcedProofs
import Distribution.examples.jcs18.dnp3_proven.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3AsymmProven.sessionkeys_sourced` of `examples/jcs18/dnp3-proven.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.dnp3_proven.sessionkeys_sourced.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3AsymmProven.deep _root_.DNP3AsymmProven.sessionkeys_sourced.deep :=
  DNP3AsymmProven.sessionkeys_sourced.semantics_iff.2 DNP3AsymmProven.sessionkeys_sourced_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.dnp3_proven.sessionkeys_sourced.holds via DNP3AsymmProven.sessionkeys_sourced_proof
