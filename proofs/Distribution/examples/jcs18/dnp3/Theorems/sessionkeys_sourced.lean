import Distribution.examples.jcs18.dnp3.Dnp3DYProofs
import Distribution.examples.jcs18.dnp3.Correspondence.DyLeanTheory
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3Asymm.sessionkeys_sourced` of `examples/jcs18/dnp3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.dnp3.sessionkeys_sourced.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3Asymm.deep _root_.DNP3Asymm.sessionkeys_sourced.deep :=
  DNP3Asymm.sessionkeys_sourced.semantics_iff.2 DNP3Asymm.sessionkeys_sourced_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.dnp3.sessionkeys_sourced.holds via DNP3Asymm.sessionkeys_sourced_proof
