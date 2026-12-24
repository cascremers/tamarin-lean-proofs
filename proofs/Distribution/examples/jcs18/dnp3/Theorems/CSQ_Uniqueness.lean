import Distribution.examples.jcs18.dnp3.BeyondDnp3CSQProofs
import Distribution.examples.jcs18.dnp3.Correspondence.Dnp3
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3Asymm.CSQ_Uniqueness` of `examples/jcs18/dnp3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.dnp3.CSQ_Uniqueness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3Asymm.deep _root_.DNP3Asymm.CSQ_Uniqueness.deep :=
  DNP3Asymm.CSQ_Uniqueness.semantics_iff.2 DNP3Asymm.CSQ_Uniqueness_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.dnp3.CSQ_Uniqueness.holds via DNP3Asymm.CSQ_Uniqueness_proof
