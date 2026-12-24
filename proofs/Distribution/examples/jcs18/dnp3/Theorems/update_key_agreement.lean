import Distribution.examples.jcs18.dnp3.Dnp3DYProofs
import Distribution.examples.jcs18.dnp3.Correspondence.DyLeanTheory
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3Asymm.update_key_agreement` of `examples/jcs18/dnp3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.dnp3.update_key_agreement.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3Asymm.deep _root_.DNP3Asymm.update_key_agreement.deep :=
  DNP3Asymm.update_key_agreement.semantics_iff.2 DNP3Asymm.update_key_agreement_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.dnp3.update_key_agreement.holds via DNP3Asymm.update_key_agreement_proof
