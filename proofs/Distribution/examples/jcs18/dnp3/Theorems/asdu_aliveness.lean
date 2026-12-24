import Distribution.examples.jcs18.dnp3.Dnp3OriginalMixedAsduAlivenessProofs
import Distribution.examples.jcs18.dnp3.Correspondence.Dnp3
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3Asymm.asdu_aliveness` of `examples/jcs18/dnp3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.dnp3.asdu_aliveness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3Asymm.deep _root_.DNP3Asymm.asdu_aliveness.deep :=
  DNP3Asymm.asdu_aliveness.semantics_iff.2 DNP3Asymm.asdu_aliveness_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.dnp3.asdu_aliveness.holds via DNP3Asymm.asdu_aliveness_proof
