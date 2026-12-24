import Distribution.examples.jcs18.dnp3_proven.Dnp3PrintedMixedAsduAlivenessProofs
import Distribution.examples.jcs18.dnp3_proven.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3AsymmProven.asdu_aliveness` of `examples/jcs18/dnp3-proven.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.dnp3_proven.asdu_aliveness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3AsymmProven.deep _root_.DNP3AsymmProven.asdu_aliveness.deep :=
  DNP3AsymmProven.asdu_aliveness.semantics_iff.2 DNP3AsymmProven.asdu_aliveness_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.dnp3_proven.asdu_aliveness.holds via DNP3AsymmProven.asdu_aliveness_proof
