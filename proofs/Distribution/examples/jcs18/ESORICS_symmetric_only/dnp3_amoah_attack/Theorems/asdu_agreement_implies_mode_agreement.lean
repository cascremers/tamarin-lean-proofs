import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_amoah_attack.Replay.asdu_agreement_implies_mode_agreement
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3_incorrect.asdu_agreement_implies_mode_agreement` of `examples/jcs18/ESORICS-symmetric-only/dnp3-amoah-attack.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_amoah_attack.asdu_agreement_implies_mode_agreement.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3_incorrect.deep _root_.DNP3_incorrect.asdu_agreement_implies_mode_agreement.deep :=
  DNP3_incorrect.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_amoah_attack.asdu_agreement_implies_mode_agreement.fails via DNP3_incorrect.Replay.refutation
