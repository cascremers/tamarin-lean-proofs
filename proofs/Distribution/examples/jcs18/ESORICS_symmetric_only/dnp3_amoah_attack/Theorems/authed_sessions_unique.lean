import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_amoah_attack.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3_incorrect.authed_sessions_unique` of `examples/jcs18/ESORICS-symmetric-only/dnp3-amoah-attack.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_amoah_attack.authed_sessions_unique.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3_incorrect.deep _root_.DNP3_incorrect.authed_sessions_unique.deep :=
  DNP3_incorrect.Replay.authed_sessions_unique_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_amoah_attack.authed_sessions_unique.fails via DNP3_incorrect.Replay.authed_sessions_unique_refutation
