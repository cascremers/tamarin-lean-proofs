import Distribution.manual.code.secrecy_asymm.Replay.secret_B
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `secrecy_asym_enc.secret_B` of `manual/code/secrecy-asymm.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.secrecy_asymm.secret_B.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.secrecy_asym_enc.deep _root_.secrecy_asym_enc.secret_B.deep :=
  secrecy_asym_enc.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.secrecy_asymm.secret_B.fails via secrecy_asym_enc.Replay.refutation
