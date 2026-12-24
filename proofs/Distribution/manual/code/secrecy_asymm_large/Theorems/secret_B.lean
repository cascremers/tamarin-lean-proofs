import Distribution.manual.code.secrecy_asymm_large.Replay.secret_B
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `secrecy_template.secret_B` of `manual/code/secrecy-asymm-large.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.secrecy_asymm_large.secret_B.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.secrecy_template.deep _root_.secrecy_template.secret_B.deep :=
  secrecy_template.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.secrecy_asymm_large.secret_B.fails via secrecy_template.Replay.refutation
