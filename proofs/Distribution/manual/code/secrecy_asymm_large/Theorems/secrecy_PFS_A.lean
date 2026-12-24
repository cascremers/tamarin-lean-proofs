import Distribution.manual.code.secrecy_asymm_large.Replay.secrecy_PFS_A
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `secrecy_template.secrecy_PFS_A` of `manual/code/secrecy-asymm-large.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.secrecy_asymm_large.secrecy_PFS_A.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.secrecy_template.deep _root_.secrecy_template.secrecy_PFS_A.deep :=
  secrecy_template.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.secrecy_asymm_large.secrecy_PFS_A.holds via secrecy_template.Replay.proof
