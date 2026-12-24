import External.matter_case_accurate_clock.case.forward_secrecy_sk_R
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.forward_secrecy_sk_R` of `corpus-large/matter-case-accurate-clock/case.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case_accurate_clock.case.forward_secrecy_sk_R.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.forward_secrecy_sk_R.deep :=
  MatterCASE.forward_secrecy_sk_R.proof
#semantics_holds_axioms TamarinProofs.Large.matter_case_accurate_clock.case.forward_secrecy_sk_R.holds via MatterCASE.forward_secrecy_sk_R.proof
