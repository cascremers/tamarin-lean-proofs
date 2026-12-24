import External.matter_case_accurate_clock.case.forward_secrecy_SS_I
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.forward_secrecy_SS_I` of `corpus-large/matter-case-accurate-clock/case.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case_accurate_clock.case.forward_secrecy_SS_I.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.forward_secrecy_SS_I.deep :=
  MatterCASE.forward_secrecy_SS_I.proof
#semantics_holds_axioms TamarinProofs.Large.matter_case_accurate_clock.case.forward_secrecy_SS_I.holds via MatterCASE.forward_secrecy_SS_I.proof
