import External.matter_case_accurate_clock.case.auth_R_I_leak_after_expiry_harmless
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.auth_R_I_leak_after_expiry_harmless` of `corpus-large/matter-case-accurate-clock/case.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case_accurate_clock.case.auth_R_I_leak_after_expiry_harmless.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.auth_R_I_leak_after_expiry_harmless.deep :=
  MatterCASE.auth_R_I_leak_after_expiry_harmless.proof
#semantics_holds_axioms TamarinProofs.Large.matter_case_accurate_clock.case.auth_R_I_leak_after_expiry_harmless.holds via MatterCASE.auth_R_I_leak_after_expiry_harmless.proof
