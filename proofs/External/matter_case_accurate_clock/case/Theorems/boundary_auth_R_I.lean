import External.matter_case_accurate_clock.case.boundary_auth_R_I
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.boundary_auth_R_I` of `corpus-large/matter-case-accurate-clock/case.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case_accurate_clock.case.boundary_auth_R_I.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.boundary_auth_R_I.deep :=
  MatterCASE.boundary_auth_R_I.proof
#semantics_holds_axioms TamarinProofs.Large.matter_case_accurate_clock.case.boundary_auth_R_I.holds via MatterCASE.boundary_auth_R_I.proof
