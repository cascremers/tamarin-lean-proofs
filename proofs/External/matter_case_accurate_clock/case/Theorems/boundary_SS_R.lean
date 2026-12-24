import External.matter_case_accurate_clock.case.boundary_SS_R
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.boundary_SS_R` of `corpus-large/matter-case-accurate-clock/case.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case_accurate_clock.case.boundary_SS_R.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.boundary_SS_R.deep :=
  MatterCASE.boundary_SS_R.proof
#semantics_holds_axioms TamarinProofs.Large.matter_case_accurate_clock.case.boundary_SS_R.holds via MatterCASE.boundary_SS_R.proof
