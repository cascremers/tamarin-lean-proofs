import External.matter_case_accurate_clock.case.boundary_destId
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.boundary_destId` of `corpus-large/matter-case-accurate-clock/case.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case_accurate_clock.case.boundary_destId.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.boundary_destId.deep :=
  MatterCASE.boundary_destId.proof
#semantics_holds_axioms TamarinProofs.Large.matter_case_accurate_clock.case.boundary_destId.holds via MatterCASE.boundary_destId.proof
