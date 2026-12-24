import External.matter_case_accurate_clock.case.expiry_executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.expiry_executable` of `corpus-large/matter-case-accurate-clock/case.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case_accurate_clock.case.expiry_executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.expiry_executable.deep :=
  MatterCASE.expiry_executable.proof
#semantics_holds_axioms TamarinProofs.Large.matter_case_accurate_clock.case.expiry_executable.holds via MatterCASE.expiry_executable.proof
