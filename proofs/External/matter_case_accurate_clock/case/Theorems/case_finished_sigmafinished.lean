import External.matter_case_accurate_clock.case.case_finished_sigmafinished
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.case_finished_sigmafinished` of `corpus-large/matter-case-accurate-clock/case.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case_accurate_clock.case.case_finished_sigmafinished.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.case_finished_sigmafinished.deep :=
  MatterCASE.case_finished_sigmafinished.proof
#semantics_holds_axioms TamarinProofs.Large.matter_case_accurate_clock.case.case_finished_sigmafinished.holds via MatterCASE.case_finished_sigmafinished.proof
