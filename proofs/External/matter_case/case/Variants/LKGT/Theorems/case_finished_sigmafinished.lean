import External.matter_case.case.Variants.LKGT.Replay.case_finished_sigmafinished
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.case_finished_sigmafinished` of `corpus-large/matter-case/case+LKGT.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case.case_LKGT.case_finished_sigmafinished.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.case_finished_sigmafinished.deep :=
  MatterCASE.Replay.proof
#semantics_holds_axioms TamarinProofs.Large.matter_case.case_LKGT.case_finished_sigmafinished.holds via MatterCASE.Replay.proof
