import External.matter_case.case.Variants.LKGT.Replay.case_finished
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.case_finished` of `corpus-large/matter-case/case+LKGT.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case.case_LKGT.case_finished.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.case_finished.deep :=
  MatterCASE.Replay.proof
#semantics_holds_axioms TamarinProofs.Large.matter_case.case_LKGT.case_finished.holds via MatterCASE.Replay.proof
