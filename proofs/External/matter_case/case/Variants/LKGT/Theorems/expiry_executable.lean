import External.matter_case.case.Variants.LKGT.Replay.expiry_executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.expiry_executable` of `corpus-large/matter-case/case+LKGT.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case.case_LKGT.expiry_executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.expiry_executable.deep :=
  MatterCASE.Replay.proof
#semantics_holds_axioms TamarinProofs.Large.matter_case.case_LKGT.expiry_executable.holds via MatterCASE.Replay.proof
