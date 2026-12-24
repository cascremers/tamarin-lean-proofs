import External.matter_case.case.Variants.LKGT.Replay.attack_destId_IPK
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.attack_destId_IPK` of `corpus-large/matter-case/case+LKGT.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case.case_LKGT.attack_destId_IPK.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.attack_destId_IPK.deep :=
  MatterCASE.Replay.proof
#semantics_holds_axioms TamarinProofs.Large.matter_case.case_LKGT.attack_destId_IPK.holds via MatterCASE.Replay.proof
