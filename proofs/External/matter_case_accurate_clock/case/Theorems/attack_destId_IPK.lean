import External.matter_case_accurate_clock.case.attack_destId_IPK
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.attack_destId_IPK` of `corpus-large/matter-case-accurate-clock/case.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case_accurate_clock.case.attack_destId_IPK.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.attack_destId_IPK.deep :=
  MatterCASE.attack_destId_IPK.proof
#semantics_holds_axioms TamarinProofs.Large.matter_case_accurate_clock.case.attack_destId_IPK.holds via MatterCASE.attack_destId_IPK.proof
