import External.matter_case_accurate_clock.case.attack_SS_I_rEph
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.attack_SS_I_rEph` of `corpus-large/matter-case-accurate-clock/case.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case_accurate_clock.case.attack_SS_I_rEph.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.attack_SS_I_rEph.deep :=
  MatterCASE.attack_SS_I_rEph.proof
#semantics_holds_axioms TamarinProofs.Large.matter_case_accurate_clock.case.attack_SS_I_rEph.holds via MatterCASE.attack_SS_I_rEph.proof
