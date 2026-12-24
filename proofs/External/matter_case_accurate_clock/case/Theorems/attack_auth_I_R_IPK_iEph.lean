import External.matter_case_accurate_clock.case.attack_auth_I_R_IPK_iEph
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.attack_auth_I_R_IPK_iEph` of `corpus-large/matter-case-accurate-clock/case.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case_accurate_clock.case.attack_auth_I_R_IPK_iEph.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.attack_auth_I_R_IPK_iEph.deep :=
  MatterCASE.attack_auth_I_R_IPK_iEph.proof
#semantics_holds_axioms TamarinProofs.Large.matter_case_accurate_clock.case.attack_auth_I_R_IPK_iEph.holds via MatterCASE.attack_auth_I_R_IPK_iEph.proof
