import External.matter_case_accurate_clock.case.attack_auth_I_R_IPK_peerNOsK
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.attack_auth_I_R_IPK_peerNOsK` of `corpus-large/matter-case-accurate-clock/case.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case_accurate_clock.case.attack_auth_I_R_IPK_peerNOsK.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.attack_auth_I_R_IPK_peerNOsK.deep :=
  MatterCASE.attack_auth_I_R_IPK_peerNOsK.proof
#semantics_holds_axioms TamarinProofs.Large.matter_case_accurate_clock.case.attack_auth_I_R_IPK_peerNOsK.holds via MatterCASE.attack_auth_I_R_IPK_peerNOsK.proof
