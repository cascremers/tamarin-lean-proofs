import External.matter_case_accurate_clock.case.no_commit_after_peer_expiry_R
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.no_commit_after_peer_expiry_R` of `corpus-large/matter-case-accurate-clock/case.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case_accurate_clock.case.no_commit_after_peer_expiry_R.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.no_commit_after_peer_expiry_R.deep :=
  MatterCASE.no_commit_after_peer_expiry_R.proof
#semantics_holds_axioms TamarinProofs.Large.matter_case_accurate_clock.case.no_commit_after_peer_expiry_R.holds via MatterCASE.no_commit_after_peer_expiry_R.proof
