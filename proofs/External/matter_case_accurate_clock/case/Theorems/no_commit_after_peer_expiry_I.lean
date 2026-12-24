import External.matter_case_accurate_clock.case.no_commit_after_peer_expiry_I
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.no_commit_after_peer_expiry_I` of `corpus-large/matter-case-accurate-clock/case.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case_accurate_clock.case.no_commit_after_peer_expiry_I.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.no_commit_after_peer_expiry_I.deep :=
  MatterCASE.no_commit_after_peer_expiry_I.proof
#semantics_holds_axioms TamarinProofs.Large.matter_case_accurate_clock.case.no_commit_after_peer_expiry_I.holds via MatterCASE.no_commit_after_peer_expiry_I.proof
