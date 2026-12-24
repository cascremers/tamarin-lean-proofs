import External.matter_case.case.Variants.LKGT.Replay.no_commit_after_peer_expiry_R
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.no_commit_after_peer_expiry_R` of `corpus-large/matter-case/case+LKGT.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case.case_LKGT.no_commit_after_peer_expiry_R.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.no_commit_after_peer_expiry_R.deep :=
  MatterCASE.Replay.refutation
#semantics_holds_axioms TamarinProofs.Large.matter_case.case_LKGT.no_commit_after_peer_expiry_R.fails via MatterCASE.Replay.refutation
