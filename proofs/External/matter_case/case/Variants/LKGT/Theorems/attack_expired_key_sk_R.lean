import External.matter_case.case.Variants.LKGT.Replay.attack_expired_key_sk_R
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.attack_expired_key_sk_R` of `corpus-large/matter-case/case+LKGT.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case.case_LKGT.attack_expired_key_sk_R.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.attack_expired_key_sk_R.deep :=
  MatterCASE.Replay.proof
#semantics_holds_axioms TamarinProofs.Large.matter_case.case_LKGT.attack_expired_key_sk_R.holds via MatterCASE.Replay.proof
