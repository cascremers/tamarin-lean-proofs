import External.matter_case.case.Variants.LKGT.attack_expired_key_sk_I
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.attack_expired_key_sk_I` of `corpus-large/matter-case/case+LKGT.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case.case_LKGT.attack_expired_key_sk_I.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.attack_expired_key_sk_I.deep :=
  MatterCASE.attack_expired_key_sk_I.proof
#semantics_holds_axioms TamarinProofs.Large.matter_case.case_LKGT.attack_expired_key_sk_I.holds via MatterCASE.attack_expired_key_sk_I.proof
