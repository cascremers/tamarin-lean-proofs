import External.matter_case_accurate_clock.case.attack_expired_key_sk_I
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.attack_expired_key_sk_I` of `corpus-large/matter-case-accurate-clock/case.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case_accurate_clock.case.attack_expired_key_sk_I.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.attack_expired_key_sk_I.deep :=
  MatterCASE.attack_expired_key_sk_I.refutation
#semantics_holds_axioms TamarinProofs.Large.matter_case_accurate_clock.case.attack_expired_key_sk_I.fails via MatterCASE.attack_expired_key_sk_I.refutation
