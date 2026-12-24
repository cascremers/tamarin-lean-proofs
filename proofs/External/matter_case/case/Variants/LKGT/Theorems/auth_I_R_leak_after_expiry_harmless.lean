import External.matter_case.case.Variants.LKGT.Replay.auth_I_R_leak_after_expiry_harmless
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.auth_I_R_leak_after_expiry_harmless` of `corpus-large/matter-case/case+LKGT.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case.case_LKGT.auth_I_R_leak_after_expiry_harmless.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.auth_I_R_leak_after_expiry_harmless.deep :=
  MatterCASE.Replay.refutation
#semantics_holds_axioms TamarinProofs.Large.matter_case.case_LKGT.auth_I_R_leak_after_expiry_harmless.fails via MatterCASE.Replay.refutation
