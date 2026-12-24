import External.matter_case.case.Variants.LKGT.lkgt_safe_after_clock_catchup_I
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.lkgt_safe_after_clock_catchup_I` of `corpus-large/matter-case/case+LKGT.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case.case_LKGT.lkgt_safe_after_clock_catchup_I.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.lkgt_safe_after_clock_catchup_I.deep :=
  MatterCASE.lkgt_safe_after_clock_catchup_I.proof
#semantics_holds_axioms TamarinProofs.Large.matter_case.case_LKGT.lkgt_safe_after_clock_catchup_I.holds via MatterCASE.lkgt_safe_after_clock_catchup_I.proof
