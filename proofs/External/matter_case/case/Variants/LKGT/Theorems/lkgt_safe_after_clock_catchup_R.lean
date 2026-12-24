import External.matter_case.case.Variants.LKGT.lkgt_safe_after_clock_catchup_R
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.lkgt_safe_after_clock_catchup_R` of `corpus-large/matter-case/case+LKGT.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case.case_LKGT.lkgt_safe_after_clock_catchup_R.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.lkgt_safe_after_clock_catchup_R.deep :=
  MatterCASE.lkgt_safe_after_clock_catchup_R.proof
#semantics_holds_axioms TamarinProofs.Large.matter_case.case_LKGT.lkgt_safe_after_clock_catchup_R.holds via MatterCASE.lkgt_safe_after_clock_catchup_R.proof
