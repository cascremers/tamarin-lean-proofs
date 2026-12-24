import External.matter_case.case.Variants.LKGT.boundary_sk_I
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MatterCASE.boundary_sk_I` of `corpus-large/matter-case/case+LKGT.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.matter_case.case_LKGT.boundary_sk_I.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MatterCASE.deep _root_.MatterCASE.boundary_sk_I.deep :=
  MatterCASE.boundary_sk_I.proof
#semantics_holds_axioms TamarinProofs.Large.matter_case.case_LKGT.boundary_sk_I.holds via MatterCASE.boundary_sk_I.proof
