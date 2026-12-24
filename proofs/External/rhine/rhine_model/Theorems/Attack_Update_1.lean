import External.rhine.rhine_model.Attack_Update_1
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `RHINE_Protocol_NSDI23_Revision.Attack_Update_1` of `corpus-large/rhine/rhine-model.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.rhine.rhine_model.Attack_Update_1.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.RHINE_Protocol_NSDI23_Revision.deep _root_.RHINE_Protocol_NSDI23_Revision.Attack_Update_1.deep :=
  RHINE_Protocol_NSDI23_Revision.Attack_Update_1.refutation
#semantics_holds_axioms TamarinProofs.Large.rhine.rhine_model.Attack_Update_1.fails via RHINE_Protocol_NSDI23_Revision.Attack_Update_1.refutation
