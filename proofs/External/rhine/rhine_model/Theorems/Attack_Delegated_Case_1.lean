import External.rhine.rhine_model.Attack_Delegated_Case_1
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `RHINE_Protocol_NSDI23_Revision.Attack_Delegated_Case_1` of `corpus-large/rhine/rhine-model.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.rhine.rhine_model.Attack_Delegated_Case_1.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.RHINE_Protocol_NSDI23_Revision.deep _root_.RHINE_Protocol_NSDI23_Revision.Attack_Delegated_Case_1.deep :=
  RHINE_Protocol_NSDI23_Revision.Attack_Delegated_Case_1.proof
#semantics_holds_axioms TamarinProofs.Large.rhine.rhine_model.Attack_Delegated_Case_1.holds via RHINE_Protocol_NSDI23_Revision.Attack_Delegated_Case_1.proof
