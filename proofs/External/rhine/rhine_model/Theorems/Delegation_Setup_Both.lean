import External.rhine.rhine_model.Delegation_Setup_Both
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `RHINE_Protocol_NSDI23_Revision.Delegation_Setup_Both` of `corpus-large/rhine/rhine-model.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.rhine.rhine_model.Delegation_Setup_Both.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.RHINE_Protocol_NSDI23_Revision.deep _root_.RHINE_Protocol_NSDI23_Revision.Delegation_Setup_Both.deep :=
  RHINE_Protocol_NSDI23_Revision.Delegation_Setup_Both.proof
#semantics_holds_axioms TamarinProofs.Large.rhine.rhine_model.Delegation_Setup_Both.holds via RHINE_Protocol_NSDI23_Revision.Delegation_Setup_Both.proof
