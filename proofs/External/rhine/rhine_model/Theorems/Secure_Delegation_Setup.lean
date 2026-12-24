import External.rhine.rhine_model.Secure_Delegation_Setup
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `RHINE_Protocol_NSDI23_Revision.Secure_Delegation_Setup` of `corpus-large/rhine/rhine-model.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.rhine.rhine_model.Secure_Delegation_Setup.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.RHINE_Protocol_NSDI23_Revision.deep _root_.RHINE_Protocol_NSDI23_Revision.Secure_Delegation_Setup.deep :=
  RHINE_Protocol_NSDI23_Revision.Secure_Delegation_Setup.proof
#semantics_holds_axioms TamarinProofs.Large.rhine.rhine_model.Secure_Delegation_Setup.holds via RHINE_Protocol_NSDI23_Revision.Secure_Delegation_Setup.proof
