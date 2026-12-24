import External.rhine.rhine_model.Normal_Resolution_Parent_T0
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `RHINE_Protocol_NSDI23_Revision.Normal_Resolution_Parent_T0` of `corpus-large/rhine/rhine-model.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.rhine.rhine_model.Normal_Resolution_Parent_T0.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.RHINE_Protocol_NSDI23_Revision.deep _root_.RHINE_Protocol_NSDI23_Revision.Normal_Resolution_Parent_T0.deep :=
  RHINE_Protocol_NSDI23_Revision.Normal_Resolution_Parent_T0.proof
#semantics_holds_axioms TamarinProofs.Large.rhine.rhine_model.Normal_Resolution_Parent_T0.holds via RHINE_Protocol_NSDI23_Revision.Normal_Resolution_Parent_T0.proof
