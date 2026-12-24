import External.rhine.rhine_model.Normal_Resolution_Child_T2_Update
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `RHINE_Protocol_NSDI23_Revision.Normal_Resolution_Child_T2_Update` of `corpus-large/rhine/rhine-model.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.rhine.rhine_model.Normal_Resolution_Child_T2_Update.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.RHINE_Protocol_NSDI23_Revision.deep _root_.RHINE_Protocol_NSDI23_Revision.Normal_Resolution_Child_T2_Update.deep :=
  RHINE_Protocol_NSDI23_Revision.Normal_Resolution_Child_T2_Update.refutation
#semantics_holds_axioms TamarinProofs.Large.rhine.rhine_model.Normal_Resolution_Child_T2_Update.fails via RHINE_Protocol_NSDI23_Revision.Normal_Resolution_Child_T2_Update.refutation
