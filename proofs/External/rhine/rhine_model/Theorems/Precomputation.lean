import External.rhine.rhine_model.Precomputation
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `RHINE_Protocol_NSDI23_Revision.Precomputation` of `corpus-large/rhine/rhine-model.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.rhine.rhine_model.Precomputation.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.RHINE_Protocol_NSDI23_Revision.deep _root_.RHINE_Protocol_NSDI23_Revision.Precomputation.deep :=
  RHINE_Protocol_NSDI23_Revision.Precomputation.proof
#semantics_holds_axioms TamarinProofs.Large.rhine.rhine_model.Precomputation.holds via RHINE_Protocol_NSDI23_Revision.Precomputation.proof
