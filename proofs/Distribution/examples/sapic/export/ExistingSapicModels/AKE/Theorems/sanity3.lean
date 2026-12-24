import Distribution.examples.sapic.export.ExistingSapicModels.AKE.Proofs
import Distribution.examples.sapic.export.ExistingSapicModels.AKE.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `AKE.sanity3` of `examples/sapic/export/ExistingSapicModels/AKE.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.ExistingSapicModels.AKE.sanity3.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.AKE.deep _root_.AKE.sanity3.deep :=
  AKE.sanity3.semantics_iff.2 AKE.sanity3_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.ExistingSapicModels.AKE.sanity3.holds via AKE.sanity3_proof
