import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR5_ShHm.Proofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR5_ShHm.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR5_ShHm.DRauth` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/PR5_ShHm.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR5_ShHm.DRauth.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR5_ShHm.deep _root_.PR5_ShHm.DRauth.deep :=
  PR5_ShHm.DRauth.semantics_iff.2 PR5_ShHm.DRauth_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR5_ShHm.DRauth.holds via PR5_ShHm.DRauth_proof
