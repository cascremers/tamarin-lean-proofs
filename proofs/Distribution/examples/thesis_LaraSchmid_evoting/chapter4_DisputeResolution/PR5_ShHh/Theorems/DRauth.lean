import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR5_ShHh.Proofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR5_ShHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR5_ShHh.DRauth` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/PR5_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR5_ShHh.DRauth.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR5_ShHh.deep _root_.PR5_ShHh.DRauth.deep :=
  PR5_ShHh.DRauth.semantics_iff.2 PR5_ShHh.DRauth_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR5_ShHh.DRauth.holds via PR5_ShHh.DRauth_proof
