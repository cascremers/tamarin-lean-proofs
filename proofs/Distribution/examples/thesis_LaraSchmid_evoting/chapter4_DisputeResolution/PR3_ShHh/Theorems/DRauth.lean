import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR3_ShHh.Proofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR3_ShHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR3_ShHh.DRauth` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/PR3_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR3_ShHh.DRauth.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR3_ShHh.deep _root_.PR3_ShHh.DRauth.deep :=
  PR3_ShHh.DRauth.semantics_iff.2 PR3_ShHh.DRauth_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR3_ShHh.DRauth.holds via PR3_ShHh.DRauth_proof
