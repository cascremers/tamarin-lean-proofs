import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR4_SmHh.Proofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR4_SmHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PR4_SmHh.onlyonce3` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/PR4_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR4_SmHh.onlyonce3.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PR4_SmHh.deep _root_.PR4_SmHh.onlyonce3.deep :=
  PR4_SmHh.onlyonce3.semantics_iff.2 PR4_SmHh.onlyonce3_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR4_SmHh.onlyonce3.holds via PR4_SmHh.onlyonce3_proof
