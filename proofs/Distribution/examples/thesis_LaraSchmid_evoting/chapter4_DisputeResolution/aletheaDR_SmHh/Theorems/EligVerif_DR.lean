import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_SmHh.ThAletheaDRSmHhBallotProofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_SmHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `aletheaDR_SmHh.EligVerif_DR` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/aletheaDR_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_SmHh.EligVerif_DR.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.aletheaDR_SmHh.deep _root_.aletheaDR_SmHh.EligVerif_DR.deep :=
  aletheaDR_SmHh.EligVerif_DR.semantics_iff.2 aletheaDR_SmHh.EligVerif_DR_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_SmHh.EligVerif_DR.holds via aletheaDR_SmHh.EligVerif_DR_proof
