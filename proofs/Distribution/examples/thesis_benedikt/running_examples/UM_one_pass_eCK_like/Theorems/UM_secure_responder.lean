import Distribution.examples.thesis_benedikt.running_examples.UM_one_pass_eCK_like.Proofs
import Distribution.examples.thesis_benedikt.running_examples.UM_one_pass_eCK_like.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `UM_one_pass_eCK_like.UM_secure_responder` of `examples/thesis-benedikt/running-examples/UM_one_pass_eCK_like.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_benedikt.running_examples.UM_one_pass_eCK_like.UM_secure_responder.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.UM_one_pass_eCK_like.deep _root_.UM_one_pass_eCK_like.UM_secure_responder.deep :=
  UM_one_pass_eCK_like.UM_secure_responder.semantics_iff.2 UM_one_pass_eCK_like.UM_secure_responder_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_benedikt.running_examples.UM_one_pass_eCK_like.UM_secure_responder.holds via UM_one_pass_eCK_like.UM_secure_responder_proof
