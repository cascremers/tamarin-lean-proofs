import Distribution.examples.regression.trace.saved_proof_prove.Replay.got_enc
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SavedProofProve.got_enc` of `examples/regression/trace/saved-proof-prove.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.saved_proof_prove.got_enc.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SavedProofProve.deep _root_.SavedProofProve.got_enc.deep :=
  SavedProofProve.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.saved_proof_prove.got_enc.holds via SavedProofProve.Replay.proof
