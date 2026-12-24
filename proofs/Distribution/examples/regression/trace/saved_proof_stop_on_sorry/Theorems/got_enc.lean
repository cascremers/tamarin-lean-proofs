import Distribution.examples.regression.trace.saved_proof_stop_on_sorry.Replay.got_enc
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SavedProofProveStopOnSorry.got_enc` of `examples/regression/trace/saved-proof-stop-on-sorry.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.saved_proof_stop_on_sorry.got_enc.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SavedProofProveStopOnSorry.deep _root_.SavedProofProveStopOnSorry.got_enc.deep :=
  SavedProofProveStopOnSorry.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.saved_proof_stop_on_sorry.got_enc.holds via SavedProofProveStopOnSorry.Replay.proof
