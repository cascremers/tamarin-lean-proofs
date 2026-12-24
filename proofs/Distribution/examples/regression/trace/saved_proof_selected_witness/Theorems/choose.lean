import Distribution.examples.regression.trace.saved_proof_selected_witness.Replay.choose
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SavedProofSelectedWitness.choose` of `examples/regression/trace/saved-proof-selected-witness.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.saved_proof_selected_witness.choose.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SavedProofSelectedWitness.deep _root_.SavedProofSelectedWitness.choose.deep :=
  SavedProofSelectedWitness.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.saved_proof_selected_witness.choose.holds via SavedProofSelectedWitness.Replay.proof
