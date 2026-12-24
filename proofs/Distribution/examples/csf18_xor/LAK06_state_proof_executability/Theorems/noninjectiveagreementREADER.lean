import Distribution.examples.csf18_xor.LAK06_state_proof_executability.Replay.noninjectiveagreementREADER
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LAK06_state_proof_executability.noninjectiveagreementREADER` of `examples/csf18-xor/LAK06_state_proof-executability.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf18_xor.LAK06_state_proof_executability.noninjectiveagreementREADER.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06_state_proof_executability.deep _root_.LAK06_state_proof_executability.noninjectiveagreementREADER.deep :=
  LAK06_state_proof_executability.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf18_xor.LAK06_state_proof_executability.noninjectiveagreementREADER.fails via LAK06_state_proof_executability.Replay.refutation
