import Distribution.examples.features.xor.LAK06_state_proof_secrecy.Replay.noninjectiveagreementREADER
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LAK06_state.noninjectiveagreementREADER` of `examples/features/xor/LAK06_state_proof-secrecy.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.LAK06_state_proof_secrecy.noninjectiveagreementREADER.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06_state.deep _root_.LAK06_state.noninjectiveagreementREADER.deep :=
  LAK06_state.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.LAK06_state_proof_secrecy.noninjectiveagreementREADER.fails via LAK06_state.Replay.refutation
