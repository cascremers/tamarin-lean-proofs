import Distribution.examples.csf18_xor.LAK06_state_proof_secrecy.Replay.noninjectiveagreementREADER
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LAK06_state_proof_secrecy.noninjectiveagreementREADER` of `examples/csf18-xor/LAK06_state_proof-secrecy.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf18_xor.LAK06_state_proof_secrecy.noninjectiveagreementREADER.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06_state_proof_secrecy.deep _root_.LAK06_state_proof_secrecy.noninjectiveagreementREADER.deep :=
  LAK06_state_proof_secrecy.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf18_xor.LAK06_state_proof_secrecy.noninjectiveagreementREADER.fails via LAK06_state_proof_secrecy.Replay.refutation
