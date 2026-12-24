import Distribution.examples.features.xor.Shared.PrintedFeatureStateLAK06TagAgreementProofs
import Distribution.examples.features.xor.Shared.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.features.xor.Shared.PrintedFeatureStateLAK06TagAgreementProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `LAK06_state.noninjectiveagreementTAG` of `examples/features/xor/LAK06_state_attack-nonInjectiveAgreementReader.spthy`, `examples/features/xor/LAK06_state_proof-executability.spthy`, `examples/features/xor/LAK06_state_proof-nonInjectiveAgreementTag.spthy`, `examples/features/xor/LAK06_state_proof-secrecy.spthy` holds in Tamarin's trace semantics. -/
theorem LAK06_state.noninjectiveagreementTAG.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV LAK06_state.deep LAK06_state.noninjectiveagreementTAG.deep :=
  LAK06_state.noninjectiveagreementTAG.semantics_iff.2 LAK06_state.TagAgreement.noninjectiveagreementTAG_proof
#semantics_holds_axioms LAK06_state.noninjectiveagreementTAG.holds via LAK06_state.TagAgreement.noninjectiveagreementTAG_proof
