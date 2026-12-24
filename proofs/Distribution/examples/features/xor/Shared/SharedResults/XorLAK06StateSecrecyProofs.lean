import Distribution.examples.features.xor.Shared.XorLAK06StateSecrecyProofs
import Distribution.examples.features.xor.Shared.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.features.xor.Shared.XorLAK06StateSecrecyProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `LAK06_state.helpingStackHash` of `examples/features/xor/LAK06_state_attack-nonInjectiveAgreementReader.spthy`, `examples/features/xor/LAK06_state_proof-executability.spthy`, `examples/features/xor/LAK06_state_proof-nonInjectiveAgreementTag.spthy`, `examples/features/xor/LAK06_state_proof-secrecy.spthy` holds in Tamarin's trace semantics. -/
theorem LAK06_state.helpingStackHash.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV LAK06_state.deep LAK06_state.helpingStackHash.deep :=
  LAK06_state.helpingStackHash.semantics_iff.2 LAK06_state.helpingStackHash_proof
#semantics_holds_axioms LAK06_state.helpingStackHash.holds via LAK06_state.helpingStackHash_proof

/-- `LAK06_state.helpingUpdateKey` of `examples/features/xor/LAK06_state_attack-nonInjectiveAgreementReader.spthy`, `examples/features/xor/LAK06_state_proof-executability.spthy`, `examples/features/xor/LAK06_state_proof-nonInjectiveAgreementTag.spthy`, `examples/features/xor/LAK06_state_proof-secrecy.spthy` holds in Tamarin's trace semantics. -/
theorem LAK06_state.helpingUpdateKey.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV LAK06_state.deep LAK06_state.helpingUpdateKey.deep :=
  LAK06_state.helpingUpdateKey.semantics_iff.2 LAK06_state.helpingUpdateKey_proof
#semantics_holds_axioms LAK06_state.helpingUpdateKey.holds via LAK06_state.helpingUpdateKey_proof
