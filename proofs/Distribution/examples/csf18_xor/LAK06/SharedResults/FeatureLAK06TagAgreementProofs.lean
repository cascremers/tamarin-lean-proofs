import Distribution.examples.csf18_xor.LAK06.FeatureLAK06TagAgreementProofs
import Distribution.examples.csf18_xor.LAK06.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf18_xor.LAK06.FeatureLAK06TagAgreementProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `LAK06.noninjectiveagreementTAG` of `examples/csf18-xor/LAK06.spthy`, `examples/features/xor/LAK06.spthy`, `examples/jcs19-xor/LAK06.spthy` holds in Tamarin's trace semantics. -/
theorem LAK06.noninjectiveagreementTAG.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV LAK06.deep LAK06.noninjectiveagreementTAG.deep :=
  LAK06.noninjectiveagreementTAG.semantics_iff.2 LAK06.TagAgreement.noninjectiveagreementTAG_proof
#semantics_holds_axioms LAK06.noninjectiveagreementTAG.holds via LAK06.TagAgreement.noninjectiveagreementTAG_proof
