import Distribution.examples.csf18_xor.LAK06_state.Csf18StateLAK06ReaderAgreementProofs
import Distribution.examples.csf18_xor.LAK06_state.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LAK06_state.noninjectiveagreementREADER` of `examples/csf18-xor/LAK06_state.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf18_xor.LAK06_state.noninjectiveagreementREADER.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06_state.deep _root_.LAK06_state.noninjectiveagreementREADER.deep :=
  fun h => LAK06_state.noninjectiveagreementREADER_refutation (LAK06_state.noninjectiveagreementREADER.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf18_xor.LAK06_state.noninjectiveagreementREADER.fails via LAK06_state.noninjectiveagreementREADER_refutation
