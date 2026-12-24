import Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06.AcLAK06TagAgreementProofs
import Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LAK06.noninjectiveagreementTAG` of `examples/csf26-ac/jcs19-xor-UD/LAK06.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06.noninjectiveagreementTAG.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06.deep _root_.LAK06.noninjectiveagreementTAG.deep :=
  LAK06.noninjectiveagreementTAG.semantics_iff.2 LAK06.NamedAgreement.noninjectiveagreementTAG_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06.noninjectiveagreementTAG.holds via LAK06.NamedAgreement.noninjectiveagreementTAG_proof
