import Distribution.examples.csf26_ac.jcs19_xor_UD.CH07.ACXorCH07Proofs
import Distribution.examples.csf26_ac.jcs19_xor_UD.CH07.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CH07.noninjectiveagreement_reader` of `examples/csf26-ac/jcs19-xor-UD/CH07.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.CH07.noninjectiveagreement_reader.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CH07.deep _root_.CH07.noninjectiveagreement_reader.deep :=
  CH07.noninjectiveagreement_reader.semantics_iff.2 CH07.noninjectiveagreement_reader_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.CH07.noninjectiveagreement_reader.holds via CH07.noninjectiveagreement_reader_proof
