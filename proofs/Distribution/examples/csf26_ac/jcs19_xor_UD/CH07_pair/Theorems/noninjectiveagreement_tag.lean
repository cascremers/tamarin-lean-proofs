import Distribution.examples.csf26_ac.jcs19_xor_UD.CH07_pair.Replay.noninjectiveagreement_tag
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CH07.noninjectiveagreement_tag` of `examples/csf26-ac/jcs19-xor-UD/CH07_pair.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.CH07_pair.noninjectiveagreement_tag.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CH07.deep _root_.CH07.noninjectiveagreement_tag.deep :=
  CH07.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.CH07_pair.noninjectiveagreement_tag.fails via CH07.Replay.refutation
