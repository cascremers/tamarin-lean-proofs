import Distribution.examples.csf26_ac.jcs19_xor_UD.CH07_pair.Csf26CH07PairAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CH07.recentalive_tag` of `examples/csf26-ac/jcs19-xor-UD/CH07_pair.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.CH07_pair.recentalive_tag.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CH07.deep _root_.CH07.recentalive_tag.deep :=
  CH07.Replay.recentalive_tag_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.CH07_pair.recentalive_tag.fails via CH07.Replay.recentalive_tag_refutation
