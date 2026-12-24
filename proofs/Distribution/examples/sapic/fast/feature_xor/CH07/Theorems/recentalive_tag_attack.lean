import Distribution.examples.sapic.fast.feature_xor.CH07.Replay.recentalive_tag_attack
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CH07.recentalive_tag_attack` of `examples/sapic/fast/feature-xor/CH07.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_xor.CH07.recentalive_tag_attack.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CH07.deep _root_.CH07.recentalive_tag_attack.deep :=
  CH07.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_xor.CH07.recentalive_tag_attack.holds via CH07.Replay.proof
