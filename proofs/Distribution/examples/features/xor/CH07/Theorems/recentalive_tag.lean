import Distribution.examples.features.xor.CH07.Replay.recentalive_tag
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CH07.recentalive_tag` of `examples/features/xor/CH07.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.CH07.recentalive_tag.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CH07.deep _root_.CH07.recentalive_tag.deep :=
  CH07.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.CH07.recentalive_tag.fails via CH07.Replay.refutation
