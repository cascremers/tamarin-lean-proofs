import Distribution.examples.features.xor.obsolete.CHx.Replay.recentalive_tag
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CHx.recentalive_tag` of `examples/features/xor/obsolete/CHx.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.obsolete.CHx.recentalive_tag.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CHx.deep _root_.CHx.recentalive_tag.deep :=
  CHx.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.obsolete.CHx.recentalive_tag.fails via CHx.Replay.refutation
