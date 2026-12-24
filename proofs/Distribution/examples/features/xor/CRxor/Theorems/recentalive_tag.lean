import Distribution.examples.features.xor.CRxor.Replay.recentalive_tag
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CRXOR.recentalive_tag` of `examples/features/xor/CRxor.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.CRxor.recentalive_tag.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CRXOR.deep _root_.CRXOR.recentalive_tag.deep :=
  CRXOR.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.CRxor.recentalive_tag.fails via CRXOR.Replay.refutation
