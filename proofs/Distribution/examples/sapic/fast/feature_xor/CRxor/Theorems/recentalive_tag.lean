import Distribution.examples.sapic.fast.feature_xor.CRxor.Replay.recentalive_tag
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CRXOR.recentalive_tag` of `examples/sapic/fast/feature-xor/CRxor.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_xor.CRxor.recentalive_tag.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CRXOR.deep _root_.CRXOR.recentalive_tag.deep :=
  CRXOR.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_xor.CRxor.recentalive_tag.holds via CRXOR.Replay.proof
