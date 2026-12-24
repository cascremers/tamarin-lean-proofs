import Distribution.examples.ake.bilinear.Scott.Replay.key_agreement_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Scott.key_agreement_reachable` of `examples/ake/bilinear/Scott.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ake.bilinear.Scott.key_agreement_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Scott.deep _root_.Scott.key_agreement_reachable.deep :=
  Scott.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.ake.bilinear.Scott.key_agreement_reachable.holds via Scott.Replay.proof
