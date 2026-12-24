import Distribution.examples.ake.bilinear.RYY_PFS.Replay.key_agreement_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `RYY.key_agreement_reachable` of `examples/ake/bilinear/RYY_PFS.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ake.bilinear.RYY_PFS.key_agreement_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.RYY.deep _root_.RYY.key_agreement_reachable.deep :=
  RYY.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.ake.bilinear.RYY_PFS.key_agreement_reachable.holds via RYY.Replay.proof
