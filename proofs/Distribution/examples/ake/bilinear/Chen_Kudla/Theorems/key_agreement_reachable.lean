import Distribution.examples.ake.bilinear.Chen_Kudla.Replay.key_agreement_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Chen_Kudla.key_agreement_reachable` of `examples/ake/bilinear/Chen_Kudla.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ake.bilinear.Chen_Kudla.key_agreement_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Chen_Kudla.deep _root_.Chen_Kudla.key_agreement_reachable.deep :=
  Chen_Kudla.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.ake.bilinear.Chen_Kudla.key_agreement_reachable.holds via Chen_Kudla.Replay.proof
