import Distribution.examples.sapic.fast.basic.typing4.Replay.sanity
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Typing.sanity` of `examples/sapic/fast/basic/typing4.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.typing4.sanity.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Typing.deep _root_.Typing.sanity.deep :=
  Typing.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.typing4.sanity.holds via Typing.Replay.proof
