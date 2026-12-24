import Distribution.examples.sapic.slow.NSL.nsl_no_as_untagged.Replay.sanity2
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NeedhamSchroeder.sanity2` of `examples/sapic/slow/NSL/nsl-no_as-untagged.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.slow.NSL.nsl_no_as_untagged.sanity2.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NeedhamSchroeder.deep _root_.NeedhamSchroeder.sanity2.deep :=
  NeedhamSchroeder.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.slow.NSL.nsl_no_as_untagged.sanity2.fails via NeedhamSchroeder.Replay.refutation
