import Distribution.examples.sapic.slow.NSL.nsl_no_as_untagged.Replay.sanity1
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NeedhamSchroeder.sanity1` of `examples/sapic/slow/NSL/nsl-no_as-untagged.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.slow.NSL.nsl_no_as_untagged.sanity1.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NeedhamSchroeder.deep _root_.NeedhamSchroeder.sanity1.deep :=
  NeedhamSchroeder.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.slow.NSL.nsl_no_as_untagged.sanity1.fails via NeedhamSchroeder.Replay.refutation
