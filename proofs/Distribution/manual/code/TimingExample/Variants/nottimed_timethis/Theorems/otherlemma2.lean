import Distribution.manual.code.TimingExample.Variants.nottimed_timethis.Replay.otherlemma2
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TimingExample_nottimed_timethis.otherlemma2` of `manual/code/TimingExample+nottimed+timethis.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.TimingExample_nottimed_timethis.otherlemma2.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TimingExample_nottimed_timethis.deep _root_.TimingExample_nottimed_timethis.otherlemma2.deep :=
  TimingExample_nottimed_timethis.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.TimingExample_nottimed_timethis.otherlemma2.holds via TimingExample_nottimed_timethis.Replay.proof
