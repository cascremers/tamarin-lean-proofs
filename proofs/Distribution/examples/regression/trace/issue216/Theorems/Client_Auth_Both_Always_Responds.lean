import Distribution.examples.regression.trace.issue216.Replay.Client_Auth_Both_Always_Responds
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CTA.Client_Auth_Both_Always_Responds` of `examples/regression/trace/issue216.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.issue216.Client_Auth_Both_Always_Responds.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CTA.deep _root_.CTA.Client_Auth_Both_Always_Responds.deep :=
  CTA.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.issue216.Client_Auth_Both_Always_Responds.fails via CTA.Replay.refutation
