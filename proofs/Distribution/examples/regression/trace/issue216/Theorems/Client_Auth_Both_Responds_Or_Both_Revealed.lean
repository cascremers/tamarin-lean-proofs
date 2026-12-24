import Distribution.examples.regression.trace.issue216.Replay.Client_Auth_Both_Responds_Or_Both_Revealed
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CTA.Client_Auth_Both_Responds_Or_Both_Revealed` of `examples/regression/trace/issue216.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.issue216.Client_Auth_Both_Responds_Or_Both_Revealed.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CTA.deep _root_.CTA.Client_Auth_Both_Responds_Or_Both_Revealed.deep :=
  CTA.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.issue216.Client_Auth_Both_Responds_Or_Both_Revealed.fails via CTA.Replay.refutation
