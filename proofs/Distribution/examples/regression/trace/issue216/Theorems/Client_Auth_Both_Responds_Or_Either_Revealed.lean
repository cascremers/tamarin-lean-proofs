import Distribution.examples.regression.trace.issue216.Proofs
import Distribution.examples.regression.trace.issue216.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CTA.Client_Auth_Both_Responds_Or_Either_Revealed` of `examples/regression/trace/issue216.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.issue216.Client_Auth_Both_Responds_Or_Either_Revealed.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CTA.deep _root_.CTA.Client_Auth_Both_Responds_Or_Either_Revealed.deep :=
  CTA.Client_Auth_Both_Responds_Or_Either_Revealed.semantics_iff.2 CTA.Client_Auth_Both_Responds_Or_Either_Revealed_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.issue216.Client_Auth_Both_Responds_Or_Either_Revealed.holds via CTA.Client_Auth_Both_Responds_Or_Either_Revealed_proof
