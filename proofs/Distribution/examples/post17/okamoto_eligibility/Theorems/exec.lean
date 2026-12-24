import Distribution.examples.post17.okamoto_eligibility.Replay.exec
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Okamoto_Eligibilty.exec` of `examples/post17/okamoto_eligibility.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.post17.okamoto_eligibility.exec.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Okamoto_Eligibilty.deep _root_.Okamoto_Eligibilty.exec.deep :=
  Okamoto_Eligibilty.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.post17.okamoto_eligibility.exec.holds via Okamoto_Eligibilty.Replay.proof
