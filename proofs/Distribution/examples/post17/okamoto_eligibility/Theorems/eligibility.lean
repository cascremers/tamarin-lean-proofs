import Distribution.examples.post17.okamoto_eligibility.Proofs
import Distribution.examples.post17.okamoto_eligibility.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Okamoto_Eligibilty.eligibility` of `examples/post17/okamoto_eligibility.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.post17.okamoto_eligibility.eligibility.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Okamoto_Eligibilty.deep _root_.Okamoto_Eligibilty.eligibility.deep :=
  Okamoto_Eligibilty.eligibility.semantics_iff.2 Okamoto_Eligibilty.Elig.eligibility_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.post17.okamoto_eligibility.eligibility.holds via Okamoto_Eligibilty.Elig.eligibility_proof
