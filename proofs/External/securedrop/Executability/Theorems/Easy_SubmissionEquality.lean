import External.securedrop.Executability.Easy_SubmissionEquality
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SecureDrop.Easy_SubmissionEquality` of `corpus-large/securedrop/Executability.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.securedrop.Executability.Easy_SubmissionEquality.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SecureDrop.deep _root_.SecureDrop.Easy_SubmissionEquality.deep :=
  SecureDrop.Easy_SubmissionEquality.proof
#semantics_holds_axioms TamarinProofs.Large.securedrop.Executability.Easy_SubmissionEquality.holds via SecureDrop.Easy_SubmissionEquality.proof
