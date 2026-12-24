import External.emverify_visa_dda.Visa_DDA_Low_Fix.auth_to_terminal_minimal
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Visa_DDA_Low_Fix.auth_to_terminal_minimal` of `corpus-large/emverify-visa-dda/Visa_DDA_Low_Fix.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.emverify_visa_dda.Visa_DDA_Low_Fix.auth_to_terminal_minimal.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Visa_DDA_Low_Fix.deep _root_.Visa_DDA_Low_Fix.auth_to_terminal_minimal.deep :=
  Visa_DDA_Low_Fix.auth_to_terminal_minimal.proof
#semantics_holds_axioms TamarinProofs.Large.emverify_visa_dda.Visa_DDA_Low_Fix.auth_to_terminal_minimal.holds via Visa_DDA_Low_Fix.auth_to_terminal_minimal.proof
