import External.securedrop.Executability.Agreement_Journalist
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SecureDrop.Agreement_Journalist` of `corpus-large/securedrop/Executability.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.securedrop.Executability.Agreement_Journalist.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SecureDrop.deep _root_.SecureDrop.Agreement_Journalist.deep :=
  SecureDrop.Agreement_Journalist.proof
#semantics_holds_axioms TamarinProofs.Large.securedrop.Executability.Agreement_Journalist.holds via SecureDrop.Agreement_Journalist.proof
