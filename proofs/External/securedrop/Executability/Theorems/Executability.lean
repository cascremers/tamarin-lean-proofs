import External.securedrop.Executability.Executability
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SecureDrop.Executability` of `corpus-large/securedrop/Executability.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.securedrop.Executability.Executability.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SecureDrop.deep _root_.SecureDrop.Executability.deep :=
  SecureDrop.Executability.proof
#semantics_holds_axioms TamarinProofs.Large.securedrop.Executability.Executability.holds via SecureDrop.Executability.proof
