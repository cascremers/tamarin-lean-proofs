import External.securedrop.Executability.Agreement_Source
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SecureDrop.Agreement_Source` of `corpus-large/securedrop/Executability.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.securedrop.Executability.Agreement_Source.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SecureDrop.deep _root_.SecureDrop.Agreement_Source.deep :=
  SecureDrop.Agreement_Source.proof
#semantics_holds_axioms TamarinProofs.Large.securedrop.Executability.Agreement_Source.holds via SecureDrop.Agreement_Source.proof
