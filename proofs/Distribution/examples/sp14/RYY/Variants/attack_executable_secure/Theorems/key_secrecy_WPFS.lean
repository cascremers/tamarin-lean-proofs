import Distribution.examples.sp14.RYY.Variants.attack_executable_secure.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `RYY_attack_executable_secure.key_secrecy_WPFS` of `examples/sp14/RYY+attack+executable+secure.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sp14.RYY_attack_executable_secure.key_secrecy_WPFS.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.RYY_attack_executable_secure.deep _root_.RYY_attack_executable_secure.key_secrecy_WPFS.deep :=
  RYY_attack_executable_secure.key_secrecy_WPFS_of_same_rules
#semantics_holds_axioms TamarinProofs.Distribution.examples.sp14.RYY_attack_executable_secure.key_secrecy_WPFS.holds via RYY_attack_executable_secure.key_secrecy_WPFS_of_same_rules
