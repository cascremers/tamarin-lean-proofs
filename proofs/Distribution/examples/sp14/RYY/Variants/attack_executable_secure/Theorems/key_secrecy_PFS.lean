import Distribution.examples.sp14.RYY.Variants.attack_executable_secure.Replay.key_secrecy_PFS
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `RYY_attack_executable_secure.key_secrecy_PFS` of `examples/sp14/RYY+attack+executable+secure.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sp14.RYY_attack_executable_secure.key_secrecy_PFS.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.RYY_attack_executable_secure.deep _root_.RYY_attack_executable_secure.key_secrecy_PFS.deep :=
  RYY_attack_executable_secure.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.sp14.RYY_attack_executable_secure.key_secrecy_PFS.fails via RYY_attack_executable_secure.Replay.refutation
