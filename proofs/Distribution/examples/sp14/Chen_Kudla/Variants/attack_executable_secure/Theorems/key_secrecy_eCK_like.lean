import Distribution.examples.sp14.Chen_Kudla.Variants.attack_executable_secure.Replay.key_secrecy_eCK_like
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Chen_Kudla_attack_executable_secure.key_secrecy_eCK_like` of `examples/sp14/Chen_Kudla+attack+executable+secure.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sp14.Chen_Kudla_attack_executable_secure.key_secrecy_eCK_like.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Chen_Kudla_attack_executable_secure.deep _root_.Chen_Kudla_attack_executable_secure.key_secrecy_eCK_like.deep :=
  Chen_Kudla_attack_executable_secure.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.sp14.Chen_Kudla_attack_executable_secure.key_secrecy_eCK_like.fails via Chen_Kudla_attack_executable_secure.Replay.refutation
