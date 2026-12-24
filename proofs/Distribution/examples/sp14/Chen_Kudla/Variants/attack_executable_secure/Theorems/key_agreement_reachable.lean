import Distribution.examples.sp14.Chen_Kudla.Variants.attack_executable_secure.Replay.key_agreement_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Chen_Kudla_attack_executable_secure.key_agreement_reachable` of `examples/sp14/Chen_Kudla+attack+executable+secure.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sp14.Chen_Kudla_attack_executable_secure.key_agreement_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Chen_Kudla_attack_executable_secure.deep _root_.Chen_Kudla_attack_executable_secure.key_agreement_reachable.deep :=
  Chen_Kudla_attack_executable_secure.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sp14.Chen_Kudla_attack_executable_secure.key_agreement_reachable.holds via Chen_Kudla_attack_executable_secure.Replay.proof
