import Distribution.examples.sp14.STR_signed.Variants.executable_secure.StrSignedReachable4Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `STR_signed_executable_secure.key_reachable_4` of `examples/sp14/STR_signed+executable+secure.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sp14.STR_signed_executable_secure.key_reachable_4.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.STR_signed_executable_secure.deep _root_.STR_signed_executable_secure.key_reachable_4.deep :=
  STR_signed_executable_secure.Replay.key_reachable_4_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sp14.STR_signed_executable_secure.key_reachable_4.holds via STR_signed_executable_secure.Replay.key_reachable_4_proof
