import Distribution.examples.sp14.group_joux.Variants.executable_generationtest.GroupJouxParticipants3Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `group_joux_executable_generationtest.create_3_participants` of `examples/sp14/group_joux+executable+generationtest.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sp14.group_joux_executable_generationtest.create_3_participants.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.group_joux_executable_generationtest.deep _root_.group_joux_executable_generationtest.create_3_participants.deep :=
  group_joux_executable_generationtest.Replay.create_3_participants_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sp14.group_joux_executable_generationtest.create_3_participants.holds via group_joux_executable_generationtest.Replay.create_3_participants_proof
