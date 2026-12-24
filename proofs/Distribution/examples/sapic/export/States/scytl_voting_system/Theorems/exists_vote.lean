import Distribution.examples.sapic.export.States.scytl_voting_system.Replay.exists_vote
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Scytl_Voting_System.exists_vote` of `examples/sapic/export/States/scytl-voting-system.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.States.scytl_voting_system.exists_vote.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Scytl_Voting_System.deep _root_.Scytl_Voting_System.exists_vote.deep :=
  Scytl_Voting_System.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.States.scytl_voting_system.exists_vote.holds via Scytl_Voting_System.Replay.proof
