import Distribution.examples.sapic.export.States.scytl_voting_system.ScytlSingleVoteProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Scytl_Voting_System.single_vote` of `examples/sapic/export/States/scytl-voting-system.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.States.scytl_voting_system.single_vote.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Scytl_Voting_System.deep _root_.Scytl_Voting_System.single_vote.deep :=
  Scytl_Voting_System.single_vote_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.States.scytl_voting_system.single_vote.holds via Scytl_Voting_System.single_vote_proof
