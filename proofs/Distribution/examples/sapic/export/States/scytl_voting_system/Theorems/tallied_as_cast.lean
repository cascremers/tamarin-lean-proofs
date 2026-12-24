import Distribution.examples.sapic.export.States.scytl_voting_system.ScytlTalliedProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Scytl_Voting_System.tallied_as_cast` of `examples/sapic/export/States/scytl-voting-system.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.States.scytl_voting_system.tallied_as_cast.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Scytl_Voting_System.deep _root_.Scytl_Voting_System.tallied_as_cast.deep :=
  Scytl_Voting_System.tallied_as_cast_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.States.scytl_voting_system.tallied_as_cast.holds via Scytl_Voting_System.tallied_as_cast_proof
