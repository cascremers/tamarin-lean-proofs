import Distribution.examples.sapic.export.States.scytl_voting_system.ScytlIntendedProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Scytl_Voting_System.cast_as_intended` of `examples/sapic/export/States/scytl-voting-system.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.States.scytl_voting_system.cast_as_intended.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Scytl_Voting_System.deep _root_.Scytl_Voting_System.cast_as_intended.deep :=
  Scytl_Voting_System.cast_as_intended_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.States.scytl_voting_system.cast_as_intended.holds via Scytl_Voting_System.cast_as_intended_proof
