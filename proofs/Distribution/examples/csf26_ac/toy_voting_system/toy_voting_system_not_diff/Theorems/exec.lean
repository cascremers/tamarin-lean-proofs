import Distribution.examples.csf26_ac.toy_voting_system.toy_voting_system_not_diff.ToyVotingSystemProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `toyVotingSystem.exec` of `examples/csf26-ac/toy_voting_system/toy_voting_system_not_diff.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.toy_voting_system.toy_voting_system_not_diff.exec.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.toyVotingSystem.deep _root_.toyVotingSystem.exec.deep :=
  toyVotingSystem.exec_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.toy_voting_system.toy_voting_system_not_diff.exec.holds via toyVotingSystem.exec_proof
