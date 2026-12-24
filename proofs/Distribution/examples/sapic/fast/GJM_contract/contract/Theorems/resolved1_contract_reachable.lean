import Distribution.examples.sapic.fast.GJM_contract.contract.Replay.resolved1_contract_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Contract.resolved1_contract_reachable` of `examples/sapic/fast/GJM-contract/contract.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.GJM_contract.contract.resolved1_contract_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Contract.deep _root_.Contract.resolved1_contract_reachable.deep :=
  Contract.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.GJM_contract.contract.resolved1_contract_reachable.holds via Contract.Replay.proof
