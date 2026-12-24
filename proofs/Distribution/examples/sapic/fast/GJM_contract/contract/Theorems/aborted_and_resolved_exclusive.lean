import Distribution.examples.sapic.fast.GJM_contract.contract.Proofs
import Distribution.examples.sapic.fast.GJM_contract.contract.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Contract.aborted_and_resolved_exclusive` of `examples/sapic/fast/GJM-contract/contract.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.GJM_contract.contract.aborted_and_resolved_exclusive.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Contract.deep _root_.Contract.aborted_and_resolved_exclusive.deep :=
  Contract.aborted_and_resolved_exclusive.semantics_iff.2 Contract.aborted_and_resolved_exclusive_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.GJM_contract.contract.aborted_and_resolved_exclusive.holds via Contract.aborted_and_resolved_exclusive_proof
