import Distribution.examples.experiments.Partial_Eval_RoleScript.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `RoleScript.secrecy` of `examples/experiments/Partial_Eval_RoleScript.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.experiments.Partial_Eval_RoleScript.secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.RoleScript.deep _root_.RoleScript.secrecy.deep :=
  RoleScript.Proofs.secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.experiments.Partial_Eval_RoleScript.secrecy.holds via RoleScript.Proofs.secrecy_proof
