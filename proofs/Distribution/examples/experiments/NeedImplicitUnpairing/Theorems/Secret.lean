import Distribution.examples.experiments.NeedImplicitUnpairing.Proofs
import Distribution.examples.experiments.NeedImplicitUnpairing.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NeedImplicitUnpairing.Secret` of `examples/experiments/NeedImplicitUnpairing.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.experiments.NeedImplicitUnpairing.Secret.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NeedImplicitUnpairing.deep _root_.NeedImplicitUnpairing.Secret.deep :=
  NeedImplicitUnpairing.Secret.semantics_iff.2 NeedImplicitUnpairing.Secret_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.experiments.NeedImplicitUnpairing.Secret.holds via NeedImplicitUnpairing.Secret_proof
