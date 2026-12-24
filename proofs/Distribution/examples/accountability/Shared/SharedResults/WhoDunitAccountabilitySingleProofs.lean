import Distribution.examples.accountability.Shared.WhoDunitAccountabilitySingleProofs
import Distribution.examples.accountability.Shared.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.accountability.Shared.WhoDunitAccountabilitySingleProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `WhoDunit.acc_blamed_single` of `examples/accountability/csf21-acc-unbounded/previous/whodunit.spthy`, `examples/accountability/masters-thesis-morio/WhoDunit.spthy` holds in Tamarin's trace semantics. -/
theorem WhoDunit.acc_blamed_single.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV WhoDunit.deep WhoDunit.acc_blamed_single.deep :=
  WhoDunit.acc_blamed_single.semantics_iff.2 WhoDunit.acc_blamed_single_proof
#semantics_holds_axioms WhoDunit.acc_blamed_single.holds via WhoDunit.acc_blamed_single_proof
