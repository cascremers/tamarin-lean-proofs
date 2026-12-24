import Distribution.examples.accountability.Shared.SapicRWhoDunitProofs
import Distribution.examples.accountability.Shared.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.accountability.Shared.SapicRWhoDunitProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `WhoDunit.acc_blamed_inj` of `examples/accountability/csf21-acc-unbounded/previous/whodunit.spthy`, `examples/accountability/masters-thesis-morio/WhoDunit.spthy` holds in Tamarin's trace semantics. -/
theorem WhoDunit.acc_blamed_inj.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV WhoDunit.deep WhoDunit.acc_blamed_inj.deep :=
  WhoDunit.acc_blamed_inj.semantics_iff.2 WhoDunit.acc_blamed_inj_proof
#semantics_holds_axioms WhoDunit.acc_blamed_inj.holds via WhoDunit.acc_blamed_inj_proof

/-- `WhoDunit.acc_blamed_min` of `examples/accountability/csf21-acc-unbounded/previous/whodunit.spthy`, `examples/accountability/masters-thesis-morio/WhoDunit.spthy` holds in Tamarin's trace semantics. -/
theorem WhoDunit.acc_blamed_min.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV WhoDunit.deep WhoDunit.acc_blamed_min.deep :=
  WhoDunit.acc_blamed_min.semantics_iff.2 WhoDunit.acc_blamed_min_proof
#semantics_holds_axioms WhoDunit.acc_blamed_min.holds via WhoDunit.acc_blamed_min_proof

/-- `WhoDunit.acc_verif_empty` of `examples/accountability/csf21-acc-unbounded/previous/whodunit.spthy`, `examples/accountability/masters-thesis-morio/WhoDunit.spthy` holds in Tamarin's trace semantics. -/
theorem WhoDunit.acc_verif_empty.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV WhoDunit.deep WhoDunit.acc_verif_empty.deep :=
  WhoDunit.acc_verif_empty.semantics_iff.2 WhoDunit.acc_verif_empty_proof
#semantics_holds_axioms WhoDunit.acc_verif_empty.holds via WhoDunit.acc_verif_empty_proof
