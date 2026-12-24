import Distribution.examples.csf12.Artificial.ArtificialProofs
import Distribution.examples.csf12.Artificial.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Artificial.Fin_unique` of `examples/csf12/Artificial.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf12.Artificial.Fin_unique.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Artificial.deep _root_.Artificial.Fin_unique.deep :=
  Artificial.Fin_unique.semantics_iff.2 Artificial.Proofs.fin_unique
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf12.Artificial.Fin_unique.holds via Artificial.Proofs.fin_unique
