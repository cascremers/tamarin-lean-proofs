import Distribution.examples.features.auto_sources.spore.WooLam_Pi_f.WooLamPiSecrecyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WooLamPi_f.Secrecy` of `examples/features/auto-sources/spore/WooLam_Pi_f.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.WooLam_Pi_f.Secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WooLamPi_f.deep _root_.WooLamPi_f.Secrecy.deep :=
  WooLamPi_f.Secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.WooLam_Pi_f.Secrecy.holds via WooLamPi_f.Secrecy_proof
