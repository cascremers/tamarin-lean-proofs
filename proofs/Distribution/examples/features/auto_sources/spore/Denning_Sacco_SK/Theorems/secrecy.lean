import Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK.DenningSaccoSecrecyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Denning_Sacco_SK.secrecy` of `examples/features/auto-sources/spore/Denning-Sacco-SK.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK.secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Denning_Sacco_SK.deep _root_.Denning_Sacco_SK.secrecy.deep :=
  Denning_Sacco_SK.secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK.secrecy.holds via Denning_Sacco_SK.secrecy_proof
