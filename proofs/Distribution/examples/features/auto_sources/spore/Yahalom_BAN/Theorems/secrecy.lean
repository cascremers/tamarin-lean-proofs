import Distribution.examples.features.auto_sources.spore.Yahalom_BAN.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Yahalom_BAN.secrecy` of `examples/features/auto-sources/spore/Yahalom_BAN.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom_BAN.secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yahalom_BAN.deep _root_.Yahalom_BAN.secrecy.deep :=
  Yahalom_BAN.secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Yahalom_BAN.secrecy.holds via Yahalom_BAN.secrecy_proof
