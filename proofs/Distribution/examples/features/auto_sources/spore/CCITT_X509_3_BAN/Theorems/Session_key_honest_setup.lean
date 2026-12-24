import Distribution.examples.features.auto_sources.spore.CCITT_X509_3_BAN.Replay.Session_key_honest_setup
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CcittX509_3_BAN.Session_key_honest_setup` of `examples/features/auto-sources/spore/CCITT_X509_3_BAN.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.CCITT_X509_3_BAN.Session_key_honest_setup.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CcittX509_3_BAN.deep _root_.CcittX509_3_BAN.Session_key_honest_setup.deep :=
  CcittX509_3_BAN.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.CCITT_X509_3_BAN.Session_key_honest_setup.holds via CcittX509_3_BAN.Replay.proof
