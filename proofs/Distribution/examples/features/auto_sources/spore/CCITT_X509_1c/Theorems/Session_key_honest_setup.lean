import Distribution.examples.features.auto_sources.spore.CCITT_X509_1c.Replay.Session_key_honest_setup
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CcittX509_1c.Session_key_honest_setup` of `examples/features/auto-sources/spore/CCITT_X509_1c.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.CCITT_X509_1c.Session_key_honest_setup.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CcittX509_1c.deep _root_.CcittX509_1c.Session_key_honest_setup.deep :=
  CcittX509_1c.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.CCITT_X509_1c.Session_key_honest_setup.holds via CcittX509_1c.Replay.proof
