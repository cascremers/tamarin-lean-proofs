import Distribution.examples.features.xor.obsolete.CHx.Proofs
import Distribution.examples.features.xor.obsolete.CHx.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CHx.recentalive_reader` of `examples/features/xor/obsolete/CHx.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.obsolete.CHx.recentalive_reader.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CHx.deep _root_.CHx.recentalive_reader.deep :=
  CHx.recentalive_reader.semantics_iff.2 CHx.recentalive_reader_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.obsolete.CHx.recentalive_reader.holds via CHx.recentalive_reader_proof
