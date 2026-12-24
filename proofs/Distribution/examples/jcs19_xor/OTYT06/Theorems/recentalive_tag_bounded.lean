import Distribution.examples.jcs19_xor.OTYT06.XorOTYT06RecentTagProofs
import Distribution.examples.jcs19_xor.OTYT06.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OTYT06.recentalive_tag_bounded` of `examples/jcs19-xor/OTYT06.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs19_xor.OTYT06.recentalive_tag_bounded.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTYT06.deep _root_.OTYT06.recentalive_tag_bounded.deep :=
  OTYT06.recentalive_tag_bounded.semantics_iff.2 OTYT06.Alive.recentalive_tag_bounded_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs19_xor.OTYT06.recentalive_tag_bounded.holds via OTYT06.Alive.recentalive_tag_bounded_proof
