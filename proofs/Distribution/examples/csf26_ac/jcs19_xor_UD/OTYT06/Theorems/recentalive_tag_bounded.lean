import Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.AcOTYT06RecentTagProofs
import Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OTYT06.recentalive_tag_bounded` of `examples/csf26-ac/jcs19-xor-UD/OTYT06.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.recentalive_tag_bounded.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTYT06.deep _root_.OTYT06.recentalive_tag_bounded.deep :=
  OTYT06.recentalive_tag_bounded.semantics_iff.2 OTYT06.AcAuthentication.recentalive_tag_bounded_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.recentalive_tag_bounded.holds via OTYT06.AcAuthentication.recentalive_tag_bounded_proof
