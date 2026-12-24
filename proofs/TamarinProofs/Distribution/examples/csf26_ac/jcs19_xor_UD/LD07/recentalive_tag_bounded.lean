import Distribution.examples.csf26_ac.jcs19_xor_UD.LD07.AcLD07RecentTagProofs
import Generated.Correspondence.Distribution.examples.csf26_ac.jcs19_xor_UD.LD07.BeyondACXorLD07
import TamarinDyLean.SemanticsHolds

/-- `LD07.recentalive_tag_bounded` of `examples/csf26-ac/jcs19-xor-UD/LD07.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LD07.recentalive_tag_bounded.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LD07.deep _root_.LD07.recentalive_tag_bounded.deep :=
  LD07.recentalive_tag_bounded.semantics_iff.2 LD07.AcAuthentication.recentalive_tag_bounded_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LD07.recentalive_tag_bounded.holds via LD07.AcAuthentication.recentalive_tag_bounded_proof
