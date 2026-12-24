import Distribution.examples.jcs19_xor.LD07.XorLD07RecentTagProofs
import Distribution.examples.jcs19_xor.LD07.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LD07.recentalive_tag_bounded` of `examples/jcs19-xor/LD07.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs19_xor.LD07.recentalive_tag_bounded.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LD07.deep _root_.LD07.recentalive_tag_bounded.deep :=
  LD07.recentalive_tag_bounded.semantics_iff.2 LD07.Alive.recentalive_tag_bounded_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs19_xor.LD07.recentalive_tag_bounded.holds via LD07.Alive.recentalive_tag_bounded_proof
