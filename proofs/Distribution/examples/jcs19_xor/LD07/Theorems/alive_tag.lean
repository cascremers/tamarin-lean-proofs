import Distribution.examples.jcs19_xor.LD07.XorLD07AliveProofs
import Distribution.examples.jcs19_xor.LD07.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LD07.alive_tag` of `examples/jcs19-xor/LD07.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs19_xor.LD07.alive_tag.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LD07.deep _root_.LD07.alive_tag.deep :=
  LD07.alive_tag.semantics_iff.2 LD07.Alive.alive_tag_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs19_xor.LD07.alive_tag.holds via LD07.Alive.alive_tag_proof
