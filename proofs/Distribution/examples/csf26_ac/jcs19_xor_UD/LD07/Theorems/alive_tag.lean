import Distribution.examples.csf26_ac.jcs19_xor_UD.LD07.AcLD07AliveTagProofs
import Distribution.examples.csf26_ac.jcs19_xor_UD.LD07.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LD07.alive_tag` of `examples/csf26-ac/jcs19-xor-UD/LD07.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LD07.alive_tag.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LD07.deep _root_.LD07.alive_tag.deep :=
  LD07.alive_tag.semantics_iff.2 LD07.AcAuthentication.alive_tag_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LD07.alive_tag.holds via LD07.AcAuthentication.alive_tag_proof
