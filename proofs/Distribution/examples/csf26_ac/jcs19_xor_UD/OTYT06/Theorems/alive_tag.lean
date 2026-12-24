import Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.AcOTYT06AliveTagProofs
import Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OTYT06.alive_tag` of `examples/csf26-ac/jcs19-xor-UD/OTYT06.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.alive_tag.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTYT06.deep _root_.OTYT06.alive_tag.deep :=
  OTYT06.alive_tag.semantics_iff.2 OTYT06.AcAuthentication.alive_tag_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.alive_tag.holds via OTYT06.AcAuthentication.alive_tag_proof
