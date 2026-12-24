import Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06.ACXorLAK06Proofs
import Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LAK06.helpingSecrecy` of `examples/csf26-ac/jcs19-xor-UD/LAK06.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06.helpingSecrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06.deep _root_.LAK06.helpingSecrecy.deep :=
  LAK06.helpingSecrecy.semantics_iff.2 LAK06.helpingSecrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06.helpingSecrecy.holds via LAK06.helpingSecrecy_proof
