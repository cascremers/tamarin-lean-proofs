import Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06_state.ACXorLAK06StateProofs
import Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06_state.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LAK06_state.helpingStackHash` of `examples/csf26-ac/jcs19-xor-UD/LAK06_state.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06_state.helpingStackHash.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06_state.deep _root_.LAK06_state.helpingStackHash.deep :=
  LAK06_state.helpingStackHash.semantics_iff.2 LAK06_state.helpingStackHash_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06_state.helpingStackHash.holds via LAK06_state.helpingStackHash_proof
