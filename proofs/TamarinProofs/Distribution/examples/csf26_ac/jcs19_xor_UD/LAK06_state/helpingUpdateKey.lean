import Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06_state.ACXorLAK06StateProofs
import Generated.Correspondence.Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06_state.ACXorLAK06State
import TamarinDyLean.SemanticsHolds

/-- `LAK06_state.helpingUpdateKey` of `examples/csf26-ac/jcs19-xor-UD/LAK06_state.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06_state.helpingUpdateKey.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06_state.deep _root_.LAK06_state.helpingUpdateKey.deep :=
  LAK06_state.helpingUpdateKey.semantics_iff.2 LAK06_state.helpingUpdateKey_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06_state.helpingUpdateKey.holds via LAK06_state.helpingUpdateKey_proof
