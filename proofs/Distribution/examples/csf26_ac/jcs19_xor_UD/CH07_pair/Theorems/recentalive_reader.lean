import Distribution.examples.csf26_ac.jcs19_xor_UD.CH07_pair.LastACXorCH07PairProofs
import Distribution.examples.csf26_ac.jcs19_xor_UD.CH07_pair.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CH07.recentalive_reader` of `examples/csf26-ac/jcs19-xor-UD/CH07_pair.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.CH07_pair.recentalive_reader.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CH07.deep _root_.CH07.recentalive_reader.deep :=
  CH07.recentalive_reader.semantics_iff.2 CH07.recentalive_reader_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.CH07_pair.recentalive_reader.holds via CH07.recentalive_reader_proof
