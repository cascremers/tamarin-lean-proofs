import Distribution.examples.experiments.CR_direct_intruder.Proofs
import Distribution.examples.experiments.CR_direct_intruder.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CR_direct_intruder.Client_session_key_secrecy` of `examples/experiments/CR_direct_intruder.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.experiments.CR_direct_intruder.Client_session_key_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CR_direct_intruder.deep _root_.CR_direct_intruder.Client_session_key_secrecy.deep :=
  CR_direct_intruder.Client_session_key_secrecy.semantics_iff.2 CR_direct_intruder.Client_session_key_secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.experiments.CR_direct_intruder.Client_session_key_secrecy.holds via CR_direct_intruder.Client_session_key_secrecy_proof
