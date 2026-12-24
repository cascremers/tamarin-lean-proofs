import Distribution.examples.csf12.KEA_plus_AdvKey_fix.Proofs
import Distribution.examples.csf12.KEA_plus_AdvKey_fix.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `KEA_plus_AdvKey_fix.keaplus_responder_key` of `examples/csf12/KEA_plus_AdvKey-fix.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf12.KEA_plus_AdvKey_fix.keaplus_responder_key.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.KEA_plus_AdvKey_fix.deep _root_.KEA_plus_AdvKey_fix.keaplus_responder_key.deep :=
  KEA_plus_AdvKey_fix.keaplus_responder_key.semantics_iff.2 KEA_plus_AdvKey_fix.keaplus_responder_key_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf12.KEA_plus_AdvKey_fix.keaplus_responder_key.holds via KEA_plus_AdvKey_fix.keaplus_responder_key_proof
