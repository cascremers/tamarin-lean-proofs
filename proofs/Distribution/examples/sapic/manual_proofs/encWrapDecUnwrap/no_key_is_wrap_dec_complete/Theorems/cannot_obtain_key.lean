import Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.no_key_is_wrap_dec_complete.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `EncWrapDecUnwrap.cannot_obtain_key` of `examples/sapic/manual-proofs/encWrapDecUnwrap/no_key_is_wrap_dec_complete.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.no_key_is_wrap_dec_complete.cannot_obtain_key.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.EncWrapDecUnwrap.deep _root_.EncWrapDecUnwrap.cannot_obtain_key.deep :=
  EncWrapDecUnwrap.cannot_obtain_key_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.no_key_is_wrap_dec_complete.cannot_obtain_key.holds via EncWrapDecUnwrap.cannot_obtain_key_proof
