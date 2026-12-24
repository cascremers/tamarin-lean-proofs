import Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.no_key_is_wrap_dec_manual_part.Replay.can_set_wrap
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `EncWrapDecUnwrap.can_set_wrap` of `examples/sapic/manual-proofs/encWrapDecUnwrap/no_key_is_wrap_dec_manual_part.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.no_key_is_wrap_dec_manual_part.can_set_wrap.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.EncWrapDecUnwrap.deep _root_.EncWrapDecUnwrap.can_set_wrap.deep :=
  EncWrapDecUnwrap.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.no_key_is_wrap_dec_manual_part.can_set_wrap.holds via EncWrapDecUnwrap.Replay.proof
