import Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.encwrapdecunwrap_can_unwrap_manual.Replay.can_set_wrap
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `EncWrapDecUnwrap.can_set_wrap` of `examples/sapic/manual-proofs/encWrapDecUnwrap/encwrapdecunwrap_can_unwrap_manual.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.encwrapdecunwrap_can_unwrap_manual.can_set_wrap.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.EncWrapDecUnwrap.deep _root_.EncWrapDecUnwrap.can_set_wrap.deep :=
  EncWrapDecUnwrap.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.encwrapdecunwrap_can_unwrap_manual.can_set_wrap.holds via EncWrapDecUnwrap.Replay.proof
