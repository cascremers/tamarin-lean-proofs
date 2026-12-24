import Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.encwrapdecunwrap_can_unwrap_manual.WrapDecCanUnwrapProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `EncWrapDecUnwrap.can_unwrap` of `examples/sapic/manual-proofs/encWrapDecUnwrap/encwrapdecunwrap_can_unwrap_manual.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.encwrapdecunwrap_can_unwrap_manual.can_unwrap.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.EncWrapDecUnwrap.deep _root_.EncWrapDecUnwrap.can_unwrap.deep :=
  EncWrapDecUnwrap.Replay.can_unwrap_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.encwrapdecunwrap_can_unwrap_manual.can_unwrap.holds via EncWrapDecUnwrap.Replay.can_unwrap_proof
