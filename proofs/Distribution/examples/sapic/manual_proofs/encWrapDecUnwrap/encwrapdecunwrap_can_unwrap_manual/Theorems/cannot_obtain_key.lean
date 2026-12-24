import Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.encwrapdecunwrap_can_unwrap_manual.WrapDecHandleProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `EncWrapDecUnwrap.cannot_obtain_key` of `examples/sapic/manual-proofs/encWrapDecUnwrap/encwrapdecunwrap_can_unwrap_manual.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.encwrapdecunwrap_can_unwrap_manual.cannot_obtain_key.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.EncWrapDecUnwrap.deep _root_.EncWrapDecUnwrap.cannot_obtain_key.deep :=
  EncWrapDecUnwrap.cannot_obtain_key_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.encwrapdecunwrap_can_unwrap_manual.cannot_obtain_key.holds via EncWrapDecUnwrap.cannot_obtain_key_proof
