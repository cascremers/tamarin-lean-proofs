import Distribution.examples.sapic.slow.encWrapDecUnwrap.encwrapdecunwrap_nolocks.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `EncWrapDecUnwrap.can_obtain_key` of `examples/sapic/slow/encWrapDecUnwrap/encwrapdecunwrap-nolocks.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.slow.encWrapDecUnwrap.encwrapdecunwrap_nolocks.can_obtain_key.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.EncWrapDecUnwrap.deep _root_.EncWrapDecUnwrap.can_obtain_key.deep :=
  EncWrapDecUnwrap.Replay.can_obtain_key_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.slow.encWrapDecUnwrap.encwrapdecunwrap_nolocks.can_obtain_key.holds via EncWrapDecUnwrap.Replay.can_obtain_key_proof
