import Distribution.examples.post17.chaum_unforgeability.Proofs
import Distribution.examples.post17.chaum_unforgeability.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Chaum_Unforgeability.unforgeability` of `examples/post17/chaum_unforgeability.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.post17.chaum_unforgeability.unforgeability.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Chaum_Unforgeability.deep _root_.Chaum_Unforgeability.unforgeability.deep :=
  Chaum_Unforgeability.unforgeability.semantics_iff.2 Chaum_Unforgeability.Unforge.unforgeability_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.post17.chaum_unforgeability.unforgeability.holds via Chaum_Unforgeability.Unforge.unforgeability_proof
