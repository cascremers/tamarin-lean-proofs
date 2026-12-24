import Distribution.examples.loops.Minimal_Create_Use_Destroy.Proofs
import Distribution.examples.loops.Minimal_Create_Use_Destroy.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Minimal_Create_Use_Destroy.Destroy_charn` of `examples/loops/Minimal_Create_Use_Destroy.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.loops.Minimal_Create_Use_Destroy.Destroy_charn.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Minimal_Create_Use_Destroy.deep _root_.Minimal_Create_Use_Destroy.Destroy_charn.deep :=
  Minimal_Create_Use_Destroy.Destroy_charn.semantics_iff.2 Minimal_Create_Use_Destroy.Destroy_charn_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.loops.Minimal_Create_Use_Destroy.Destroy_charn.holds via Minimal_Create_Use_Destroy.Destroy_charn_proof
