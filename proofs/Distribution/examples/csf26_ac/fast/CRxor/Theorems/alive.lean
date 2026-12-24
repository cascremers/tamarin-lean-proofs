import Distribution.examples.csf26_ac.fast.CRxor.Proofs
import Distribution.examples.csf26_ac.fast.CRxor.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CRXOR.alive` of `examples/csf26-ac/fast/CRxor.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.fast.CRxor.alive.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CRXOR.deep _root_.CRXOR.alive.deep :=
  CRXOR.alive.semantics_iff.2 CRXOR.alive_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.fast.CRxor.alive.holds via CRXOR.alive_proof
