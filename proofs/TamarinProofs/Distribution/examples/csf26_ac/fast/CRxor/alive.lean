import Distribution.examples.csf26_ac.fast.CRxor.Proofs
import Generated.Correspondence.Distribution.examples.csf26_ac.fast.CRxor.Theory
import TamarinDyLean.SemanticsHolds

/-- `CRXOR.alive` of `examples/csf26-ac/fast/CRxor.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.fast.CRxor.alive.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CRXOR.deep _root_.CRXOR.alive.deep :=
  CRXOR.alive.semantics_iff.2 CRXOR.alive_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.fast.CRxor.alive.holds via CRXOR.alive_proof
