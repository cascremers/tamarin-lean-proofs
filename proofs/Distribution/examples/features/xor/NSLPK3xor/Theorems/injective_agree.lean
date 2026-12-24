import Distribution.examples.features.xor.NSLPK3xor.Replay.injective_agree
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NSLPK3XOR.injective_agree` of `examples/features/xor/NSLPK3xor.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.NSLPK3xor.injective_agree.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NSLPK3XOR.deep _root_.NSLPK3XOR.injective_agree.deep :=
  NSLPK3XOR.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.NSLPK3xor.injective_agree.fails via NSLPK3XOR.Replay.refutation
