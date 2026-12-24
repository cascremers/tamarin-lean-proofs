import Distribution.examples.sapic.export.ExistingSapicModels.AC_sid_with_attack.Replay.attested_comput
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `AC_sid.attested_comput` of `examples/sapic/export/ExistingSapicModels/AC_sid_with_attack.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.ExistingSapicModels.AC_sid_with_attack.attested_comput.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.AC_sid.deep _root_.AC_sid.attested_comput.deep :=
  AC_sid.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.ExistingSapicModels.AC_sid_with_attack.attested_comput.fails via AC_sid.Replay.refutation
