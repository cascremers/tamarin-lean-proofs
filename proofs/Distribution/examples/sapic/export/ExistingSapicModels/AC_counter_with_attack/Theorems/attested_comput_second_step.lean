import Distribution.examples.sapic.export.ExistingSapicModels.AC_counter_with_attack.Replay.attested_comput_second_step
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `AC_counter.attested_comput_second_step` of `examples/sapic/export/ExistingSapicModels/AC_counter_with_attack.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.ExistingSapicModels.AC_counter_with_attack.attested_comput_second_step.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.AC_counter.deep _root_.AC_counter.attested_comput_second_step.deep :=
  AC_counter.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.ExistingSapicModels.AC_counter_with_attack.attested_comput_second_step.fails via AC_counter.Replay.refutation
