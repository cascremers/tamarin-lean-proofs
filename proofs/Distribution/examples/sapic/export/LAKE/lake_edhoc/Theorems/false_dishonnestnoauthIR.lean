import Distribution.examples.sapic.export.LAKE.lake_edhoc.Replay.false_dishonnestnoauthIR
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `edhoc.false_dishonnestnoauthIR` of `examples/sapic/export/LAKE/lake-edhoc.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.LAKE.lake_edhoc.false_dishonnestnoauthIR.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.edhoc.deep _root_.edhoc.false_dishonnestnoauthIR.deep :=
  edhoc.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.LAKE.lake_edhoc.false_dishonnestnoauthIR.fails via edhoc.Replay.refutation
