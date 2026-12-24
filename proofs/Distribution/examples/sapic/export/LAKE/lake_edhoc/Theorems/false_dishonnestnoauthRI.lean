import Distribution.examples.sapic.export.LAKE.lake_edhoc.Replay.false_dishonnestnoauthRI
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `edhoc.false_dishonnestnoauthRI` of `examples/sapic/export/LAKE/lake-edhoc.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.LAKE.lake_edhoc.false_dishonnestnoauthRI.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.edhoc.deep _root_.edhoc.false_dishonnestnoauthRI.deep :=
  edhoc.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.LAKE.lake_edhoc.false_dishonnestnoauthRI.fails via edhoc.Replay.refutation
