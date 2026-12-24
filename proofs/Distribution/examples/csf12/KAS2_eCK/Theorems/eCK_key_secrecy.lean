import Distribution.examples.csf12.KAS2_eCK.Replay.eCK_key_secrecy
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `KAS2_eCK.eCK_key_secrecy` of `examples/csf12/KAS2_eCK.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf12.KAS2_eCK.eCK_key_secrecy.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.KAS2_eCK.deep _root_.KAS2_eCK.eCK_key_secrecy.deep :=
  KAS2_eCK.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf12.KAS2_eCK.eCK_key_secrecy.fails via KAS2_eCK.Replay.refutation
