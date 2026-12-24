import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.NC_5G_AKA_AsymSeafProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_aka.secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noKeyRev_noSqnRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noKeyRev_noSqnRev.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka».deep _root_.«5G_aka».secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noKeyRev_noSqnRev.deep :=
  «5G_aka».Replay.refute_secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noKeyRev_noSqnRev
#semantics_holds_axioms TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noKeyRev_noSqnRev.fails via «5G_aka».Replay.refute_secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noKeyRev_noSqnRev
