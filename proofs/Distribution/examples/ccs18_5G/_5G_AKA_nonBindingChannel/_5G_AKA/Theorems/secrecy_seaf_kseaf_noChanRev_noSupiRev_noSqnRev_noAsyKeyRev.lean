import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.NC_5G_AKA_SymSeafProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_aka.secrecy_seaf_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.secrecy_seaf_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka».deep _root_.«5G_aka».secrecy_seaf_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev.deep :=
  «5G_aka».Replay.refute_secrecy_seaf_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev
#semantics_holds_axioms TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.secrecy_seaf_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev.fails via «5G_aka».Replay.refute_secrecy_seaf_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev
