import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKASymSeafProofs
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_aka.secrecy_seaf_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev` of `examples/csf26-ac/ccs18-5G-multiset-UD/5G-AKA-nonBindingChannel/5G_AKA.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.secrecy_seaf_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka».deep _root_.«5G_aka».secrecy_seaf_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev.deep :=
  fun h => «5G_aka».Replay.refute_secrecy_seaf_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev («5G_aka».secrecy_seaf_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.secrecy_seaf_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev.fails via «5G_aka».Replay.refute_secrecy_seaf_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev
