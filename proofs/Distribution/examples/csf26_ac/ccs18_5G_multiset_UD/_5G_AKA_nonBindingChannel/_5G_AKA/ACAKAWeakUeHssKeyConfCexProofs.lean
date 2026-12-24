/-
  Counterexample to `weakagreement_ue_hss_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev`
  for `examples/csf26-ac/ccs18-5G-multiset-UD/5G-AKA-nonBindingChannel/5G_AKA.spthy`.
-/
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.Theory
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKAWeakUeHssCexTrace

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

open ACWeakUeHssCex

theorem weakagreement_ue_hss_keyConf_refuted :
    ¬ weakagreement_ue_hss_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev := fun h =>
  TamarinDyLean.ev_false (actAt_iff s12) (by native_decide)
    ((weakagreement_ue_hss_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.deep_iff s12).1
      (h s12 reachable12 linear12 restrictions12))

end «5G_aka»
