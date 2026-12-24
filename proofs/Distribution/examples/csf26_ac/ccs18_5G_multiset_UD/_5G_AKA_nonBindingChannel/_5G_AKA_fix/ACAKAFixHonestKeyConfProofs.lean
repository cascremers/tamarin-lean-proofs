import Generated.Correspondence.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA_fix.Theory
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA_fix.ACAKAFixHonestProofs

namespace «5G_aka_fix».Replay
open DY Tamarin

theorem executability_keyConf_honest_semantics :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV theoryData executability_keyConf_honest.deep := by
  apply (semantics_iff executability_keyConf_honest.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s27, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s27) (by native_decide)⟩

theorem executability_keyConf_honest_proof : executability_keyConf_honest :=
  executability_keyConf_honest.semantics_iff.1 executability_keyConf_honest_semantics

end «5G_aka_fix».Replay
