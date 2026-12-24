import Generated.Correspondence.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA_fix.Theory
import TamarinDyLean.Replay.Semantics
import Distribution.examples.ccs18_5G.Shared.AkaTrace

#tamarin_dylean «5G_aka_fix».deep as «5G_aka_fix».Replay
namespace «5G_aka_fix».Replay
open DY Tamarin

#aka_ac_trace NFixHonestKeyConf add

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s27 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem executability_honest_semantics :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV theoryData executability_honest.deep := by
  apply (semantics_iff executability_honest.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s27, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s27) (by native_decide)⟩

theorem executability_honest_proof : executability_honest :=
  executability_honest.semantics_iff.1 executability_honest_semantics

end «5G_aka_fix».Replay
