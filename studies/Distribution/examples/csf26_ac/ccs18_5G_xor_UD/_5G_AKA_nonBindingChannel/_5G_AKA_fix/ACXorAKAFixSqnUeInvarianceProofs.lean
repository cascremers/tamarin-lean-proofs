import Generated.Correspondence.Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_nonBindingChannel._5G_AKA_fix.Theory
import Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_nonBindingChannel._5G_AKA_fix.ACXorAKAFixOrigins

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka_fix»

/-- **`sqn_ue_invariance`**: along the UE's counter chain, `Sqn = sqn_root + count`. -/
theorem sqn_ue_invariance_semantics :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep sqn_ue_invariance.deep := by
  apply sqn_ue_invariance.semantics_iff.2
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr _ _ supi HN Sqn root _ count _ i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  rw [(ueInvariance_origin hes hd hi).1]; exact union_comm' _ _

theorem sqn_ue_invariance_proof : sqn_ue_invariance :=
  sqn_ue_invariance.semantics_iff.1 sqn_ue_invariance_semantics

end «5G_aka_fix»
