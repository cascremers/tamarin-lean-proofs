import Generated.Correspondence.Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_nonBindingChannel._5G_AKA_fix.Theory
import Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_nonBindingChannel._5G_AKA_fix.ACXorAKAFixOrigins

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka_fix»

/-- **`sqn_ue_src`**: the UE's counter chain starts at `Sqn_Create`. -/
theorem sqn_ue_src_semantics :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep sqn_ue_src.deep := by
  apply sqn_ue_src.semantics_iff.2
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr _ _ supi HN Sqn root count i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  obtain ⟨-, q, ri, hq, hqe, hqa⟩ := ueInvariance_origin hes hd hi
  exact ⟨q, (actionAt_build hd es q _).2 ⟨ri, hqe, hqa⟩, hq⟩

theorem sqn_ue_src_proof : sqn_ue_src :=
  sqn_ue_src.semantics_iff.1 sqn_ue_src_semantics

end «5G_aka_fix»
