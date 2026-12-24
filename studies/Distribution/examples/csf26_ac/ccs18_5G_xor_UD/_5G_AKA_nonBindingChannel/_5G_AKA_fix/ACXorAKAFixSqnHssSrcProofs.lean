import Generated.Correspondence.Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_nonBindingChannel._5G_AKA_fix.Theory
import Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_nonBindingChannel._5G_AKA_fix.ACXorAKAFixOrigins

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka_fix»

/-- **`sqn_hss_src`**: the HSS's counter chain starts at `Sqn_Create`. -/
theorem sqn_hss_src_semantics :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep sqn_hss_src.deep := by
  apply sqn_hss_src.semantics_iff.2
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr _ _ HN supi Sqn root count i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  obtain ⟨-, q, ri, hq, hqe, hqa⟩ := hssInvariance_origin hes hd hi
  exact ⟨q, (actionAt_build hd es q _).2 ⟨ri, hqe, hqa⟩, hq⟩

theorem sqn_hss_src_proof : sqn_hss_src :=
  sqn_hss_src.semantics_iff.1 sqn_hss_src_semantics

end «5G_aka_fix»
