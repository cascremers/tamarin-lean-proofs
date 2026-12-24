import Generated.Correspondence.Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_bindingChannel._5G_AKA_fix.Theory
import Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_bindingChannel._5G_AKA_fix.ACXorAKABindFixOrigins

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka_fix»

/-- **`rand_autn_src`**: the SEAF's `aia` message came from an HSS (`Src`) or was injected. -/
theorem rand_autn_src_semantics :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep rand_autn_src.deep := by
  apply rand_autn_src.semantics_iff.2
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr _ _ RAND AUTN i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  act_origin hact
  obtain ⟨rfl, rfl⟩ := hact
  obtain ⟨u, hu, hst⟩ := seaf_receive_aia_send_authReq.premAt_1 hstep
  obtain ⟨p1, σ1, hs1, h1, rfl, ec, e0, e1, e2⟩ := origin_RcvS hes hst
  obtain ⟨u1, hu1, hst1⟩ := receive_secure.premAt_0 h1
  rw [ec, e0, e1, e2] at hst1
  rcases sec_aia hes hst1 with ⟨q, ri, hq, hqe, hqa⟩ | ⟨q, ri, hq, hqe, hqa⟩
  · exact .inl ⟨q, (actionAt_build hd es q _).2 ⟨ri, hqe, hqa⟩, by omega⟩
  · exact .inr ⟨q, _, _, (actionAt_build hd es q _).2 ⟨ri, hqe, hqa⟩, by omega⟩

theorem rand_autn_src_proof : rand_autn_src :=
  rand_autn_src.semantics_iff.1 rand_autn_src_semantics

end «5G_aka_fix»
