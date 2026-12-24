/-
  Design document §14 item 31 (D99): `received` of `examples/sapic/fast/basic/channels2.spthy`, on
  Tamarin's translation of the process `new c; new a; out(c, a); event Reached()` (a private channel
  `c` without a receiver).

  `Reached` is logged by `eventReached_0_1111`, after the step `outca_1_111` that consumes the
  acknowledgement `Ack(c, a)` of the output; no rule stores an `Ack` (Tamarin's warning that `Ack`
  occurs in no conclusion), so that step never runs.
-/
import Distribution.examples.sapic.fast.basic.channels2.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace ChannelTestTwo

#tamarin_disjointness

#sapicf_origin_kit

attribute [local simp] Init newc_0_ P_0_1 newa_0_11 outca_0_111 outca_1_111 eventReached_0_1111 p_0_11111

theorem received_proof : received := by
  intro tr hr _ _ ⟨t, ht⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  obtain ⟨pR, rR, σR, hsR, hR, rfl, haR⟩ := act_step trace_disjoint hes ht
  rule_cases mem_rules hR.mem at haR
  obtain ⟨u, -, hu, -⟩ := step_prem hR 0 rfl
  obtain ⟨pO, σO, hsO, hO, rfl, -, -⟩ := origin_State_1111 hes hu
  obtain ⟨v, -, hv, -⟩ := step_prem hO 1 rfl
  exact origin_Ack hes hv

end ChannelTestTwo
