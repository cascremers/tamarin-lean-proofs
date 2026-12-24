/-
  Design document §14 item 31, §16 (D70): `initdev2` and `initdev3` of
  `examples/sapic/export/States/secure-device.spthy` (StatVerif's security device), on Tamarin's
  translation of the processes, without hypotheses.

  `Read(s, 'left')` follows a lookup `IsIn(s, 'left')` of the device's cell `s`; the restriction
  `set_in` gives an earlier `Insert(s, 'left')`. By strong induction on its position, every
  `Insert(s, v)` with `v` = `'left'` or `'right'` has an earlier `InitDevice(s, v)`
  (`insert_initDevice`): the device inserts `'init'` at the start, `'left'` (`'right'`) right after
  `InitDevice(s, 'left')` (`'right'`), and in the access process it inserts back the value `status` that
  it looked up (`IsIn(s, status)`, `access_lookup`), which `set_in` gives an earlier `Insert(s, status)`.
  The locks are not needed.
-/
import Distribution.examples.sapic.export.States.secure_device.Theory
import Distribution.Shared.SAPIC.TraceLemmas

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open DY Tamarin Tamarin.SapicR

namespace StatVerif_Security_Device

#tamarin_disjointness

#sapic_origin_kit

section Chains

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- The access process after its pattern match: it looked up `IsIn(s, status)` before. -/
theorem access_lookup {u : Nat} {s sk am x y lk st : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111121212111111 s sk am x y lk st)))) :
    ∃ t, t < u ∧ ActionAt (build es) t (LAction.user (Action.IsIn s st)) := by
  obtain ⟨p4, σ4, hs4, hst4, rfl, e4s, -, -, -, -, -, e4t⟩ := origin_State_11111121212111111 hes h
  obtain ⟨u4, hu4, h4, -⟩ := prem0_linear hst4 rfl
  obtain ⟨p5, σ5, hs5, hst5, rfl, -, e5s, -, -, -, e5t⟩ := origin_Let_111111212121111101 hes h4
  obtain ⟨u5, hu5, h5, -⟩ := prem0_linear hst5 rfl
  obtain ⟨p6, σ6, hs6, hst6, rfl, -, e6s, -, -, -, e6t⟩ := origin_Let_11111121212111111 hes h5
  obtain ⟨u6, hu6, h6, -⟩ := prem0_linear hst6 rfl
  obtain ⟨p7, σ7, hs7, hst7, rfl, e7s, -, -, -, e7t⟩ := origin_State_1111112121211111 hes h6
  obtain ⟨u7, hu7, h7, -⟩ := prem0_linear hst7 rfl
  obtain ⟨p8, σ8, hs8, hst8, rfl, e8s, -, -, e8t⟩ := origin_State_111111212121111 hes h7
  obtain ⟨u8, hu8, h8, -⟩ := prem0_linear hst8 rfl
  obtain ⟨p9, σ9, hs9, hst9, rfl, e9s, -, -, e9t⟩ := origin_State_11111121212111 hes h8
  have ha := act_of_step trace_disjoint hst9 (a := Action.IsIn σ9.«s.1» σ9.«status.3») (by simp [lookupsasstatus_0_1111112121211])
  refine ⟨p9.length + lookupsasstatus_0_1111112121211.nFresh, ?_, ?_⟩
  · simp at hu4 hu5 hu6 hu7 hu8 ⊢; omega
  · rw [← e4s, ← e5s, ← e6s, ← e7s, ← e8s, ← e9s, ← e4t, ← e5t, ← e6t, ← e7t, ← e8t, ← e9t]; exact ha

end Chains

/-- **Every `Insert(s, v)` with `v` = `'left'` or `'right'` has an earlier `InitDevice(s, v)`**, by strong
    induction on its position. -/
theorem insert_initDevice {es : List (Entry Fact Action)} (hes : ReachableE rules es)
    (hr : Restrictions (build es)) (v : String) (hv : v = "left" ∨ v = "right") :
    ∀ t s, ActionAt (build es) t (LAction.user (Action.Insert s (pub v))) →
      ∃ t2, ActionAt (build es) t2 (LAction.user (Action.InitDevice s (pub v))) ∧ t2 < t := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro s ht
  -- an access step inserts back a value it looked up: `set_in` gives an earlier insert
  have back : ∀ {u : Nat} {sk am x y lk : Bytes}, u < t →
      es[u]? = some (.st (.user (Fact.State_11111121212111111 s sk am x y lk (pub v)))) →
      ∃ t2, ActionAt (build es) t2 (LAction.user (Action.InitDevice s (pub v))) ∧ t2 < t := by
    intro u sk am x y lk hu h
    obtain ⟨t1, ht1, ha⟩ := access_lookup hes h
    obtain ⟨t0, ⟨hi, ht0⟩, -⟩ := hr.1 _ _ _ ha
    obtain ⟨t2, h2, ht2⟩ := ih t0 (by omega) s hi
    exact ⟨t2, h2, by omega⟩
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes ht
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, p_0_, p_1_, newskskey_0_1, news_0_11, p_0_1111, Device_0_11111, p_0_111111, outpkskskey_0_1111111, p_0_11111111, p_0_1111112, p_1_1111112, p_0_11111121, locks_0_111111211, lookupsasstatus_0_1111112111, lookupsasstatus_1_1111112111, eventReadsstatus_0_11111121111, ifstatusinit_0_111111211111, ifstatusinit_1_111111211111, inleft_0_1111112111111, eventInitDevicesleft_0_11111121111111, unlocks_0_1111112111111111, p_0_11111121111111111, p_0_1111112111112, p_0_11111121112, p_0_111111212, p_1_111111212, p_0_1111112121, locks_0_11111121211, lookupsasstatus_0_111111212111, lookupsasstatus_1_111111212111, eventReadsstatus_0_1111112121111, ifstatusinit_0_11111121211111, ifstatusinit_1_11111121211111, inright_0_111111212111111, eventInitDevicesright_0_1111112121111111, unlocks_0_111111212111111111, p_0_1111112121111111111, p_0_111111212111112, p_0_1111112121112, p_0_11111121212, p_1_11111121212, locks_0_111111212121, lookupsasstatus_0_1111112121211, lookupsasstatus_1_1111112121211, eventReadsstatus_0_11111121212111, inaencmess_0_111111212121111, letxyadecaencmessskskey_0_1111112121211111, letxyadecaencmessskskey_1_1111112121211111, letxyadecaencmessskskey_2_1111112121211111, ifstatusleft_0_11111121212111111, ifstatusleft_1_11111121212111111, eventAccesssx_0_111111212121111111, outx_0_1111112121211111111, unlocks_0_111111212121111111111, p_0_1111112121211111111111, ifstatusright_0_111111212121111112, ifstatusright_1_111111212121111112, eventAccesssy_0_1111112121211111121, outy_0_11111121212111111211, unlocks_0_1111112121211111121111, p_0_11111121212111111211111, unlocks_0_11111121212111111221, p_0_111111212121111112211, p_0_11111121212112, p_0_11112, p_1_11112, User_0_111121, newlm_0_1111211, newrm_0_11112111, eventLExclusiveslmrm_0_111121111, outaenclmrmpkskskey_0_1111211111, p_0_11112111111] at hm; done)
  · -- `insert s, 'init'`
    simp only [insertsinit_0_111, List.mem_singleton, Action.Insert.injEq] at hm
    have := pub_inj hm.2
    rcases hv with rfl | rfl <;> simp at this
  · -- `insert s, 'left'` after `InitDevice(s, 'left')`
    simp only [insertsleft_0_111111211111111, List.mem_singleton, Action.Insert.injEq] at hm
    obtain rfl := (pub_inj hm.2).symm
    obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
    obtain ⟨p1, σ1, hs1, hst1, rfl, -, e1s, -, -⟩ := origin_State_111111211111111 hes h1
    refine ⟨_, act_of_step trace_disjoint hst1 (by simp [eventInitDevicesleft_0_11111121111111, hm.1, e1s]), ?_⟩
    simp at hu1 ⊢; omega
  · -- `insert s, 'right'` after `InitDevice(s, 'right')`
    simp only [insertsright_0_11111121211111111, List.mem_singleton, Action.Insert.injEq] at hm
    obtain rfl := (pub_inj hm.2).symm
    obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
    obtain ⟨p1, σ1, hs1, hst1, rfl, e1s, -, -, -⟩ := origin_State_11111121211111111 hes h1
    refine ⟨_, act_of_step trace_disjoint hst1 (by simp [eventInitDevicesright_0_1111112121111111, hm.1, e1s]), ?_⟩
    simp at hu1 ⊢; omega
  · -- the access process inserts back `status` (`status = 'left'` branch)
    simp only [insertsstatus_0_11111121212111111111, List.mem_singleton, Action.Insert.injEq] at hm
    obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
    obtain ⟨p1, σ1, hs1, hst1, rfl, e1s, -, -, -, -, -, e1t⟩ := origin_State_11111121212111111111 hes h1
    obtain ⟨u2, hu2, h2, -⟩ := prem0_linear hst1 rfl
    obtain ⟨p2, σ2, hs2, hst2, rfl, e2s, -, -, -, -, -, e2t⟩ := origin_State_1111112121211111111 hes h2
    obtain ⟨u3, hu3, h3, -⟩ := prem0_linear hst2 rfl
    obtain ⟨p3, σ3, hs3, hst3, rfl, e3s, -, -, -, -, -, e3t⟩ := origin_State_111111212121111111 hes h3
    obtain ⟨u4, hu4, h4, -⟩ := prem0_linear hst3 rfl
    rw [e3s, e2s, e1s, ← hm.1, e3t, e2t, e1t, ← hm.2] at h4
    exact back (by simp at hu1 hu2 hu3 hu4 ⊢; omega) h4
  · -- (`status = 'right'` branch)
    simp only [insertsstatus_0_111111212121111112111, List.mem_singleton, Action.Insert.injEq] at hm
    obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
    obtain ⟨p1, σ1, hs1, hst1, rfl, e1s, -, -, -, -, -, e1t⟩ := origin_State_111111212121111112111 hes h1
    obtain ⟨u2, hu2, h2, -⟩ := prem0_linear hst1 rfl
    obtain ⟨p2, σ2, hs2, hst2, rfl, e2s, -, -, -, -, -, e2t⟩ := origin_State_11111121212111111211 hes h2
    obtain ⟨u3, hu3, h3, -⟩ := prem0_linear hst2 rfl
    obtain ⟨p3, σ3, hs3, hst3, rfl, e3s, -, -, -, -, -, e3t⟩ := origin_State_1111112121211111121 hes h3
    obtain ⟨u4, hu4, h4, -⟩ := prem0_linear hst3 rfl
    obtain ⟨p4, σ4, hs4, hst4, rfl, e4s, -, -, -, -, -, e4t⟩ := origin_State_111111212121111112 hes h4
    obtain ⟨u5, hu5, h5, -⟩ := prem0_linear hst4 rfl
    rw [e4s, e3s, e2s, e1s, ← hm.1, e4t, e3t, e2t, e1t, ← hm.2] at h5
    exact back (by simp at hu1 hu2 hu3 hu4 hu5 ⊢; omega) h5
  · -- (the other branch)
    simp only [insertsstatus_0_1111112121211111122, List.mem_singleton, Action.Insert.injEq] at hm
    obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
    obtain ⟨p1, σ1, hs1, hst1, rfl, e1s, -, -, -, -, -, e1t⟩ := origin_State_1111112121211111122 hes h1
    obtain ⟨u2, hu2, h2, -⟩ := prem0_linear hst1 rfl
    obtain ⟨p2, σ2, hs2, hst2, rfl, e2s, -, -, -, -, -, e2t⟩ := origin_State_111111212121111112 hes h2
    obtain ⟨u3, hu3, h3, -⟩ := prem0_linear hst2 rfl
    rw [e2s, e1s, ← hm.1, e2t, e1t, ← hm.2] at h3
    exact back (by simp at hu1 hu2 hu3 ⊢; omega) h3

/-- `Read(s, v)` follows a lookup `IsIn(s, v)`, which `set_in` gives an earlier `Insert(s, v)`. -/
theorem read_insert {es : List (Entry Fact Action)} (hes : ReachableE rules es) (hr : Restrictions (build es))
    {s st : Bytes} {t : Nat} (ht : ActionAt (build es) t (LAction.user (Action.Read s st))) :
    ∃ t0, ActionAt (build es) t0 (LAction.user (Action.Insert s st)) ∧ t0 < t := by
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes ht
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, p_0_, p_1_, newskskey_0_1, news_0_11, insertsinit_0_111, p_0_1111, Device_0_11111, p_0_111111, outpkskskey_0_1111111, p_0_11111111, p_0_1111112, p_1_1111112, p_0_11111121, locks_0_111111211, lookupsasstatus_0_1111112111, lookupsasstatus_1_1111112111, ifstatusinit_0_111111211111, ifstatusinit_1_111111211111, inleft_0_1111112111111, eventInitDevicesleft_0_11111121111111, insertsleft_0_111111211111111, unlocks_0_1111112111111111, p_0_11111121111111111, p_0_1111112111112, p_0_11111121112, p_0_111111212, p_1_111111212, p_0_1111112121, locks_0_11111121211, lookupsasstatus_0_111111212111, lookupsasstatus_1_111111212111, ifstatusinit_0_11111121211111, ifstatusinit_1_11111121211111, inright_0_111111212111111, eventInitDevicesright_0_1111112121111111, insertsright_0_11111121211111111, unlocks_0_111111212111111111, p_0_1111112121111111111, p_0_111111212111112, p_0_1111112121112, p_0_11111121212, p_1_11111121212, locks_0_111111212121, lookupsasstatus_0_1111112121211, lookupsasstatus_1_1111112121211, inaencmess_0_111111212121111, letxyadecaencmessskskey_0_1111112121211111, letxyadecaencmessskskey_1_1111112121211111, letxyadecaencmessskskey_2_1111112121211111, ifstatusleft_0_11111121212111111, ifstatusleft_1_11111121212111111, eventAccesssx_0_111111212121111111, outx_0_1111112121211111111, insertsstatus_0_11111121212111111111, unlocks_0_111111212121111111111, p_0_1111112121211111111111, ifstatusright_0_111111212121111112, ifstatusright_1_111111212121111112, eventAccesssy_0_1111112121211111121, outy_0_11111121212111111211, insertsstatus_0_111111212121111112111, unlocks_0_1111112121211111121111, p_0_11111121212111111211111, insertsstatus_0_1111112121211111122, unlocks_0_11111121212111111221, p_0_111111212121111112211, p_0_11111121212112, p_0_11112, p_1_11112, User_0_111121, newlm_0_1111211, newrm_0_11112111, eventLExclusiveslmrm_0_111121111, outaenclmrmpkskskey_0_1111211111, p_0_11112111111] at hm; done)
  · simp only [eventReadsstatus_0_11111121111, List.mem_singleton, Action.Read.injEq] at hm
    obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
    obtain ⟨p1, σ1, hs1, hst1, rfl, -, e1s, -, e1t⟩ := origin_State_11111121111 hes h1
    have ha := act_of_step trace_disjoint hst1 (a := Action.IsIn σ1.«s.1» σ1.«status.1») (by simp [lookupsasstatus_0_1111112111])
    obtain ⟨t0, ⟨hi, ht0⟩, -⟩ := hr.1 _ _ _ ha
    rw [e1s, e1t, ← hm.1, ← hm.2] at hi
    exact ⟨t0, hi, by simp at hu1 ht0 ⊢; omega⟩
  · simp only [eventReadsstatus_0_1111112121111, List.mem_singleton, Action.Read.injEq] at hm
    obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
    obtain ⟨p1, σ1, hs1, hst1, rfl, e1s, -, -, e1t⟩ := origin_State_1111112121111 hes h1
    have ha := act_of_step trace_disjoint hst1 (a := Action.IsIn σ1.«s.1» σ1.«status.2») (by simp [lookupsasstatus_0_111111212111])
    obtain ⟨t0, ⟨hi, ht0⟩, -⟩ := hr.1 _ _ _ ha
    rw [e1s, e1t, ← hm.1, ← hm.2] at hi
    exact ⟨t0, hi, by simp at hu1 ht0 ⊢; omega⟩
  · simp only [eventReadsstatus_0_11111121212111, List.mem_singleton, Action.Read.injEq] at hm
    obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
    obtain ⟨p1, σ1, hs1, hst1, rfl, e1s, -, -, e1t⟩ := origin_State_11111121212111 hes h1
    have ha := act_of_step trace_disjoint hst1 (a := Action.IsIn σ1.«s.1» σ1.«status.3») (by simp [lookupsasstatus_0_1111112121211])
    obtain ⟨t0, ⟨hi, ht0⟩, -⟩ := hr.1 _ _ _ ha
    rw [e1s, e1t, ← hm.1, ← hm.2] at hi
    exact ⟨t0, hi, by simp at hu1 ht0 ⊢; omega⟩

/-- **`initdev2`**: `Read(s, 'left')` has an earlier `Insert(s, 'left')`, which has an earlier
    `InitDevice(s, 'left')`. -/
theorem initdev2_proof : initdev2 := by
  intro tr h _ hr s t ht
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨t0, hi, ht0⟩ := read_insert hes hr ht
  obtain ⟨t2, h2, ht2⟩ := insert_initDevice hes hr "left" (.inl rfl) t0 s hi
  exact ⟨t2, h2, by omega⟩

/-- **`initdev3`**: likewise for `'right'`. -/
theorem initdev3_proof : initdev3 := by
  intro tr h _ hr s t ht
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨t0, hi, ht0⟩ := read_insert hes hr ht
  obtain ⟨t2, h2, ht2⟩ := insert_initDevice hes hr "right" (.inr rfl) t0 s hi
  exact ⟨t2, h2, by omega⟩

end StatVerif_Security_Device
