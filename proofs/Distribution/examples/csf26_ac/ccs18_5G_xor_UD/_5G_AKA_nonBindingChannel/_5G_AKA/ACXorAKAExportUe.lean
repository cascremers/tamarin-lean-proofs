/- The counter uniqueness lemma for the AC xorr model identifies the
   successful UE step. Linearity then identifies its confirmation. -/
import Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_nonBindingChannel._5G_AKA.ACXorAKAExportHelpers
import Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_nonBindingChannel._5G_AKA.ACXorAKASqnUeUniqueProofs

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka».AE.Orig
theorem mkXor2_perm {a b : Bytes} (xa : XAtomU a) (xb : XAtomU b) (hne : a ≠ b) :
    ∃ L, mkXorU [a, b] = node "xorr" L ∧ L.Perm [a, b] := by
  have hflat : [a, b].flatMap xorArgsU = [a, b] := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [xa, xb]; rfl
  unfold mkXorU
  rw [hflat]
  have hp := List.mergeSort_perm [a, b] (fun a b => compare a b != .gt)
  generalize List.mergeSort [a, b] (fun a b => compare a b != .gt) = M at hp ⊢
  have hl := hp.length_eq
  match M, hl, hp with
  | [x, y], _, hp =>
    have hxy : x ≠ y := by
      intro e
      subst e
      have hnd : [x, x].Nodup := hp.nodup_iff.2 (by simp [hne])
      simp at hnd
    have hc : compare x y ≠ .eq := fun h => hxy (compare_eq_iff.1 h)
    have hcx : xorCancel [x, y] = [x, y] := by
      simp only [xorCancel, List.foldr, xorStep]
      simp [hc]
    rw [hcx]
    exact ⟨[x, y], rfl, hp⟩

/-- `SQN ⊕ AK` determines a counter `SQN` that is a multiset union (`AK` is an `f5`). -/
theorem sqn_xor_cancel {S S' k R : Bytes} {L L' : List Bytes} (hS : S = node "union" L) (hS' : S' = node "union" L')
    (e : xorr(S, f5(k, R)) = xorr(S', f5(k, R))) : S = S' := by
  have x1 : XAtomU (f5(k, R)) := by rw [hf5]; exact xorArgs_nodeU (by decide) (by decide)
  have xS : XAtomU S := by rw [hS]; exact xorArgs_nodeU (by decide) (by decide)
  have xS' : XAtomU S' := by rw [hS']; exact xorArgs_nodeU (by decide) (by decide)
  have hne : S ≠ f5(k, R) := by rw [hf5, hS]; intro h; exact absurd (node_inj h).1 (by decide)
  have hne' : S' ≠ f5(k, R) := by rw [hf5, hS']; intro h; exact absurd (node_inj h).1 (by decide)
  obtain ⟨L1, h1, hp1⟩ := mkXor2_perm xS x1 hne
  obtain ⟨L2, h2, hp2⟩ := mkXor2_perm xS' x1 hne'
  rw [xor2, xor2, h1, h2] at e
  have e12 := (node_inj e).2
  subst e12
  have hm : S ∈ [S', f5(k, R)] := (hp1.symm.trans hp2).subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  exact hm.resolve_right hne

section
variable {trP : ProofTrace} (hinv : trP.Invariant)
include hinv

/-- The invariant of a stored fact, on the trace. -/
theorem stored_es {es : List (Entry Fact Action)} (hes : trP.erase = build es) {k : Nat} {f : Fact}
    (hk : es[k]? = some (.st (.user f))) : FactInv.inv f trP := by
  have h := stored_inv hinv (i := k) (f := LFact.user f) (by rw [hes, at?_build_st trace_disjoint es k, hk]; rfl)
  exact FactInv.inv_later f _ _ (Trace.prefix_le trP k) h

theorem ue_conf_unique (hd : TraceDisjoint Fact Action) {es : List (Entry Fact Action)} (hes : ReachableE rules es)
    (hl : LinearE es) (hes_eq : trP.erase = build es)
    (huniq : ∀ (supi HN Sqn : Bytes) (i j : Nat), ActionAt (build es) i (.user (Action.Sqn_UE_Use supi HN Sqn)) ∧
      ActionAt (build es) j (.user (Action.Sqn_UE_Use supi HN Sqn)) → i = j)
    {i i2 : Nat} {a b a2 b2 t : Bytes}
    (h1 : ActionAt (build es) i (.user (Action.CommitConf a b ⟪pub "UE", pub "HSS", ⟪pub "K_seaf", t⟫⟫)))
    (h2 : ActionAt (build es) i2 (.user (Action.CommitConf a2 b2 ⟪pub "UE", pub "HSS", ⟪pub "K_seaf", t⟫⟫))) :
    i = i2 := by
  -- the UE step behind a confirmation: its `St_2_UE`, the step that stored it, and its subscription
  have up : ∀ {i : Nat} {a b : Bytes},
      ActionAt (build es) i (.user (Action.CommitConf a b ⟪pub "UE", pub "HSS", ⟪pub "K_seaf", t⟫⟫)) →
      ∃ (pre : List (Entry Fact Action)) (σ : ue_key_confirmation.Vars) (x0 x1 : Nat)
        (pρ : List (Entry Fact Action)) (ρ : ue_receive_authReq_freshness_success_send_authResp.Vars)
        (hsρ : List Nat),
        StepAt rules es pre ue_key_confirmation σ [x0, x1] ∧ i = pre.length + ue_key_confirmation.nFresh ∧
        StepAt rules es pρ ue_receive_authReq_freshness_success_send_authResp ρ hsρ ∧
        x0 = pρ.length + ue_receive_authReq_freshness_success_send_authResp.nFresh + 1 + 0 ∧
        t = kseaf ρ.k ρ.RAND ρ.idSN (xorr(f5(ρ.k, ρ.RAND), union(ρ.SqnUE, ρ.dif))) ∧
        subRel ρ.supi ρ.idHN ρ.k ρ.sqn_root trP.erase := by
    intro i a b h
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 h
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    act_origin hact <;> tag_simp hact
    obtain ⟨-, -, rfl⟩ := hact
    have hln : hs.length = 2 := by have := hstep.checks.1; simpa [ue_key_confirmation] using this
    match hs, hln, hstep with
    | [x0, x1], _, h0 =>
      obtain ⟨-, hu⟩ := h0.prem _ (List.getElem_mem (n := 0) (by simp [ue_key_confirmation]))
      simp only [ue_key_confirmation, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu
      obtain ⟨pρ, ρ, hsρ, sρ, rfl, -, -, -, -, -, -, eK⟩ := origin_St_2_UE hes hu
      obtain ⟨u, -, hu1⟩ := ue_receive_authReq_freshness_success_send_authResp.premAt_0 sρ
      have hltk : ltkOk ρ.supi ρ.idHN ρ.k ρ.sqn_root trP := stored_es hinv hes_eq hu1
      exact ⟨pre, σ, _, x1, pρ, ρ, hsρ, h0, rfl, sρ, rfl, eK.symm, hltk.1⟩
  obtain ⟨pre, σ, x0, x1, pρ, ρ, hsρ, s0, rfl, sρ, rfl, et, hsub⟩ := up h1
  obtain ⟨pre', σ', x0', x1', pρ', ρ', hsρ', s0', rfl, sρ', rfl, et', hsub'⟩ := up h2
  have hn := sρ.wf
  have hn' := sρ'.wf
  simp only [ue_receive_authReq_freshness_success_send_authResp] at hn hn'
  obtain ⟨-, -, -, -, -, hn1, -, -, hn2, -⟩ := hn
  obtain ⟨-, -, -, -, -, hn1', -, -, hn2', -⟩ := hn'
  obtain ⟨ek, eR, -, masked⟩ := kseaf_inj (et.symm.trans et')
  obtain ⟨_, n⟩ := g2_union_node hn1 hn2
  obtain ⟨_, n'⟩ := g2_union_node hn1' hn2'
  rw [← ek, ← eR, mask_union, mask_union] at masked
  have eS := sqn_xor_cancel n n' masked
  rw [← ek] at hsub'
  obtain ⟨es1, es2⟩ := subRel_unique hinv hsub hsub'
  have use : ∀ {pρ : List (Entry Fact Action)} {ρ : ue_receive_authReq_freshness_success_send_authResp.Vars}
      {hsρ : List Nat}, StepAt rules es pρ ue_receive_authReq_freshness_success_send_authResp ρ hsρ →
      ActionAt (build es) (pρ.length + ue_receive_authReq_freshness_success_send_authResp.nFresh)
        (.user (Action.Sqn_UE_Use ρ.supi ρ.idHN (union(ρ.SqnUE, ρ.dif)))) := by
    intro pρ ρ hsρ s
    exact (actionAt_build hd es _ _).2 ⟨_, s.event, by
      simp [Rule.instAt, mkInstance, ue_receive_authReq_freshness_success_send_authResp]⟩
  have hu1 := use sρ
  have hu2 := use sρ'
  rw [← es1, ← es2, ← eS] at hu2
  have hp := huniq _ _ _ _ _ ⟨hu1, hu2⟩
  have hp' : pρ.length = pρ'.length := by omega
  have := s0.same_of_linear hl s0' (k := 0) (u := pρ.length + ue_receive_authReq_freshness_success_send_authResp.nFresh + 1 + 0)
    (by simp [Rule.instAt, mkInstance, ue_key_confirmation, Prem.isLinear])
    (by rw [hp']; simp [Rule.instAt, mkInstance, ue_key_confirmation, Prem.isLinear])
  omega

end

end «5G_aka».AE.Orig
