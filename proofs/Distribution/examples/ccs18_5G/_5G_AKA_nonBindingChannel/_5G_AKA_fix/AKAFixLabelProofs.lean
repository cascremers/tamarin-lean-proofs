/-
  Design document §16: the agreements of the UE with the HSS of
  examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA_fix.spthy (5G AKA with the fix, CCS'18), proven with
  Bob DyLean's methodology, without hypotheses: on the serving network (`noninjectiveagreement_ue_hss_snname_noKeyRev`)
  and, injectively, on `K_seaf` (`injectiveagreement_ue_hss_kseaf_noKeyRev`).

  The invariant is `AKAFixInvSetup`, the one of `AKAInvSetup` with the fix: the MAC's message
  `<SQN, RAND, SNID>` names the serving network, so `f1`'s predicate records the HSS's `Running` on the
  SUPI, the serving network and `K_seaf` of that `AUTN`; each rule keeps it (`AKAFixRulesG1` … `G4`,
  `rules_ok` in `AKAFixInv`). The agreements are the action invariant of the UE's commits (`commitOk`). For
  injectivity it also records the commit's subscription and the counter that the UE used
  (`Sqn_UE_Use(supi, idHN, SQN)`): two commits on one `K_seaf` have one key, `RAND`, serving network and
  `SQN ⊕ AK`, so one `SQN` (it is a multiset union, `AK` is not), one subscription, and one `Use`
  (`sqn_ue_unique`, proven in `AKAFixSqnUnique` as in `AKAFixSourcesProofs`).
-/
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA_fix.Theory
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA_fix.AKAFixInv
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA_fix.AKAFixSqnUnique

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka_fix»

/-! ## From the invariant to the lemmas -/

section Final

variable {trP : ProofTrace} (hinv : trP.Invariant)
include hinv

omit hinv in
/-- An action logged in a prefix of the trace is logged in the trace. -/
theorem act_full {i j : Nat} {a : LAction Action} (h : ActionAt (trP.prefix i).erase j a) : ActionAt trP.erase j a := by
  rw [Trace.erase_prefix] at h; exact (actionAt_prefix h).2

/-- Two subscriptions with the same key are one: the same SUPI (positions) and home network (the event
    at `p + 3` logs one `Subscribe`). -/
theorem subRel_unique {s h k q s' h' q' : Bytes} (h1 : subRel s h k q trP.erase) (h2 : subRel s' h' k q' trP.erase) :
    s = s' ∧ h = h' := by
  obtain ⟨p, rfl, ek, -, hs⟩ := h1
  obtain ⟨p', rfl, ek', -, hs'⟩ := h2
  obtain rfl : p = p' := by have := freshAt_inj (ek.symm.trans ek'); omega
  refine ⟨rfl, ?_⟩
  obtain ⟨ri, hri, -, ⟨-, sqn, hacts⟩⟩ := act_inv hinv hs
  obtain ⟨ri', hri', hm'⟩ := hs'
  obtain rfl := eventLoggedAt_unique hri hri'
  rw [hacts] at hm'
  simp only [List.mem_cons, LAction.user.injEq, Action.Subscribe.injEq, List.not_mem_nil, or_false] at hm'
  rcases hm' with ⟨-, rfl⟩ | h
  · rfl
  · cases h

omit hinv in
theorem lift_sub {i : Nat} {s h k q : Bytes} (hsub : subRel s h k q (trP.prefix i).erase) : subRel s h k q trP.erase :=
  subRel_later (Trace.erase.mono _ _ (Trace.prefix_le trP i)) hsub

/-- **The UE's agreement with the HSS on the serving network** (`Commit`): the HSS ran with it, or a key was
    revealed by a party honest at the commit. -/
theorem commit_snname {i : Nat} {a b t : Bytes}
    (hi : ActionAt trP.erase i (LAction.user (Action.Commit a b ⟪pub "UE", pub "HSS", ⟪pub "snname", t⟫⟫))) :
    (∃ j, ActionAt trP.erase j (LAction.user (Action.Running b a ⟪pub "UE", pub "HSS", ⟪pub "snname", t⟫⟫))) ∨
      ∃ X key r, ActionAt trP.erase r (LAction.user (Action.Rev X ⟪pub "k", key⟫)) ∧
        ActionAt trP.erase i (LAction.user (Action.Honest X)) := by
  obtain ⟨ri, hri, hmem, hinvc⟩ := act_inv hinv hi
  have hok : commitOk a b ⟪pub "UE", pub "HSS", ⟪pub "snname", t⟫⟫ ri.actions (trP.prefix i).erase := hinvc
  rcases hok.2.2.2.1 t rfl hmem with ⟨j, hj⟩ | ⟨X, key, r, hr, hX⟩
  · exact .inl ⟨j, act_full hj⟩
  · exact .inr ⟨X, key, r, act_full hr, ri, hri, hX⟩

end Final

/-! ## One `K_seaf`, one commit -/

/-- `K_seaf` determines its key, `RAND`, serving network and `SQN ⊕ AK`. -/
theorem kseaf_inj {k R sn s k' R' sn' s' : Bytes} (e : kseaf k R sn s = kseaf k' R' sn' s') :
    k = k' ∧ R = R' ∧ sn = sn' ∧ s = s' := by
  have e' : node "KDF" [KDF(⟪f3(k, R), f4(k, R)⟫, ⟪snid sn, s⟫), snid sn] =
      node "KDF" [KDF(⟪f3(k', R'), f4(k', R')⟫, ⟪snid sn', s'⟫), snid sn'] := by
    rw [← hKDF, ← hKDF]; exact e
  have ea := (node_inj e').2
  simp only [List.cons.injEq, and_true] at ea
  rw [hKDF, hKDF] at ea
  have eb := (node_inj ea.1).2
  simp only [List.cons.injEq, and_true] at eb
  have e1 := g1_pair_inj eb.1
  rw [hf3, hf3] at e1
  have e3 := (node_inj e1.1).2
  simp only [List.cons.injEq, and_true] at e3
  have e2 := g1_pair_inj eb.2
  have e4 := (g1_pair_inj e2.1).2
  exact ⟨e3.1, e3.2, e4, e2.2⟩

/-- A sum of two distinct values that are their own only elements is a sum node of just these two. -/
theorem mkXor2_perm {a b : Bytes} (xa : XAtom a) (xb : XAtom b) (hne : a ≠ b) :
    ∃ L, mkXor [a, b] = node "xor" L ∧ L.Perm [a, b] := by
  have hflat : [a, b].flatMap xorArgs = [a, b] := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [xa, xb]; rfl
  unfold mkXor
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
    (e : xor(S, f5(k, R)) = xor(S', f5(k, R))) : S = S' := by
  have x1 : XAtom (f5(k, R)) := by rw [hf5]; exact xorArgs_node (by decide) (by decide)
  have xS : XAtom S := by rw [hS]; exact xorArgs_node (by decide) (by decide)
  have xS' : XAtom S' := by rw [hS']; exact xorArgs_node (by decide) (by decide)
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

/-! ## The lemmas -/

/-- **`noninjectiveagreement_ue_hss_snname_noKeyRev`**, with Bob DyLean's methodology. -/
theorem noninjectiveagreement_ue_hss_snname_noKeyRev_proof : noninjectiveagreement_ue_hss_snname_noKeyRev := by
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  exact commit_snname hinv hi

/-- **`injectiveagreement_ue_hss_kseaf_noKeyRev`**, with Bob DyLean's methodology: the HSS's `Running`
    from the MAC, before the commit; another commit on the same `K_seaf` used the same counter value of the
    same subscription, which is one step (`sqn_ue_unique`). -/
theorem injectiveagreement_ue_hss_kseaf_noKeyRev_proof : injectiveagreement_ue_hss_kseaf_noKeyRev := by
  intro tr h hlin hres a b t i hi
  have huniq := SqnU.sqn_ue_unique_proof tr h hlin hres
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem, hinvc⟩ := act_inv hinv hi
  have hok : commitOk a b ⟪pub "UE", pub "HSS", ⟪pub "K_seaf", t⟫⟫ ri.actions (trP.prefix i).erase := hinvc
  obtain ⟨⟨k, R, sn, S, L, sqn, hL, et, hsub, huse⟩, hrun⟩ := hok.2.2.2.2 t rfl hmem
  rcases hrun with ⟨j, hj⟩ | ⟨X, key, r, hr, hX⟩
  · refine .inl ⟨j, act_full hj, ?_, ?_⟩
    · obtain ⟨rj, hrj, -⟩ := hj
      have hl := Trace.lt_length_of_eventLoggedAt _ _ _ hrj
      rw [Trace.length_erase, Trace.length_prefix] at hl
      omega
    · rintro ⟨a2, b2, i2, hi2, hne⟩
      obtain ⟨ri2, hri2, hmem2, hinvc2⟩ := act_inv hinv hi2
      have hok2 : commitOk a2 b2 ⟪pub "UE", pub "HSS", ⟪pub "K_seaf", t⟫⟫ ri2.actions (trP.prefix i2).erase := hinvc2
      obtain ⟨⟨k2, R2, sn2, S2, L2, sqn2, hL2, et2, hsub2, huse2⟩, -⟩ := hok2.2.2.2.2 t rfl hmem2
      obtain ⟨rfl, rfl, rfl, es⟩ := kseaf_inj (et.symm.trans et2)
      obtain rfl := sqn_xor_cancel hL hL2 es
      obtain ⟨rfl, rfl⟩ := subRel_unique hinv (lift_sub hsub) (lift_sub hsub2)
      exact hne (huniq a b S i2 i ⟨⟨ri2, hri2, huse2⟩, ⟨ri, hri, huse⟩⟩)
  · exact .inr ⟨X, key, r, act_full hr, ri, hri, hX⟩

end «5G_aka_fix»
