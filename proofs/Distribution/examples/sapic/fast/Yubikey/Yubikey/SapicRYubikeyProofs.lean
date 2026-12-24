/-
  Design document §14 item 31, §16 (D70, D71): `no_replay` and `Login_invalidates_smaller_counters`
  of `examples/sapic/fast/Yubikey/Yubikey.spthy`, on Tamarin's translation of the processes,
  without hypotheses. (The theory is named `Yubikey`, as `Distribution/examples/related_work/YubiSecure_KS_STM12/Yubikey/Theory.lean`, so Lake builds it separately.)

  Both follow from the restriction `slightly_weaker_invariant`: of two logins of `pid` with key `k`,
  the later one has a counter `tc1 + z`, a multiset union with a further element. A union with a
  further element is not the value itself (`no_absorb`), and unions are associative (`assoc`); these
  multiset lemmas are those of `Distribution/examples/related_work/YubiSecure_KS_STM12/Yubikey_multiset/YubikeyMultisetProofs.lean`. Two logins at one position
  are one step, with one counter.
-/
import Distribution.examples.sapic.fast.Yubikey.Yubikey.SapicRYubikey
import Distribution.Shared.SAPIC.TraceLemmas
import TamarinDyLean.ProtocolProofs.Multiset

set_option linter.unusedSimpArgs false

open DY Tamarin Tamarin.SapicR
open Tamarin.Notation

namespace Yubikey

#tamarin_disjointness

set_option hygiene false in
/-- The steps of the theory's rules whose actions include the one in `hm`. -/
local macro "sapic_cases " h:ident hm:ident : tactic => `(tactic| (
  rcases mem_rules ($h).mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, p_0_, p_1_, newSLpid_0_1, newStateChannelchannel_0_11, newYLpid_0_111, newStateChannelchannel_0_1111, newLpid_0_11111, outLpid_0_111111, p_0_1111111, p_1_1111111, p_0_11111111, ServerSLpidLpid_0_111111111, inLpidnoncesencsecretidtcnprk_0_1111111111, lockSLpid_0_11111111111, lookupSLpidastuple_0_111111111111, lookupSLpidastuple_1_111111111111, inotc_0_1111111111111, iftuplesecretidkotc_0_11111111111111, iftuplesecretidkotc_1_11111111111111, ifSmallerotctc_0_111111111111111, ifSmallerotctc_1_111111111111111, eventInitStuffLpidsecretidktupleotctc_0_1111111111111111, eventLoginLpidktc_0_11111111111111111, insertSLpidsecretidktc_0_111111111111111111, unlockSLpid_0_1111111111111111111, p_0_11111111111111111111, p_0_1111111111111112, p_0_111111111111112, p_0_1111111111112, newk_0_111111112, eventSeck_0_1111111121, newsecretid_0_11111111211, insertSLpidsecretidkzero_0_111111112111, insertYLpidonezero_0_1111111121111, eventYubiInitLpidsecretidk_0_11111111211111, p_0_111111112111111, p_1_111111112111111, YubikeyLpidYLpidSLpidsecretidk_0_1111111121111111, p_0_11111111211111111, p_1_11111111211111111, p_0_111111112111111111, lockYLpid_0_1111111121111111111, lookupYLpidassc_0_11111111211111111111, lookupYLpidassc_1_11111111211111111111, insc_0_111111112111111111111, insertYLpidonesc_0_1111111121111111111111, unlockYLpid_0_11111111211111111111111, p_0_111111112111111111111111, p_0_111111112111111111112, lockYLpid_0_1111111121111111112, lookupYLpidastc_0_11111111211111111121, lookupYLpidastc_1_11111111211111111121, insc_0_111111112111111111211, newnonce_0_1111111121111111112111, newnpr_0_11111111211111111121111, eventYubiPressLpidsecretidktc_0_111111112111111111211111, outLpidnoncesencsecretidtcnprk_0_1111111121111111112111111, insertYLpidonetc_0_11111111211111111121111111, unlockYLpid_0_111111112111111111211111111, p_0_1111111121111111112111111111, p_0_111111112111111111212] at $hm:ident; done)))


/-! ## Multisets (as in `YubikeyMultisetProofs`) -/

theorem app_union (args : List Bytes) : app sig "union" args = mkUnion args := by
  simp [Tamarin.app, sig_multiset]

theorem union_arity : (sig.funs.filter (fun s => s.name == "union")).all (fun s => s.arity == 2) = true := by
  decide

theorem sig_union_arity (n : Nat) (h : sig.hasSym "union" n = true) : 2 ≤ n := by
  unfold Semantics.Signature.hasSym at h
  obtain ⟨s, hs, hsn⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at hsn
  have := List.all_eq_true.1 union_arity s (List.mem_filter.2 ⟨hs, by simp [hsn.1]⟩)
  simp only [beq_iff_eq] at this
  omega

theorem rhs_simple : sig.rules.all (fun r => rhsSimple r.rhs) = true := by decide

theorem ugood {b : Bytes} (h : IsNormal sig b) : UGood b :=
  normal_ugood bytes_disjoint sig_multiset sig_dh sig_xor sig_union_arity rhs_simple h

theorem args_pos {b : Bytes} (h : UGood b) : 1 ≤ (unionArgs b).length := by
  rcases h.unionArgs_cases with he | ⟨hl, -⟩
  · rw [he]; simp
  · omega

/-- The elements of a union of two good values. -/
theorem union_args {x y : Bytes} (hx : UGood x) (hy : UGood y) :
    (unionArgs (mkUnion [x, y])).Perm (unionArgs x ++ unionArgs y) := by
  have hl : 2 ≤ (unionArgs x).length + (unionArgs y).length := by
    have := args_pos hx; have := args_pos hy; omega
  have hp := List.mergeSort_perm (unionArgs x ++ unionArgs y) (fun a b => compare a b != .gt)
  unfold mkUnion
  have hf : [x, y].flatMap unionArgs = unionArgs x ++ unionArgs y := by simp
  rw [hf]
  generalize (unionArgs x ++ unionArgs y).mergeSort (fun a b => compare a b != .gt) = s at hp
  rcases s with _ | ⟨w, _ | ⟨w', rest⟩⟩
  · have := hp.length_eq; simp only [List.length_append, List.length_nil] at this; omega
  · have := hp.length_eq; simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
  · show (unionArgs (node "union" (w :: w' :: rest))).Perm _
    rw [unionArgs_union]; exact hp

theorem mkUnion_flat' {l1 l2 : List Bytes} (h : (l1.flatMap unionArgs).Perm (l2.flatMap unionArgs)) :
    mkUnion l1 = mkUnion l2 := by
  unfold mkUnion
  rw [mergeSort_perm_eq h]

/-- **Unions of good values are associative.** -/
theorem assoc {a b c : Bytes} (ha : UGood a) (hb : UGood b) (hc : UGood c) :
    mkUnion [mkUnion [a, b], c] = mkUnion [a, mkUnion [b, c]] := by
  apply mkUnion_flat'
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine ((union_args ha hb).append_right (unionArgs c)).trans ?_
  rw [List.append_assoc]
  exact ((union_args hb hc).append_left (unionArgs a)).symm

/-- **A union with a further value is not the value.** -/
theorem no_absorb {x z : Bytes} (hx : UGood x) (hz : UGood z) (h : mkUnion [x, z] = x) : False := by
  have e := congrArg (fun b => (unionArgs b).length) h
  rw [(union_args hx hz).length_eq, List.length_append] at e
  have := args_pos hz
  omega

theorem union_normal {x y : Bytes} (hx : IsNormal sig x) (hy : IsNormal sig y) :
    IsNormal sig union(x, y) :=
  .app "union" [x, y] (by simp only [List.length_cons, List.length_nil]; decide) (by simp [hx, hy])

/-! ## The lemmas -/

/-- Two logins at one position are one step, with one counter. -/
theorem same_login {es : List (Entry Fact Action)} (hes : ReachableE rules es) {pid k tc1 tc2 : Bytes} {t : Nat}
    (h1 : ActionAt (build es) t (LAction.user (Action.Login pid k tc1)))
    (h2 : ActionAt (build es) t (LAction.user (Action.Login pid k tc2))) : tc1 = tc2 := by
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes h1
  have hm2 := act_in_inst trace_disjoint hst h2
  sapic_cases hst hm
  simp only [eventLoginLpidktc_0_11111111111111111, List.mem_singleton, Action.Login.injEq] at hm hm2
  rw [hm.2.2, hm2.2.2]

theorem no_replay_proof : no_replay := by
  rintro tr h _ hr ⟨i, j, pid, k, x, ⟨hi, hj⟩, hne⟩
  obtain ⟨hswi, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  -- the counter is normal: it is the login step's
  have hxn : IsNormal sig x := by
    obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
    sapic_cases hst hm
    simp only [eventLoginLpidktc_0_11111111111111111, List.mem_singleton, Action.Login.injEq] at hm
    have hw := hst.wf
    simp only [eventLoginLpidktc_0_11111111111111111] at hw
    rw [hm.2.2]; simp only [hw]
  rcases hswi pid k x hxn x i j ⟨hi, hj⟩ with (⟨-, z, hz, e⟩ | hlt) | heq
  · rw [app_union] at e; exact no_absorb (ugood hxn) (ugood hz) e
  · rcases hswi pid k x hxn x j i ⟨hj, hi⟩ with (⟨-, z, hz, e⟩ | hlt') | heq
    · rw [app_union] at e; exact no_absorb (ugood hxn) (ugood hz) e
    · omega
    · exact hne heq.symm
  · exact hne heq

theorem Login_invalidates_smaller_counters_proof : Login_invalidates_smaller_counters := by
  rintro tr h _ hr pid k tc1 hn1 tc2 t1 t2 ⟨⟨h1, h2⟩, z, hz, e⟩
  obtain ⟨hswi, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hn2 : IsNormal sig tc2 := by rw [← e]; exact union_normal hn1 hz
  rcases hswi pid k tc1 hn1 tc2 t1 t2 ⟨h1, h2⟩ with (⟨hlt, -⟩ | hlt) | heq
  · exact hlt
  · -- the later login `t1` would hold `tc2 + z'`, and `tc2 = tc1 + z`
    exfalso
    rcases hswi pid k tc2 hn2 tc1 t2 t1 ⟨h2, h1⟩ with (⟨-, z', hz', e'⟩ | hlt') | heq
    · rw [← e] at e'
      simp only [app_union] at e'
      rw [assoc (ugood hn1) (ugood hz) (ugood hz')] at e'
      have hzz := union_normal hz hz'
      rw [app_union] at hzz
      exact no_absorb (ugood hn1) (ugood hzz) e'
    · omega
    · omega
  · -- one login step: `tc1 = tc2 = tc1 + z`
    exfalso
    subst heq
    have := same_login hes h1 h2
    rw [← this, app_union] at e
    exact no_absorb (ugood hn1) (ugood hz) e

end Yubikey
