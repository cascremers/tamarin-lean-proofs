/-
  Design document §14 item 31, §16 (D70, D152, D208, D217): the lemma `aborted_and_resolved_exclusive`
  of `examples/sapic/fast/GJM-contract/contract.spthy` (the contract-signing protocol of Garay,
  Jakobsson and MacKenzie, as a SAPIC process with a trusted party), on Tamarin's translation of the
  processes, proven with Bob DyLean's methodology, without hypotheses.

  `AbortCert(ct)` and `ResolveCert(ct)` are logged by the witnesses for a signature of the TTP that
  they received. By the labels (`SapicGjmContractSetup`, `SapicGjmContractRules`), the TTP's key is
  secret and its signature predicate says what it signed (`TTPOK`):
  * **The abort certificate** `sign(<<ct, pk(sk1), pk2>, signed2>, skT)`, with the witness's check
    `<ct, pk(sk1), pk2> = check_getmsg(signed2, pk(sk1))`, is the answer of an abort section for `ct`
    (`abort_answer`): a `Resolve2` answer starts with `convertpcs(skT, ypcs1)`, never a tuple; a
    `Resolve1` answer `<ysig1, convertpcs(skT, ypcs2)>` would need `ysig1 = <ct, pk(sk1), pk2>`, and its
    checks `checkpcs(…) = true` and `check_getmsg(ysig1, pk1) = ct'` then ask `ct'` to be both the
    tuple and the stuck `check_getmsg(<…>, pk1)`.
  * **The resolve certificate** `sign(<xsig1, xsig2>, skT)` with the witness's checks
    `verify(xsig1, pk1, check_getmsg(xsig1, pk1)) = true` and `check_getmsg(xsig1, pk1) =
    check_getmsg(xsig2, pk2)` has `xsig1 = sign(pk(x), x)`, `xsig2 = sign(pk(x), y)` and the contract
    `pk(x)`; it is the answer of a `Resolve2` or `Resolve1` section for `pk(x)`, by that section's check
    `checkpcs(ct', …, pcs(sign(ct', …), …)) = true` (`resolve_answer`).
  * **The store and the locks** (`TamarinDyLean/ProtocolProofs/SapicLocks.lean`, D217). Each answer's section locked
    `ct`, found no entry for it (`IsNotSet(ct)`), inserted, and unlocked (`secA`, `secR2`, `secR1`, back
    from the stored state before the output). Two such sections with different lock names do not
    overlap (`locking_k`: the earlier one's unique unlock comes before the later lock), so the later
    lookup comes after the earlier insert, which `set_notin` excludes (`excl`).
-/
import Distribution.examples.sapic.fast.GJM_contract.contract.Theory
import Distribution.examples.sapic.fast.GJM_contract.contract.SapicGjmContractRules
import TamarinDyLean.ProtocolProofs.SapicLocks

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open DY Tamarin Tamarin.SapicR
open Tamarin.Notation

namespace Contract

-- origin lemmas of the sections' state facts (D82, D216)
#tamarin_origin_kit origin_State_1111111112111 origin_State_111111111211 origin_State_11111111121
  origin_State_1111111112 origin_State_111111111
  origin_State_11112111111112111 origin_State_1111211111111211 origin_State_111121111111121
  origin_State_11112111111112 origin_State_1111211111111
  origin_State_1111212111111112111 origin_State_111121211111111211 origin_State_11112121111111121
  origin_State_1111212111111112 origin_State_111121211111111

/-! ## Messages -/

theorem pair_inj {a b c d : Bytes} (h : ⟪a, b⟫ = ⟪c, d⟫) : a = c ∧ b = d := by
  rw [hpair, hpair] at h
  have := (node_inj h).2
  simp only [List.cons.injEq, and_true] at this
  exact this

theorem node_ne {f g : String} {as bs : List Bytes} (h : f ≠ g) : node f as ≠ node g bs :=
  fun e => h (node_inj e).1

/-- **The abort certificate is the answer of an abort section for its contract.** -/
theorem abort_answer {k ct sk1 pk2 s2 : Bytes} {E : ExecTrace} (h : TTPOK k ⟪⟪ct, pk(sk1), pk2⟫, s2⟫ E)
    (hc : ⟪ct, pk(sk1), pk2⟫ = check_getmsg(s2, pk(sk1))) :
    ∃ l pk1' pk2' ysig, Stored E (Fact.State_1111111112111 l ct pk1' pk2' k ysig) := by
  have hX : (⟪ct, pk(sk1), pk2⟫ : Bytes) = node "pair" [ct, ⟪pk(sk1), pk2⟫] := hpair _ _
  rcases h with ⟨l, a, b, c, d, hm, hs⟩ | ⟨l, ypcs1, ysig2, ct', pk1', pk2', hm, hcp, hs⟩ |
      ⟨ypcs2, ysig1, l, ct', pk1', pk2', hm, hg, hcp, hs⟩
  · obtain ⟨h1, -⟩ := pair_inj hm
    have h1' : (⟪ct, ⟪pk(sk1), pk2⟫⟫ : Bytes) = ⟪a, ⟪b, c⟫⟫ := h1
    obtain ⟨rfl, -⟩ := pair_inj h1'
    exact ⟨l, b, c, d, hs⟩
  · exfalso
    obtain ⟨h1, -⟩ := pair_inj hm
    rw [hX] at h1
    rcases conv_cases k ypcs1 with he | ⟨xc, xsk, ypk, -, he⟩ <;> rw [he] at h1 <;>
      exact node_ne (by decide) h1
  · exfalso
    obtain ⟨h1, h2⟩ := pair_inj hm
    subst h1
    rcases getmsg_cases s2 pk(sk1) with he | ⟨m, k2, rfl, -, hm2⟩
    · rw [he, hX] at hc; exact node_ne (by decide) hc
    rw [hm2] at hc
    subst hc
    rcases conv_cases k ypcs2 with he | ⟨xc, xsk, ypk, rfl, he⟩
    · rw [he] at h2; exact node_ne (by decide) h2
    rw [he] at h2
    obtain ⟨-, hl⟩ := node_inj h2
    simp only [List.cons.injEq, and_true] at hl
    obtain ⟨hxc, rfl⟩ := hl
    rcases checkpcs_true hcp with ⟨ysk, -, hf⟩ | ⟨xsk', -, hp⟩
    · exact node_ne (by decide) hf
    obtain ⟨-, hl⟩ := node_inj hp
    simp only [List.cons.injEq, and_true] at hl
    obtain ⟨-, hl2⟩ := node_inj hl.1
    simp only [List.cons.injEq, and_true] at hl2
    have hct : ⟪ct, pk(sk1), pk2⟫ = ct' := hxc.trans hl2.1
    rw [← hct] at hg
    rcases getmsg_cases ⟪ct, pk(sk1), pk2⟫ pk1' with he2 | ⟨m', k', hX2, -, -⟩
    · rw [he2] at hg; exact node_ne (by decide) (hg.trans hX)
    · rw [hX] at hX2; exact node_ne (by decide) hX2

/-- **The resolve certificate is the answer of a resolve section for its contract.** -/
theorem resolve_answer {k xsig1 xsig2 pk1 pk2 : Bytes} {E : ExecTrace} (h : TTPOK k ⟪xsig1, xsig2⟫ E)
    (hv : verify(xsig1, pk1, check_getmsg(xsig1, pk1)) = true())
    (hgm : check_getmsg(xsig1, pk1) = check_getmsg(xsig2, pk2)) :
    (∃ l ypcs1 ysig2 pk1' pk2', Stored E (Fact.State_11112111111112111 l k ypcs1 ysig2 (check_getmsg(xsig1, pk1)) pk1' pk2')) ∨
    (∃ ypcs2 ysig1 l pk1' pk2', Stored E (Fact.State_1111212111111112111 k ypcs2 ysig1 l (check_getmsg(xsig1, pk1)) pk1' pk2')) := by
  obtain ⟨x2, hx1, hc⟩ := verify_true hv
  -- the contract: `pk1 = pk(x2)` and `check_getmsg(xsig1, pk1) = pk1`
  have hpk1 : pk1 = node "pk" [x2] ∧ check_getmsg(xsig1, pk1) = pk1 := by
    rcases getmsg_cases xsig1 pk1 with he | ⟨m, k', hs, hk, hm⟩
    · rw [he] at hc; exact absurd (node_inj hc).1 (by decide)
    · rw [hx1] at hs
      obtain ⟨-, hl⟩ := node_inj hs
      simp only [List.cons.injEq, and_true] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact ⟨hm ▸ hc, hm⟩
  obtain ⟨hp1, hcp1⟩ := hpk1
  rw [hcp1] at hgm ⊢
  -- `xsig2 = sign(pk1, k2)`
  obtain ⟨k2, hx2⟩ : ∃ k2, xsig2 = node "sign_u" [pk1, k2] := by
    rcases getmsg_cases xsig2 pk2 with he | ⟨m, k', hs, hk, hm⟩
    · rw [he, hp1] at hgm; exact absurd (node_inj hgm).1 (by decide)
    · rw [hm] at hgm; subst hgm; exact ⟨k', hs⟩
  rcases h with ⟨l, a, b, c, d, hm, hs⟩ | ⟨l, ypcs1, ysig2, ct', pk1', pk2', hm, hcp, hs⟩ |
      ⟨ypcs2, ysig1, l, ct', pk1', pk2', hm, hg, hcp, hs⟩
  · exfalso
    obtain ⟨h1, -⟩ := pair_inj hm
    rw [hx1] at h1
    exact node_ne (by decide) (h1.trans (hpair a ⟪b, c⟫))
  · left
    obtain ⟨h1, -⟩ := pair_inj hm
    rcases conv_cases k ypcs1 with he | ⟨xc, xsk, ypk, rfl, he⟩
    · rw [he, hx1] at h1; exact absurd (node_inj h1).1 (by decide)
    rw [he, hx1] at h1
    obtain ⟨-, hl⟩ := node_inj h1
    simp only [List.cons.injEq, and_true] at hl
    obtain ⟨rfl, rfl⟩ := hl
    rcases checkpcs_true hcp with ⟨ysk, -, hf⟩ | ⟨xsk', -, hp⟩
    · exact absurd (node_inj hf).1 (by decide)
    obtain ⟨-, hl⟩ := node_inj hp
    simp only [List.cons.injEq, and_true] at hl
    obtain ⟨-, hl2⟩ := node_inj hl.1
    simp only [List.cons.injEq, and_true] at hl2
    rw [← hl2.1] at hs
    exact ⟨l, _, ysig2, pk1', pk2', hs⟩
  · right
    obtain ⟨-, h2⟩ := pair_inj hm
    rcases conv_cases k ypcs2 with he | ⟨xc, xsk, ypk, rfl, he⟩
    · rw [he, hx2] at h2; exact absurd (node_inj h2).1 (by decide)
    rw [he, hx2] at h2
    obtain ⟨-, hl⟩ := node_inj h2
    simp only [List.cons.injEq, and_true] at hl
    obtain ⟨rfl, rfl⟩ := hl
    rcases checkpcs_true hcp with ⟨ysk, -, hf⟩ | ⟨xsk', -, hp⟩
    · exact absurd (node_inj hf).1 (by decide)
    obtain ⟨-, hl⟩ := node_inj hp
    simp only [List.cons.injEq, and_true] at hl
    obtain ⟨-, hl2⟩ := node_inj hl.1
    simp only [List.cons.injEq, and_true] at hl2
    rw [← hl2.1] at hs
    exact ⟨_, ysig1, l, pk1', pk2', hs⟩

/-! ## The sections: lock, empty lookup, insert, unlock -/

/-- **A critical section on `ct` that inserted**: it locked `ct` at `a` (`Lock_k(p, l, ct)` and
    `Lock(p, l, ct)`, and no other `Lock` there), found no entry at `n` (`IsNotSet(ct)`), inserted at `s`
    and unlocked at `u` (`Unlock(p, l, ct)`), in this order. -/
def Sec (lockK : Bytes → Bytes → Bytes → Action) (p : Bytes) (E : ExecTrace) (ct : Bytes) : Prop :=
  ∃ l a n s u v, a < n ∧ n < s ∧ s < u ∧
    ActionAt E a (LAction.user (lockK p l ct)) ∧ ActionAt E a (LAction.user (Action.Lock p l ct)) ∧
    (∀ p' l' x', ActionAt E a (LAction.user (Action.Lock p' l' x')) → p' = p) ∧
    ActionAt E n (LAction.user (Action.IsNotSet ct)) ∧
    ActionAt E s (LAction.user (Action.Insert ct v)) ∧
    ActionAt E u (LAction.user (Action.Unlock p l ct))

/-- **Two sections on one contract with different lock names do not both insert**: the earlier lock's
    unlock (its only one, `locking_k`) comes before the later lock, so the later section's lookup comes
    after the earlier insert, which `set_notin` excludes. -/
theorem excl {lk1 lk2 uk1 uk2 : Bytes → Bytes → Bytes → Action} {p1 p2 ct : Bytes} {E : ExecTrace}
    (hL1 : Locking lk1 Action.Lock uk1 Action.Unlock E) (hL2 : Locking lk2 Action.Lock uk2 Action.Unlock E)
    (hns : set_notin E) (h1 : Sec lk1 p1 E ct) (h2 : Sec lk2 p2 E ct) (hp : p1 ≠ p2) : False := by
  obtain ⟨l1, a1, n1, s1, u1, v1, han1, hns1, hsu1, hK1, hB1, hO1, hN1, hI1, hU1⟩ := h1
  obtain ⟨l2, a2, n2, s2, u2, v2, han2, hns2, hsu2, hK2, hB2, hO2, hN2, hI2, hU2⟩ := h2
  rcases Nat.lt_trichotomy a1 a2 with hlt | heq | hgt
  · rcases hL1 p1 p2 l1 ct l2 a1 a2 ⟨hK1, hB2⟩ with (⟨-, t2, ⟨⟨⟨⟨-, -⟩, ht2⟩, huniq⟩, -⟩, -⟩ | h) | h
    · have e1 := huniq u1 p1 hU1
      have e2 := hns ct n2 hN2 s1 v1 hI1
      omega
    · omega
    · omega
  · subst heq; exact hp (hO1 p2 l2 ct hB2).symm
  · rcases hL2 p2 p1 l2 ct l1 a2 a1 ⟨hK2, hB1⟩ with (⟨-, t2, ⟨⟨⟨⟨-, -⟩, ht2⟩, huniq⟩, -⟩, -⟩ | h) | h
    · have e1 := huniq u2 p2 hU2
      have e2 := hns ct n1 hN1 s2 v2 hI2
      omega
    · omega
    · omega

set_option hygiene false in
/-- `back h => p σ hs h' e hu`: the step `h'` that stored the state fact (premise 0) consumed by step
    `h`, the equalities `e` of its terms with `h`'s, and the position `hu` of the stored fact. -/
local macro "back " h:ident " => " p:ident σ:ident hs:ident h2:ident hE:ident hlt:ident : tactic => `(tactic| (
  obtain ⟨_u, $hlt, _hstu⟩ := Tamarin.SapicR.prem0_stored $h rfl
  first
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111111211 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111111121 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111112 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111211111111211 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111121111111121 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11112111111112 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111211111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111121211111111211 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11112121111111121 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111212111111112 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111121211111111 hes _hstu
  clear _hstu))

section Steps

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- **The abort section**, back from its state before the output. -/
theorem secA {u0 : Nat} {l ct pk1 pk2 k ysig : Bytes}
    (hu : es[u0]? = some (.st (.user (Fact.State_1111111112111 l ct pk1 pk2 k ysig)))) :
    Sec Action.Lock_0 (pub "0") (build es) ct := by
  obtain ⟨p1, σ1, hs1, h1, -, e1⟩ := origin_State_1111111112111 hes hu
  back h1 => p2 σ2 hs2 h2 e2 l2
  back h2 => p3 σ3 hs3 h3 e3 l3
  back h3 => p4 σ4 hs4 h4 e4 l4
  back h4 => p5 σ5 hs5 h5 e5 l5
  have hU := act_of_step trace_disjoint h1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hI := act_of_step trace_disjoint h3 (List.mem_cons_self ..)
  have hN := act_of_step trace_disjoint h4 (List.mem_cons_self ..)
  have hK := act_of_step trace_disjoint h5 (List.mem_cons_self ..)
  have hB := act_of_step trace_disjoint h5 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hO : ∀ p' l' x', ActionAt (build es) (p5.length + lockct_0_11111111.nFresh)
      (LAction.user (Action.Lock p' l' x')) → p' = pub "0" := by
    intro p' l' x' h'
    have := act_in_inst trace_disjoint h5 h'
    simp [lockct_0_11111111] at this
    exact this.1
  simp only [e1, e2, e3, e4, e5] at hU hI hN hK hB
  exact ⟨_, _, _, _, _, _, by omega, by omega, by omega, hK, hB, hO, hN, hI, hU⟩

/-- **The `Resolve2` section**, back from its state before the output. -/
theorem secR2 {u0 : Nat} {l k ypcs1 ysig2 ct pk1 pk2 : Bytes}
    (hu : es[u0]? = some (.st (.user (Fact.State_11112111111112111 l k ypcs1 ysig2 ct pk1 pk2)))) :
    Sec Action.Lock_1 (pub "1") (build es) ct := by
  obtain ⟨p1, σ1, hs1, h1, -, e1⟩ := origin_State_11112111111112111 hes hu
  back h1 => p2 σ2 hs2 h2 e2 l2
  back h2 => p3 σ3 hs3 h3 e3 l3
  back h3 => p4 σ4 hs4 h4 e4 l4
  back h4 => p5 σ5 hs5 h5 e5 l5
  have hU := act_of_step trace_disjoint h1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hI := act_of_step trace_disjoint h3 (List.mem_cons_self ..)
  have hN := act_of_step trace_disjoint h4 (List.mem_cons_self ..)
  have hK := act_of_step trace_disjoint h5 (List.mem_cons_self ..)
  have hB := act_of_step trace_disjoint h5 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hO : ∀ p' l' x', ActionAt (build es) (p5.length + lockct_0_111121111111.nFresh)
      (LAction.user (Action.Lock p' l' x')) → p' = pub "1" := by
    intro p' l' x' h'
    have := act_in_inst trace_disjoint h5 h'
    simp [lockct_0_111121111111] at this
    exact this.1
  simp only [e1, e2, e3, e4, e5] at hU hI hN hK hB
  exact ⟨_, _, _, _, _, _, by omega, by omega, by omega, hK, hB, hO, hN, hI, hU⟩

/-- **The `Resolve1` section**, back from its state before the output. -/
theorem secR1 {u0 : Nat} {k ypcs2 ysig1 l ct pk1 pk2 : Bytes}
    (hu : es[u0]? = some (.st (.user (Fact.State_1111212111111112111 k ypcs2 ysig1 l ct pk1 pk2)))) :
    Sec Action.Lock_2 (pub "2") (build es) ct := by
  obtain ⟨p1, σ1, hs1, h1, -, e1⟩ := origin_State_1111212111111112111 hes hu
  back h1 => p2 σ2 hs2 h2 e2 l2
  back h2 => p3 σ3 hs3 h3 e3 l3
  back h3 => p4 σ4 hs4 h4 e4 l4
  back h4 => p5 σ5 hs5 h5 e5 l5
  have hU := act_of_step trace_disjoint h1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hI := act_of_step trace_disjoint h3 (List.mem_cons_self ..)
  have hN := act_of_step trace_disjoint h4 (List.mem_cons_self ..)
  have hK := act_of_step trace_disjoint h5 (List.mem_cons_self ..)
  have hB := act_of_step trace_disjoint h5 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hO : ∀ p' l' x', ActionAt (build es) (p5.length + lockct_0_11112121111111.nFresh)
      (LAction.user (Action.Lock p' l' x')) → p' = pub "2" := by
    intro p' l' x' h'
    have := act_in_inst trace_disjoint h5 h'
    simp [lockct_0_11112121111111] at this
    exact this.1
  simp only [e1, e2, e3, e4, e5] at hU hI hN hK hB
  exact ⟨_, _, _, _, _, _, by omega, by omega, by omega, hK, hB, hO, hN, hI, hU⟩

end Steps

/-! ## The lemma -/

/-- **`aborted_and_resolved_exclusive`**: no contract has both an abort and a resolve certificate.
    The abort certificate is the answer of an abort section for `ct` (`abort_answer`), the resolve
    certificate that of a `Resolve2` or `Resolve1` section for `ct` (`resolve_answer`); both sections
    found no entry for `ct` and inserted one, under locks with different names, which `excl` excludes. -/
theorem aborted_and_resolved_exclusive_proof : aborted_and_resolved_exclusive := by
  intro tr h hlin hr ⟨ct, i, j, hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := invariant_of_restricted rules P P_closed rules_ok _ h hr.2.2.1
  obtain ⟨-, -, -, k, sk1, pk2, s2, hA, hAc⟩ := act_inv hinv hi
  obtain ⟨-, -, -, k', xsig1, xsig2, pk1, pk2', hc, hR, hv, hgm⟩ := act_inv hinv hj
  obtain ⟨l, a, b, c, uA, hsA⟩ := abort_answer (ttpOK_later (prefix_erase_le trP i) hA) hAc
  have hsR := resolve_answer (ttpOK_later (prefix_erase_le trP j) hR) hv hgm
  rw [← hc] at hsR
  obtain ⟨es, he, hes⟩ := build_of_reachable trace_disjoint h
  rw [he] at hsA hsR hr
  have hSA := secA hes (es_of_build_at trace_disjoint hsA)
  have L0 : Locking Action.Lock_0 Action.Lock Action.Unlock_0 Action.Unlock (build es) := hr.2.2.2.2.2.1
  have L1 : Locking Action.Lock_1 Action.Lock Action.Unlock_1 Action.Unlock (build es) := hr.2.2.2.2.2.2.1
  have L2 : Locking Action.Lock_2 Action.Lock Action.Unlock_2 Action.Unlock (build es) := hr.2.2.2.2.2.2.2.1
  rcases hsR with ⟨l', y1, y2, q1, q2, uR, hsR⟩ | ⟨y1, y2, l', q1, q2, uR, hsR⟩
  · exact excl L0 L1 hr.2.1 hSA (secR2 hes (es_of_build_at trace_disjoint hsR))
      (fun e => absurd (pub_inj e) (by decide))
  · exact excl L0 L2 hr.2.1 hSA (secR1 hes (es_of_build_at trace_disjoint hsR))
      (fun e => absurd (pub_inj e) (by decide))

end Contract
