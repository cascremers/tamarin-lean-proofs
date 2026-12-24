/-
  Proof support: the lemma `Fin_unique` of `examples/csf12/Artificial.spthy` (the
  artificial protocol of the CSF'12 paper), proven end to end on the generated theory with
  the invariants on stored facts (`TamarinDyLean/Traces/Origin.lean`).

  `Keys_must_be_revealed` needs a secrecy argument (`TamarinDyLean/ProtocolProofs/Secrecy.lean`): the
  attacker can only learn `x` by decrypting `senc(x, k)`, so it needs `k` first.

  The proofs assume that DyLean's trace entries are disjoint (`TraceDisjoint`); the
  second one also that its values are (`BytesDisjoint`) and that the attacker is exactly
  the one the DSL builds (`AttackerExact`).

  Superseded under D70 (design document §10): this proof assumes `AttackerExact` (§17, item 3);
  `ArtificialDyLeanProofs.lean` proves the lemma with Bob DyLean's methodology, without hypotheses. Kept as
  an example of the safety invariant (§14).
-/
import Distribution.examples.csf12.Artificial.Theory
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.Secrecy

open DY Tamarin

namespace Artificial.Proofs

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

open Artificial

/-- `Fin_unique`, proven: each `Fin(S, k)` is logged by an instance of `Step2`, which
    consumes a linear `St(S, k)`. Only `Step1` stores `St` facts, three entries after
    generating its fresh `S`. So both instances consume the same handle, and `Linear`
    makes them the same instance. -/
theorem fin_unique : Fin_unique := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr hlin _ S k a b ⟨ha, hb⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  have hl := (linear_build hd es).1 hlin
  -- a `Fin(S, k)` event consumes first the handle of an `St(S, k)` fact
  have key : ∀ x, ActionAt (build es) x (.user (Action.Fin S k)) →
      ∃ ri h, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some h ∧ es[h]? = some (.st (.user (Fact.St S k))) := by
    intro x hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl
    · simp [Step1] at hact
    · simp only [Step2, List.mem_singleton, Action.Fin.injEq] at hact
      obtain ⟨rfl, rfl⟩ := hact
      have hl2 : hs.length = 2 := by have := hstep.checks.1; simpa [Step2] using this
      match hs, hl2 with
      | [h1, h2], _ =>
        refine ⟨_, h1, hri, by simp [Rule.instAt, mkInstance, Step2, Prem.isLinear], ?_⟩
        exact (hstep.prem (Prem.linear (.user (Fact.St σ.x σ.k)), h1) (by simp [Step2])).2
    · simp [Reveal_key] at hact
  -- an `St(S, k)` fact is stored three entries after the random value `S`
  have st : ∀ h, es[h]? = some (.st (.user (Fact.St S k))) → ∃ t, S = freshValue t 32 ∧ h = t + 3 := by
    intro h hh
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hh
    rcases mem_rules hstep.mem with rfl | rfl | rfl
    · simp only [Step1, List.length_cons, List.length_nil] at hc hf
      match c, hc with
      | 0, _ =>
        simp only [List.getElem_cons_zero, Fact.St.injEq] at hf
        refine ⟨pre.length, ?_, by simp [Step1]⟩
        (rw [← hf.1]; try dsimp only [Step1.k, Step1.x]; rw [freshVec_get _ _ 0 (by decide)])
        rfl
      | 1, _ => simp at hf
    · simp [Step2] at hc
    · simp [Reveal_key] at hc
  obtain ⟨ra, ha', hra, hla, hta⟩ := key a ha
  obtain ⟨rb, hb', hrb, hlb, htb⟩ := key b hb
  obtain ⟨ta, eSa, rfl⟩ := st _ hta
  obtain ⟨tb, eSb, rfl⟩ := st _ htb
  obtain rfl : ta = tb := (freshValue_inj₂ (eSa.symm.trans eSb)).1
  exact (hl a b 0 0 (ta + 3) ra rb hra hrb hla hlb).1

/-! ## `Keys_must_be_revealed` -/

section Keys

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- `St(a, b)` comes from a step of `Step1`: `a` and `b` are its fresh values. -/
theorem st_from {h : Nat} {a b : Bytes} (hh : es[h]? = some (.st (.user (Fact.St a b)))) :
    ∃ pre σ hs, StepAt rules es pre Step1 σ hs ∧ a = freshValue (pre.length + 0) 32 ∧
      b = freshValue (pre.length + 1) 32 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hh
  rcases mem_rules hstep.mem with rfl | rfl | rfl
  · simp only [Step1, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St.injEq] at hf
      refine ⟨pre, σ, hs, hstep, ?_, ?_⟩
      · (rw [← hf.1]; try dsimp only [Step1.k, Step1.x]; rw [freshVec_get _ _ 0 (by decide)])
      · (rw [← hf.2]; try dsimp only [Step1.k, Step1.x]; rw [freshVec_get _ _ 1 (by decide)])
    | 1, _ => simp at hf
  · simp [Step2] at hc
  · simp [Reveal_key] at hc

/-- `Key(b)` comes from a step of `Step1`: `b` is its second fresh value. -/
theorem key_from {h : Nat} {b : Bytes} (hh : es[h]? = some (.st (.user (Fact.Key b)))) :
    ∃ pre σ hs, StepAt rules es pre Step1 σ hs ∧ b = freshValue (pre.length + 1) 32 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hh
  rcases mem_rules hstep.mem with rfl | rfl | rfl
  · simp only [Step1, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
    | 1, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.Key.injEq] at hf
      exact ⟨pre, σ, hs, hstep, by (rw [← hf]; try dsimp only [Step1.k, Step1.x]; rw [freshVec_get _ _ 1 (by decide)])⟩
  · simp [Step2] at hc
  · simp [Reveal_key] at hc

end Keys

/-- The signature has only the equations of pairs and symmetric encryption. -/
theorem sig_builtin : BuiltinOnly sig := .merge (.merge .pairing .symmetricEncryption) (.of_nil rfl)

/-- `Keys_must_be_revealed`, proven: `Fin(x, k)` is logged by `Step2`, which consumed
    `In(x)`, so the attacker knew `x`. The secrets `x` and `k` are the fresh values of one
    step `T` of `Step1`. While `k` is not revealed, everything sent is safe for them:
    `T` sends `senc(x, k)`, protected by `k`; the other steps of `Step1` send their own
    fresh values, which are not secret (`StepAt.fresh_unique`); `Reveal_key` sends the
    key of another step, or `k` after `Rev(k)`; and the attacker's random values are other
    values (`StepAt.fresh_ne_rand`). So the attacker cannot know `x`. -/
theorem keys_must_be_revealed (ha : AttackerExact sig) : Keys_must_be_revealed := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  have hb : BytesDisjoint := bytes_disjoint
  intro tr hr _ _ k S i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl
  · simp [Step1] at hact
  · simp only [Step2, List.mem_singleton, Action.Fin.injEq] at hact
    obtain ⟨rfl, rfl⟩ := hact
    have hl2 : hs.length = 2 := by have := hstep.checks.1; simpa [Step2] using this
    match hs, hl2 with
    | [h1, h2], _ =>
      obtain ⟨-, hst⟩ := hstep.prem (Prem.linear (.user (Fact.St σ.x σ.k)), h1) (by simp [Step2])
      obtain ⟨hlt2, hin⟩ := hstep.prem (Prem.linear (.In σ.x), h2) (by simp [Step2])
      -- the step `T` of `Step1` that generated `x` and `k`
      obtain ⟨preT, σT, hsT, hT, hx, hk⟩ := st_from hes hst
      -- the attacker knew `x` before it sent it
      obtain ⟨pre2, hpfx, hpos, hknow, -⟩ := in_origin hes hin
      have hK := (attackerKnows_buildE hd ha pre2 _).1 hknow
      refine Classical.byContradiction fun hno => ?_
      have hno' : ∀ j, j < pre.length → ¬ ActionAt (build es) j (.user (Action.Rev σ.k)) :=
        fun j hj hj' => hno ⟨j, hj', by simp [Step2]; omega⟩
      -- the secrets: the fresh values of `T`
      let Sec : Bytes → Prop := fun b => b = σ.x ∨ b = σ.k
      have sec_T : ∀ b, Sec b → ∃ j, j < Step1.nFresh ∧ b = freshValue (preT.length + j) 32 := by
        rintro b (rfl | rfl)
        · exact ⟨0, by decide, hx⟩
        · exact ⟨1, by decide, hk⟩
      have hSec : ∀ b, Sec b → ∃ t s, b = freshValue t s := by
        intro b hs; obtain ⟨j, -, he⟩ := sec_T b hs; exact ⟨_, _, he⟩
      -- a fresh value of another step is not secret, nor is an attacker's random value
      have other : ∀ {pre' : List (Entry Fact Action)} {r' : Rule Fact Action} {σ' : r'.Vars}
          {hs' : List Nat}, StepAt rules es pre' r' σ' hs' → ∀ j, j < r'.nFresh →
          pre'.length ≠ preT.length → ¬ Sec (freshValue (pre'.length + j) 32) := by
        intro pre' r' σ' hs' h' j hj hne hs
        obtain ⟨j', hj', he⟩ := sec_T _ hs
        exact hne (h'.fresh_unique rule_names_nodup hT hj hj' he).1
      have rand : ∀ {pre' : List (Entry Fact Action)} {s : Nat},
          pre' ++ [.rnd s, .net (freshValue pre'.length s)] <+: es → ¬ Sec (freshValue pre'.length s) := by
        intro pre' s h' hs
        obtain ⟨j, hj, he⟩ := sec_T _ hs
        exact hT.fresh_ne_rand hj h' he.symm
      have hpre2 : ∀ n, n < pre2.length → es[n]? = pre2[n]? := by
        intro n hn
        rw [getElem?_of_prefix hpfx (by simp; omega), List.getElem?_append_left hn]
      -- everything sent before `In(x)` is safe
      have hsent : ∀ (n : Nat) (m : Bytes), pre2[n]? = some (.net m) → Safe Sec (fun _ => True) m := by
        intro n m hn
        have hnl : n < pre2.length := (List.getElem?_eq_some_iff.1 hn).1
        have hn' : es[n]? = some (.net m) := by rw [hpre2 n hnl]; exact hn
        rcases net_origin hes hn' with ⟨pre3, s, hpfx3, rfl, rfl⟩ | ⟨pre3, r', σ', hs', o, ho, hstep', ho', rfl⟩
        · -- the attacker's own random value
          exact .atom _ (hb.app_rnd _ _) (rand hpfx3)
        · rcases mem_rules hstep'.mem with rfl | rfl | rfl
          · -- `Step1` sends `senc(x', k')`
            simp only [Step1, List.length_cons, List.length_nil] at ho ho'
            obtain rfl : o = 0 := by omega
            simp only [List.getElem_cons_zero] at ho'
            subst ho'
            rw [app_node sig_builtin rfl (by decide)]
            have hv0 : (freshVec pre3.length 2)[0] = freshValue (pre3.length + 0) 32 :=
              freshVec_get _ _ 0 (by decide)
            have hv1 : (freshVec pre3.length 2)[1] = freshValue (pre3.length + 1) 32 :=
              freshVec_get _ _ 1 (by decide)
            by_cases ht : pre3.length = preT.length
            · -- `T` itself: its key is secret
              refine .senc _ _ (.inr ?_) trivial
              (try dsimp only [Step1.k, Step1.x]; rw [hv1, ht]); exact hk.symm
            · refine .app _ _ ?_
              intro a ha
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl
              · (try dsimp only [Step1.k, Step1.x]; rw [hv0]); exact .atom _ (hb.app_rnd _ _) (other hstep' 0 (by decide) ht)
              · (try dsimp only [Step1.k, Step1.x]; rw [hv1]); exact .atom _ (hb.app_rnd _ _) (other hstep' 1 (by decide) ht)
          · simp [Step2] at ho
          · -- `Reveal_key` sends the key of a step of `Step1`
            simp only [Reveal_key, List.length_cons, List.length_nil] at ho ho'
            obtain rfl : o = 0 := by omega
            simp only [List.getElem_cons_zero] at ho'
            subst ho'
            have hl1 : hs'.length = 1 := by have := hstep'.checks.1; simpa [Reveal_key] using this
            match hs', hl1 with
            | [hk1], _ =>
              obtain ⟨-, hkey⟩ := hstep'.prem (Prem.linear (.user (Fact.Key σ'.k)), hk1) (by simp [Reveal_key])
              obtain ⟨pre5, σ5, hs5, h5, hk5⟩ := key_from hes hkey
              by_cases ht : pre5.length = preT.length
              · -- the key `k` of `T`: then `Rev(k)` was logged before
                refine (hno' pre3.length ?_ ((actionAt_build hd es _ _).2 ⟨_, hstep'.event, ?_⟩)).elim
                · simp [Reveal_key] at hnl ⊢; omega
                · simp [Rule.instAt, mkInstance, Reveal_key, hk5, ht, ← hk]
              · rw [hk5]; exact .atom _ (hb.app_rnd _ _) (other h5 1 (by decide) ht)
      have := knows_safe hb sig_builtin rfl hSec hsent _ hK
      exact this.not_sec (fun b hs => by obtain ⟨t, s, rfl⟩ := hSec b hs; exact hb.app_rnd t s) (.inl rfl)
  · simp [Reveal_key] at hact

end Artificial.Proofs
