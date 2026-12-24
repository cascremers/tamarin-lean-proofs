/-
  Design document §16 (D70): the lemma `lesser_senc_secret` of `examples/features/multiset/counter.spthy`,
  proven with Bob DyLean's methodology, without hypotheses.

  The counter's key `s` is secret, and the protocol encrypts under it only counter values, which
  are `'1'` or multiset unions, never hashes: the encryption predicate says that the plaintext is
  no hash. So the attacker never knows an encryption `senc(h(y), s)` under a counter's key, and the
  lemma holds.
-/
import Distribution.examples.features.multiset.counter.Theory
import Distribution.examples.features.multiset.counter.MultisetCounterProofs

open DY Tamarin
open Tamarin.Notation

namespace counter

#tamarin_proof_traces

/-! ## Labels and predicates -/

instance preds : AppPreds where
  encPred _ m _ := ∀ y, m ≠ node "h" [y]
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A counter's key is secret and its value no hash. -/
instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Counter s x => s.Invariant tr ∧ s.label tr = Label.secret ∧ ∀ y, x ≠ node "h" [y]
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Counter s x =>
      exact ⟨Bytes.Invariant.mono_fast _ tr1 tr2 hle h.1,
        by rw [← Bytes.label.mono s tr1 tr2 hle (Bytes.wellFormed_of_invariant _ _ h.1)]; exact h.2.1, h.2.2⟩

/-- `Counter(s, x)`: `s` is secret. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Counter s _ => s.Invariant tr ∧ s.label tr = Label.secret
    | _ => True

#tamarin_proof_invariant

/-! ## The rules keep the invariant -/

theorem esenc (xs : List Bytes) : app sig "senc" xs = node "senc" xs := app_free sig_known rfl (by decide)
theorem eh (xs : List Bytes) : app sig "h" xs = node "h" xs := app_free sig_known rfl (by decide)

/-- A counter value `x + '1'` is no hash: a union, or `'1'`. -/
theorem union_not_hash (x y : Bytes) : union(x, pub "1") ≠ node "h" [y] := by
  rw [app_union]
  unfold mkUnion
  intro he
  split at he
  · rename_i z hz
    have hl := congrArg List.length hz
    rw [List.length_mergeSort] at hl
    have h1 : unionArgs (pub "1") = [pub "1"] := unionArgs_of_none (view_none_of_pub bytes_disjoint (isPub_pub "1"))
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h1, List.length_append,
      List.length_cons, List.length_nil] at hl
    have h0 : unionArgs x = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h0, h1, List.nil_append] at hz
    simp only [List.mergeSort_singleton, List.cons.injEq, and_true] at hz
    rw [← hz] at he
    have := congrArg (fun b => (Literal.bytesToLiteral b : Option ByteArray)) he
    simp only [bytes_disjoint.lit_node] at this
    have hp := isPub_pub "1"
    simp only [isPub, this, Option.isSome_none] at hp
    cases hp
  · exact absurd (node_inj he).1 (by decide)

theorem create_ok : RuleInv Create (fun _ _ => (fun _ => Label.secret, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, Create, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, by simp [Create]⟩
  intro c hc
  simp only [Create, List.mem_singleton] at hc
  subst hc
  refine ⟨h0.1, h0.2.1, fun y he => ?_⟩
  have := congrArg (fun b => (Literal.bytesToLiteral b : Option ByteArray)) he
  simp only [bytes_disjoint.lit_node] at this
  have hp := isPub_pub "1"
  simp only [isPub, this, Option.isSome_none] at hp
  cases hp⟩

theorem inc_ok : RuleInv Inc (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Counter σ.s σ.x))) (by simp [Inc])
  have h2 := hprems (Prem.linear (LFact.In σ.x)) (by simp [Inc])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2
  obtain ⟨hsi, hsl, hxh⟩ := h1
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Inc, List.mem_singleton] at ha
    subst ha
    exact ⟨hsi, hsl⟩
  intro tr' hle _ _
  have hsi' := Bytes.Invariant.mono_fast _ tr tr' hle hsi
  have hsl' : σ.s.label tr' = Label.secret := by
    rw [← Bytes.label.mono _ tr tr' hle (Bytes.wellFormed_of_invariant _ _ hsi)]; exact hsl
  have hx := Bytes.Publishable.mono_fast _ tr tr' hle h2
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Inc, List.mem_singleton] at hc
    subst hc
    exact ⟨hsi', hsl', union_not_hash σ.x⟩
  · intro o ho
    simp only [Inc, List.mem_singleton] at ho
    subst ho
    rw [esenc]
    refine senc_publishable hx.1 hsi' (.inl ⟨?_, hxh⟩)
    rw [hsl']
    intro trL _ h
    exact (Label.not_isCorrupt_secret trL h).elim⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl
  · exact ⟨_, create_ok⟩
  · exact ⟨_, inc_ok⟩

/-! ## The lemma -/

/-- **`lesser_senc_secret`**, proven with Bob DyLean's methodology: an encryption under a counter's
    key that the attacker knows was made by the protocol (the key is secret), so its plaintext is
    no hash; so the premise never holds. -/
theorem lesser_senc_secret_proof : lesser_senc_secret := by
  intro tr h _ _ x y _ i j s ⟨hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  exfalso
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  change _ ∧ _ at hev
  obtain ⟨hsi, hsl⟩ := hev
  obtain ⟨rk, hrk, hmk⟩ := hj
  have hkp : senc(h(y), s).Publishable (trP.prefix j) :=
    Trace.eventInv_of_eventLoggedAt rk j trP hinv hrk _ hmk
  rw [esenc, eh] at hkp
  rcases (senc_inv hkp).2 with ⟨-, hp⟩ | ⟨-, hsp⟩
  · exact hp y rfl
  · have e1 := Bytes.label.mono s _ _ (Trace.prefix_le trP i) (Bytes.wellFormed_of_invariant s _ hsi)
    have e2 := Bytes.label.mono s _ _ (Trace.prefix_le trP j) (Bytes.wellFormed_of_invariant s _ hsp.1)
    have hflow := hsp.2
    rw [e2, ← e1, hsl] at hflow
    exact Label.not_isCorrupt_secret _ (hflow trP.erase (Trace.erase.mono _ _ (Trace.prefix_le trP j))
      (Label.isCorrupt_pub _))

end counter
