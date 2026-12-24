/-
  Design document §16 (D70): the lemma `Keys_must_be_revealed` of `examples/csf12/Artificial.spthy`
  (the artificial protocol of the CSF'12 paper), proven with Bob DyLean's methodology, without
  hypotheses. (`ArtificialProofs.lean` proves it with the safety invariant, assuming `AttackerExact`.)

  `Step1` sends `senc(x, k)` for fresh `x` and `k`; `Step2` accepts if it receives `x`. A key `k` is
  corrupt once `Rev(k)` is logged, and so is `x`. The label of a fresh value can depend only on the
  value itself, so `x = freshAt t` is corrupt once the key generated right after it, `freshAt (t+1)`,
  is revealed (the positions of fresh values, D62): that is `k`. A received `x` is publishable before
  `Step2`'s event, so `Rev(k)` was logged before it.
-/
import Distribution.examples.csf12.Artificial.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin

namespace Artificial

#tamarin_proof_traces

/-- Corrupt once `Rev(k)` is logged. -/
def revLabel (k : Bytes) : Label where
  IsCorrupt E := ∃ j, ActionAt E j (LAction.user (Action.Rev k))
  isCorrupt_mono _ _ hle := fun ⟨j, h⟩ => ⟨j, actionAt_later hle h⟩

/-- The label of `x = freshAt t`: corrupt once the fresh value generated right after it is revealed. -/
def xLabel (x : Bytes) : Label where
  IsCorrupt E := ∃ t, x = freshAt t ∧ ∃ j, ActionAt E j (LAction.user (Action.Rev (freshAt (t + 1))))
  isCorrupt_mono _ _ hle := fun ⟨t, ht, j, h⟩ => ⟨t, ht, j, actionAt_later hle h⟩

instance preds : AppPreds where
  encPred _ _ _ := True
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

theorem lab_later {x : Bytes} {L : Label} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2)
    (h : x.Invariant tr1 ∧ x.label tr1 = L) : x.Invariant tr2 ∧ x.label tr2 = L :=
  ⟨Bytes.Invariant.mono_fast _ _ _ hle h.1,
    by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ h.1)]; exact h.2⟩

/-- `St(x, k)`: `x` and `k` are corrupt once `k` is revealed; so is `k` in `Key(k)`. -/
instance factInv : FactInv Fact where
  inv f tr := match f with
    | .St x k => (x.Invariant tr ∧ x.label tr = revLabel k) ∧ (k.Invariant tr ∧ k.label tr = revLabel k)
    | .Key k => k.Invariant tr ∧ k.label tr = revLabel k
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | St x k => exact ⟨lab_later hle h.1, lab_later hle h.2⟩
    | Key k => exact lab_later hle h

/-- `Fin(x, k)`: `k` was revealed before. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Fin _ k => ∃ j, ActionAt tr.erase j (LAction.user (Action.Rev k))
    | _ => True

#tamarin_proof_invariant

theorem xLabel_freshAt (t : Nat) : xLabel (freshAt t) = revLabel (freshAt (t + 1)) := by
  apply Label.ext
  intro E
  apply propext
  constructor
  · rintro ⟨t', ht, j, h⟩
    obtain rfl := freshAt_inj ht
    exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    exact ⟨t, rfl, j, h⟩

/-- The labels of `Step1`'s fresh values `x` and `k`. -/
def stepLabels : Nat → (Bytes → Label) × Usage
  | 0 => (fun v => xLabel v, Usage.nothing)
  | _ => (fun v => revLabel v, Usage.nothing)

theorem step1_ok : RuleInvF Step1 (fun _ i => stepLabels i) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ _
  refine ⟨by simp [eventInv_mkInstance, Step1], ?_⟩
  intro tr' hle _ _
  have h0 := hfr 0 (by decide)
  have h1 := hfr 1 (by decide)
  have hx : fr[0].label tr = revLabel fr[1] := by
    rw [h0.2.1]
    show xLabel fr[0] = revLabel fr[1]
    rw [(hpos 0 (by decide)).2, (hpos 1 (by decide)).2, xLabel_freshAt]
  have hxl := lab_later hle ⟨h0.1, hx⟩
  have hkl : fr[1].Invariant tr' ∧ fr[1].label tr' = revLabel fr[1] := lab_later hle ⟨h1.1, h1.2.1⟩
  have hflow : (fr[0].label tr').CanFlow (fr[1].label tr') tr'.erase := by
    rw [hxl.2, hkl.2]; exact Label.canFlow_refl _ _
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Step1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨hxl, hkl⟩
    · exact hkl
  · intro m hm
    simp only [Step1, List.mem_singleton] at hm
    subst hm
    rw [app_free sig_known rfl (by decide)]
    exact senc_publishable hxl.1 hkl.1 (.inl ⟨hflow, trivial⟩)⟩

theorem step2_ok : RuleInv Step2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St σ.x σ.k))) (by simp [Step2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨⟨-, hxl⟩, -⟩ := h1
  have h2 := hprems (Prem.linear (LFact.In σ.x)) (by simp [Step2])
  simp only [Prem.fact, stateInv_In] at h2
  have hc := corrupt_of_canFlow h2.2
  rw [hxl] at hc
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [Step2], by simp [Step2]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [Step2, List.mem_singleton] at ha
  subst ha
  exact hc⟩

theorem reveal_ok : RuleInv Reveal_key (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, Reveal_key, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hp := hprems (Prem.linear (LFact.user (Fact.Key σ.k))) (by simp [Reveal_key])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨hki, hkl⟩ := lab_later hle hp
  refine ⟨by simp [Reveal_key], ?_⟩
  intro m hm
  simp only [Reveal_key, List.mem_singleton] at hm
  subst hm
  refine ⟨hki, ?_⟩
  rw [hkl]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.Rev σ.k) (by simp [Reveal_key])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl
  · exact ⟨_, step1_ok⟩
  · exact ⟨_, step2_ok.toF⟩
  · exact ⟨_, reveal_ok.toF⟩

/-- **`Keys_must_be_revealed`**, proven with Bob DyLean's methodology, without hypotheses. -/
theorem Keys_must_be_revealed_proof : Keys_must_be_revealed := by
  intro tr h _ _ k S i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  obtain ⟨j, hj⟩ : ∃ j, ActionAt (trP.prefix i).erase j (LAction.user (Action.Rev k)) :=
    Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  rw [Trace.erase_prefix] at hj
  obtain ⟨hlt, hj'⟩ := actionAt_prefix hj
  exact ⟨j, hj', hlt⟩

end Artificial
