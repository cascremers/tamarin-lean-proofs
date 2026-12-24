/-
  Design document §16: the lemmas `tag_start` and `reader_start` of
  `examples/features/xor/OTYT06-attacks-manual.spthy`, a copy of `OTYT06.spthy` printed by Tamarin,
  proven as for `OTYT06` (`Distribution/examples/features/xor/OTYT06/XorOTYT06Proofs.lean`), without hypotheses.

  No secret is needed: every fresh value has the public label, so every stored value is
  publishable, and so are the protocol's sums (`mkXor_publishable`) and hashes. The invariant is
  that the states `Tag(k, x)` and `Reader(k, kp)` exist only after `Setup(k)`: `Setup` stores them
  and logs `Setup(k)`, and the other rules keep `k`.
-/
import Distribution.examples.features.xor.OTYT06_attacks_manual.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace OTYT06

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := True
  hashPred _ _ := True

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- `Setup(k)` was logged. -/
def setupDone (k : Bytes) (tr : ExecTrace) : Prop := ∃ i, ActionAt tr i (LAction.user (Action.Setup k))

theorem setupDone_later {k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : setupDone k tr1.erase) :
    setupDone k tr2.erase := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, actionAt_later (Trace.erase.mono tr1 tr2 hle) hi⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Reader k kp => k.Publishable tr ∧ kp.Publishable tr ∧ setupDone k tr.erase
    | .Tag k x => k.Publishable tr ∧ x.Publishable tr ∧ setupDone k tr.erase
    | .Initiated r1 => r1.Publishable tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Reader k kp =>
      exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2.1,
        setupDone_later hle h.2.2⟩
    | Tag k x =>
      exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2.1,
        setupDone_later hle h.2.2⟩
    | Initiated r1 => exact Bytes.Publishable.mono_fast _ _ _ hle h
    | _ => trivial

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Tag k _ => setupDone k tr.erase
    | .Reader k _ => setupDone k tr.erase
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

theorem hh (x : Bytes) : h(x) = node "h" [x] := app_free sig_known rfl (by decide)

/-- A value with the label `pub` is publishable. -/
theorem pub_label {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun _ _ c => c⟩

/-- A sum of two publishable values is publishable. -/
theorem xor_pub {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    (xor(a, b)).Publishable tr :=
  app_publishable sig_known "xor" [a, b] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)

/-- A hash of a publishable value is publishable. -/
theorem h_pub {x : Bytes} {tr : ProofTrace} (hx : x.Publishable tr) : (h(x)).Publishable tr := by
  rw [hh]; exact hash_publishable hx.1 trivial trivial

/-! ## The rules keep the invariant -/

theorem Setup_ok : RuleInvF Setup (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ hfr _ _
    have h0 := hfr 0 (by decide)
    refine ⟨by simp [eventInv_mkInstance, Setup, ActInv.inv], fun tr' hle _ hlog => ⟨?_, by simp [Setup]⟩⟩
    obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
    have hset : setupDone (Setup.k fr) tr'.erase := ⟨j, hj _ (by simp [Setup])⟩
    have h0' := lift3 hle h0
    have hk : (Setup.k fr).Publishable tr' := pub_label h0'.1 h0'.2.1
    intro c hc
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨hk, hk, hset⟩
    · exact ⟨hk, hk, hset⟩⟩

theorem reader1_ok : RuleInvF reader1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ hfr _ _
    have h0 := hfr 0 (by decide)
    refine ⟨by simp [eventInv_mkInstance, reader1, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
    · intro c hc
      simp only [reader1, List.mem_singleton] at hc
      subst hc
      have h0' := lift3 hle h0
      exact pub_label h0'.1 h0'.2.1
    · intro o ho
      simp only [reader1, List.mem_singleton] at ho
      subst ho
      have h0' := lift3 hle h0
      exact pub_label h0'.1 h0'.2.1⟩

theorem tag1_ok : RuleInvF tag1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.In σ.r1)) (by simp [tag1])
    have h2 := hprems (Prem.linear (LFact.user (Fact.Tag σ.k σ.x))) (by simp [tag1])
    simp only [Prem.fact, stateInv_In] at h1
    simp only [Prem.fact, stateInv_user] at h2
    have h2 : σ.k.Publishable tr ∧ σ.x.Publishable tr ∧ setupDone σ.k tr.erase := h2
    refine ⟨?_, fun tr' hle _ _ => ⟨?_, ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [tag1, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · trivial
      · trivial
      · exact h2.2.2
    · intro c hc
      simp only [tag1, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h2.1, Bytes.Publishable.mono_fast _ _ _ hle h2.2.1,
          setupDone_later hle h2.2.2⟩
      · trivial
    · intro o ho
      simp only [tag1, List.mem_singleton] at ho
      subst ho
      exact h_pub (xor_pub (Bytes.Publishable.mono_fast _ _ _ hle h1) (Bytes.Publishable.mono_fast _ _ _ hle h2.2.1))⟩

theorem reader2_ok : RuleInvF reader2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ hfr _ hprems
    have h2 := hprems (Prem.linear (LFact.user (Fact.Reader σ.k σ.kp))) (by simp [reader2])
    simp only [Prem.fact, stateInv_user] at h2
    have h2 : σ.k.Publishable tr ∧ σ.kp.Publishable tr ∧ setupDone σ.k tr.erase := h2
    have h0 := hfr 0 (by decide)
    refine ⟨?_, fun tr' hle _ _ => ⟨?_, ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [reader2, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact h2.2.2
      · trivial
      · trivial
      · trivial
    · intro c hc
      simp only [reader2, List.mem_singleton] at hc
      subst hc
      have h0' := lift3 hle h0
      exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h2.1, pub_label h0'.1 h0'.2.1, setupDone_later hle h2.2.2⟩
    · intro o ho
      simp only [reader2, List.mem_singleton] at ho
      subst ho
      have h0' := lift3 hle h0
      exact xor_pub (pub_label h0'.1 h0'.2.1) (Bytes.Publishable.mono_fast _ _ _ hle h2.2.1)⟩

theorem tag2_ok : RuleInvF tag2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.In σ.newkey)) (by simp [tag2])
    have h2 := hprems (Prem.linear (LFact.user (Fact.Tag σ.k σ.x))) (by simp [tag2])
    simp only [Prem.fact, stateInv_In] at h1
    simp only [Prem.fact, stateInv_user] at h2
    have h2 : σ.k.Publishable tr ∧ σ.x.Publishable tr ∧ setupDone σ.k tr.erase := h2
    refine ⟨by simp [eventInv_mkInstance, tag2, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [tag2]⟩⟩
    intro c hc
    simp only [tag2, List.mem_singleton] at hc
    subst hc
    exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h2.1,
      xor_pub (Bytes.Publishable.mono_fast _ _ _ hle h1) (Bytes.Publishable.mono_fast _ _ _ hle h2.2.1),
      setupDone_later hle h2.2.2⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, Setup_ok⟩
  · exact ⟨_, reader1_ok⟩
  · exact ⟨_, tag1_ok⟩
  · exact ⟨_, reader2_ok⟩
  · exact ⟨_, tag2_ok⟩

/-! ## The lemmas -/

/-- **`tag_start`**, proven with Bob DyLean's methodology: the state that logs `Tag(k, x)` exists
    only after `Setup(k)`. -/
theorem tag_start_proof : tag_start := by
  intro tr h _ _ x y k hk
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨rk, -, -, i, hi⟩ := act_inv hinv hk
  rw [Trace.erase_prefix] at hi
  obtain ⟨hik, hi⟩ := actionAt_prefix hi
  exact ⟨i, hi, hik⟩

/-- **`reader_start`**, as `tag_start`. -/
theorem reader_start_proof : reader_start := by
  intro tr h _ _ x y k hk
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨rk, -, -, i, hi⟩ := act_inv hinv hk
  rw [Trace.erase_prefix] at hi
  obtain ⟨hik, hi⟩ := actionAt_prefix hi
  exact ⟨i, hi, hik⟩

end OTYT06
