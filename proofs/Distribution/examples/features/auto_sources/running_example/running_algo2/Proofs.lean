/-
  Beyond Tamarin (improvement item 20, D268): `password_secrecy` of
  `examples/features/auto-sources/running-example/running-algo2.spthy`, which Tamarin does not
  decide within the corpus's limits (`results/replay.tsv` status `tamarin-timeout`): the rule
  `Auth` forwards `Ch(x)` to `Ch(x)`, and without a sources lemma (the theory is an input of
  Tamarin's `--auto-sources` tests) the backward search follows that loop. Proven with Bob
  DyLean's methodology, without hypotheses (D70); listed in the historical `beyond.tsv` inventory (coverage counts
  the lemmas that Tamarin decides, D80).

  A password `pw` has the label `pwL pw`, corrupt once `Corrupt(pw)` is logged (a label that
  depends on the fresh value, `RuleInvU`). The invariant: a stored `Ch(x)` has `x` of label
  `pwL x`; `Pwd(x)` names such an `x`. `Auth` keeps it; `Corrupt` outputs `x` and logs
  `Corrupt(x)`, so `x` is publishable then. The attacker's `K(x)` makes `x` publishable, so
  `Corrupt(x)` is logged.
-/
import Distribution.examples.features.auto_sources.running_example.running_algo2.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.TraceInvU

open DY Tamarin
open Tamarin.Notation

namespace runningAlgo2

#tamarin_proof_traces

/-! ## Labels and predicates -/

/-- The label of the password `x`: corrupt once `Corrupt(x)` is logged. -/
def pwL (x : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.Corrupt x))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- `x` with the label of the password `x`. -/
def pwOk (x : Bytes) (tr : ProofTrace) : Prop := x.Invariant tr ∧ x.label tr = pwL x

theorem pwOk_later {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : pwOk x tr1) : pwOk x tr2 :=
  ⟨Bytes.Invariant.mono_fast _ _ _ hle h.1,
    by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ h.1)]; exact h.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ch x => pwOk x tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Ch x => exact pwOk_later hle h

/-- `Pwd(x)`: `x` has the label of the password `x`. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Pwd x => pwOk x tr
    | _ => True

#tamarin_proof_invariant

/-! ## The rules keep the invariant -/

theorem sendPwd_ok : RuleInvU SendPwd (fun _ _ => (fun v => pwL v, fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  have h0 := hfr 0 (by decide)
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [SendPwd]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [SendPwd, List.mem_singleton] at ha
    subst ha
    exact ⟨h0.1, h0.2.1⟩
  · intro c hc
    simp only [SendPwd, List.mem_singleton] at hc
    subst hc
    exact pwOk_later hle ⟨h0.1, h0.2.1⟩⟩

theorem auth_ok : RuleInv Auth (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Ch σ.x))) (by simp [Auth])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : pwOk σ.x tr := h1
  refine ⟨by simp [eventInv_mkInstance, Auth, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [Auth]⟩⟩
  intro c hc
  simp only [Auth, List.mem_singleton] at hc
  subst hc
  exact pwOk_later hle h1⟩

theorem corrupt_ok : RuleInv Corrupt (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Ch σ.x))) (by simp [Corrupt])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : pwOk σ.x tr := h1
  refine ⟨by simp [eventInv_mkInstance, Corrupt, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [Corrupt], ?_⟩⟩
  intro m hm
  simp only [Corrupt, List.mem_singleton] at hm
  subst hm
  obtain ⟨hi, hl⟩ := pwOk_later hle h1
  refine ⟨hi, ?_⟩
  rw [hl]
  obtain ⟨i, hia⟩ := actionAt_of_logged hlog (a := Action.Corrupt σ.x) (by simp [Corrupt])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hia⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvU r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl
  · exact ⟨_, sendPwd_ok⟩
  · exact ⟨_, auth_ok.toU⟩
  · exact ⟨_, corrupt_ok.toU⟩

/-! ## The lemma -/

/-- **`password_secrecy`**: `K(x)` makes the password `x` publishable, so its label is corrupt:
    `Corrupt(x)` is logged. -/
theorem password_secrecy_proof : password_secrecy := by
  intro tr h _ _ ⟨i, x, hi, ⟨j, hj⟩, hnc⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev : pwOk x (trP.prefix i) := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  obtain ⟨rk, hrk, hmk⟩ := hj
  have hkp : x.Publishable (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rk j trP hinv hrk _ hmk
  have e1 := Bytes.label.mono x _ _ (Trace.prefix_le trP i) (Bytes.wellFormed_of_invariant x _ hev.1)
  have e2 := Bytes.label.mono x _ _ (Trace.prefix_le trP j) (Bytes.wellFormed_of_invariant x _ hkp.1)
  have hflow := hkp.2
  rw [e2, ← e1, hev.2] at hflow
  exact hnc (hflow trP.erase (Trace.erase.mono _ _ (Trace.prefix_le trP j)) (Label.isCorrupt_pub _))

end runningAlgo2
