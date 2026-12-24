/-
  Design document §16 (D70): `chain_keys_unique` of `examples/loops/TESLA_Scheme2_lossless.spthy`,
  without hypotheses.

  `Gen_Start` stores `Gen(~seed)` for a fresh seed; `Gen_Step` consumes `Gen(chain)`, logs
  `ChainKey(f(chain))` and stores `Gen(f(chain))`. Stored `Gen` facts with the same value are the same
  fact (induction on positions: a fresh value is not `f(…)`, `f` is free, and facts are linear), so
  two `ChainKey(k)` steps consume the same fact and are the same step.
-/
import Distribution.examples.loops.TESLA_Scheme2_lossless.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace TESLA_Scheme2_lossless

#tamarin_disjointness

theorem f_node (x : Bytes) : f(x) = node "f" [x] := TamarinDyLean.app_of_freeSym sig (by decide) _

theorem f_inj {x y : Bytes} (h : f(x) = f(y)) : x = y := by
  rw [f_node, f_node] at h; simpa using (node_inj h).2

theorem fresh_ne_f (n : Nat) (x : Bytes) : freshValue n ≠ f(x) := by
  intro h
  have := isFresh_freshValue n
  rw [h, f_node] at this
  simp [isFresh, bytes_disjoint.rnd_node] at this

section

variable {es : List (Entry Fact Action)}

theorem step_of (hes : ReachableE rules es) {j : Nat} {a : Action}
    (hj : ActionAt (build es) j (LAction.user a)) :
    ∃ pre r σ hs, StepAt rules es pre r σ hs ∧ j = pre.length + r.nFresh ∧
      a ∈ r.actions σ (freshVec pre.length r.nFresh) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, hj, -, hact⟩ := user_action_origin hes hri hmem
  exact ⟨pre, r, σ, hs, hstep, hj, hact⟩

/-- A `Gen_Step` step's state: the stored `Gen` fact it consumes. -/
theorem gen_prem {pre : List (Entry Fact Action)} {σ : Gen_Step.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre Gen_Step σ hs) :
    ∃ u, es[u]? = some (.st (.user (Fact.Gen σ.chain))) ∧
      (Gen_Step.instAt σ hs pre.length).linear[0]? = some u ∧ u < pre.length := by
  have hln : hs.length = 1 := by have := hstep.checks.1; simpa [Gen_Step] using this
  match hs, hln with
  | [u], _ =>
    obtain ⟨hlt, hf⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [Gen_Step]))
    simp only [Gen_Step, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hf hlt
    exact ⟨u, hf, by simp [Rule.instAt, mkInstance, Gen_Step, Prem.isLinear], hlt⟩

/-- A stored `Gen` fact: from `Gen_Start` (a fresh value) or from `Gen_Step` (`f` of the consumed one). -/
theorem gen_origin (hes : ReachableE rules es) {t : Nat} {c : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Gen c)))) :
    (∃ (pre : List (Entry Fact Action)) (σ : Gen_Start.Vars) (hs : List Nat),
      StepAt rules es pre Gen_Start σ hs ∧ c = freshValue pre.length ∧ t = pre.length + 2) ∨
    (∃ (pre : List (Entry Fact Action)) (σ : Gen_Step.Vars) (hs : List Nat),
      StepAt rules es pre Gen_Step σ hs ∧ c = f(σ.chain) ∧ t = pre.length + 1) := by
  obtain ⟨pre, r, σ, hs, c', hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Generate_Keypair, Reveal_Ltk, Gen_Start, Gen_Step, Gen_Stop, Sender0, Receiver0a,
    Receiver0b, Sender1, SenderN, Receiver1, ReceiverN] at hm; done)
  · simp only [Gen_Start, List.length_cons, List.length_nil] at hc hf
    match c', hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Gen.injEq] at hf
      refine .inl ⟨pre, σ, hs, hstep, ?_, by simp [Gen_Start]⟩
      (rw [← hf]; try dsimp only [Gen_Start.seed]; rw [freshVec_get pre.length 1 0 (by decide)])
      simp
  · simp only [Gen_Step, List.length_cons, List.length_nil] at hc hf
    match c', hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Gen.injEq] at hf
      exact .inr ⟨pre, σ, hs, hstep, hf.symm, by simp [Gen_Step]⟩
    | 1, _ => simp at hf

/-- **Stored `Gen` facts with the same value are the same fact.** -/
theorem gen_unique (hes : ReachableE rules es) (hl : LinearE es) : ∀ t : Nat, ∀ {t' : Nat} {c : Bytes},
    es[t]? = some (.st (.user (Fact.Gen c))) → es[t']? = some (.st (.user (Fact.Gen c))) → t = t' := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro t' c ht ht'
  rcases gen_origin hes ht with ⟨p, σ, hs, hst, hc, rfl⟩ | ⟨p, σ, hs, hst, hc, rfl⟩ <;>
    rcases gen_origin hes ht' with ⟨p', σ', hs', hst', hc', rfl⟩ | ⟨p', σ', hs', hst', hc', rfl⟩
  · have := (freshValue_inj₂ (hc.symm.trans hc')).1
    omega
  · exact absurd (hc.symm.trans hc') (fresh_ne_f _ _)
  · exact absurd (hc'.symm.trans hc) (fresh_ne_f _ _)
  · have hch := f_inj (hc.symm.trans hc')
    obtain ⟨u, hu, hlu, hult⟩ := gen_prem hst
    obtain ⟨u', hu', hlu', -⟩ := gen_prem hst'
    have huu : u = u' := ih u (by omega) hu (by rw [hch]; exact hu')
    subst huu
    have := (hl _ _ 0 0 _ _ _ hst.event hst'.event hlu hlu').1
    simp only [Gen_Step] at this
    omega

end

theorem chain_keys_unique_proof : chain_keys_unique := by
  rintro tr h hlin - k i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨pi, ri, σi, hsi, hsti, rfl, hmi⟩ := step_of hes hi
  rcases mem_rules hsti.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Generate_Keypair, Reveal_Ltk, Gen_Start, Gen_Step, Gen_Stop, Sender0, Receiver0a,
    Receiver0b, Sender1, SenderN, Receiver1, ReceiverN] at hmi; done)
  simp only [Gen_Step, List.mem_singleton, Action.ChainKey.injEq] at hmi
  obtain ⟨pj, rj, σj, hsj, hstj, rfl, hmj⟩ := step_of hes hj
  rcases mem_rules hstj.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Generate_Keypair, Reveal_Ltk, Gen_Start, Gen_Step, Gen_Stop, Sender0, Receiver0a,
    Receiver0b, Sender1, SenderN, Receiver1, ReceiverN] at hmj; done)
  simp only [Gen_Step, List.mem_singleton, Action.ChainKey.injEq] at hmj
  obtain ⟨ui, hui, hlui, -⟩ := gen_prem hsti
  obtain ⟨uj, huj, hluj, -⟩ := gen_prem hstj
  have hc : σi.chain = σj.chain := f_inj (hmi.symm.trans hmj)
  have huu : ui = uj := gen_unique hes hl ui hui (by rw [hc]; exact huj)
  subst huu
  have := (hl _ _ 0 0 _ _ _ hsti.event hstj.event hlui hluj).1
  exact this

end TESLA_Scheme2_lossless
