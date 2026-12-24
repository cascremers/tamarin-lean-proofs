/-
  Design document §16, step 4 (D51 batch): the lemma `nonce_secret` of
  `manual/code/FirstTimeUser.spthy`, proven with Bob DyLean's methodology.

  A setup gives `I` a key `k` and a message `m`, and `R` the key `k`; `I` sends
  `senc(m, k)` and `R` receives a message encrypted under `k`. Nothing is revealed, so `k`
  and `m` are secret. The encryption predicate of `k`'s usage: the message is secret. A
  received encryption under the secret `k` is therefore honest (design document §16:
  otherwise the attacker would have needed `k`), so `R`'s message is secret.
-/
import Distribution.manual.code.FirstTimeUser.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace FirstTimeUser

#tamarin_proof_traces

/-! ## Labels, usages and predicates -/

def kUsage : Usage := { type := "FirstTimeUserKey", tag := "", data := none }

instance preds : AppPreds where
  encPred u m tr := u = kUsage ∧ m.WellFormed tr ∧ m.label tr = Label.secret
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle ⟨hu, hwf, hl⟩
    exact ⟨hu, Bytes.WellFormed.mono m tr1 tr2 hle hwf, by rw [← Bytes.label.mono m tr1 tr2 hle hwf]; exact hl⟩
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- `AgSt(X, v)`: `v` is `<k, m>` with a secret key and a secret message, or a secret key. -/
instance factInv : FactInv Fact where
  inv f tr := match f with
    | .AgSt _ v => v.Invariant tr ∧
      ((∃ k m, v = node "pair" [k, m] ∧ k.label tr = Label.secret ∧ k.HasUsage kUsage tr ∧
          m.Invariant tr ∧ m.label tr = Label.secret) ∨
        (v.label tr = Label.secret ∧ v.HasUsage kUsage tr))
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | AgSt X v =>
      obtain ⟨hvi, hv⟩ := h
      refine ⟨Bytes.Invariant.mono_fast v tr1 tr2 hle hvi, ?_⟩
      rcases hv with ⟨k, m, rfl, hkl, hku, hmi, hml⟩ | hv
      · have hargs := ((node_Invariant _ _ _).1 hvi).1
        obtain ⟨-, hkl', hku'⟩ := lift3 hle ⟨hargs k (by simp), hkl, hku⟩
        have hml' : m.label tr2 = Label.secret := by
          rw [← Bytes.label.mono m tr1 tr2 hle (Bytes.wellFormed_of_invariant m tr1 hmi)]; exact hml
        exact .inl ⟨k, m, rfl, hkl', hku', Bytes.Invariant.mono_fast m tr1 tr2 hle hmi, hml'⟩
      · obtain ⟨-, hl, hu⟩ := lift3 hle ⟨hvi, hv⟩
        exact .inr ⟨hl, hu⟩

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Secret m => m.Invariant tr ∧ m.label tr = Label.secret
    | _ => True

#tamarin_proof_invariant

/-! ## The rules keep the invariant -/

theorem secret_not_pub {tr : ExecTrace} (h : Label.CanFlow Label.secret Label.pub tr) : False :=
  Label.not_isCorrupt_secret tr (corrupt_of_canFlow h)

def setupLabels (_ : setup.Vars) (i : Nat) : (Bytes → Label) × Usage :=
  if i = 0 then (fun _ => Label.secret, kUsage) else (fun _ => Label.secret, Usage.nothing)

theorem setup_ok : RuleInv setup setupLabels := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, setup], ?_⟩
  intro tr' hle _ _
  have hk := lift3 hle (hfr 0 (by decide))
  simp only [setupLabels, ↓reduceIte] at hk
  have hm := lift3 hle (hfr 1 (by decide))
  simp only [setupLabels, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hm
  refine ⟨?_, by simp [setup]⟩
  intro c hc
  simp only [setup, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · rw [pair_node sig_known rfl]
    have hargs : ∀ a ∈ [fr[0], fr[1]], a.Invariant tr' := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hk.1, hm.1⟩
    exact ⟨(node_Invariant _ _ _).2 ⟨hargs, trivial⟩, .inl ⟨_, _, rfl, hk.2.1, hk.2.2, hm.1, hm.2.1⟩⟩
  · exact ⟨hk.1, .inr ⟨hk.2.1, hk.2.2⟩⟩⟩

theorem i1_ok : RuleInv I_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, I_1, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have hp := hprems (Prem.linear (LFact.user (Fact.AgSt σ.I ⟪σ.k, σ.m⟫))) (by simp [I_1])
  simp only [Prem.fact, stateInv_user] at hp
  rw [pair_node sig_known rfl] at hp
  obtain ⟨hvi, hv⟩ := hp
  have hargs := ((node_Invariant _ _ _).1 hvi).1
  obtain ⟨hkl, hku, hml⟩ : σ.k.label tr = Label.secret ∧ σ.k.HasUsage kUsage tr ∧
      σ.m.label tr = Label.secret := by
    rcases hv with ⟨k, m, he, hkl, hku, -, hml⟩ | ⟨hl, hu⟩
    · obtain ⟨-, he⟩ := node_inj he
      simp only [List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hkl, hku, hml⟩
    · exfalso
      rcases hu with hu | hu
      · rw [node_usage] at hu; simp [kUsage, Usage.nothing] at hu
      · rw [hl] at hu; exact secret_not_pub hu
  refine ⟨by simp [I_1], ?_⟩
  intro o ho
  simp only [I_1, List.mem_singleton] at ho
  subst ho
  rw [app_free sig_known rfl (by decide)]
  obtain ⟨hki', hkl', hku'⟩ := lift3 hle ⟨hargs σ.k (by simp), hkl, hku⟩
  have hmi := hargs σ.m (by simp)
  have hmi' := Bytes.Invariant.mono_fast _ tr tr' hle hmi
  have hml' : σ.m.label tr' = Label.secret := by
    rw [← Bytes.label.mono _ tr tr' hle (Bytes.wellFormed_of_invariant _ _ hmi)]; exact hml
  refine senc_publishable hmi' hki' (.inl ⟨by rw [hml', hkl']; exact Label.canFlow_refl _ _, ?_⟩)
  rcases hku' with hu | hu
  · rw [hu]; exact ⟨rfl, Bytes.wellFormed_of_invariant _ _ hmi', hml'⟩
  · exact (secret_not_pub (by rw [← hkl']; exact hu)).elim⟩

theorem r1_ok : RuleInv R_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt σ.R σ.k))) (by simp [R_1])
  simp only [Prem.fact, stateInv_user] at h1
  have h2 := hprems (Prem.linear (LFact.In senc(σ.m, σ.k))) (by simp [R_1])
  simp only [Prem.fact, stateInv_In] at h2
  rw [app_free sig_known rfl (by decide)] at h2
  obtain ⟨hmi, he⟩ := senc_inv h2
  have hkn : ¬ (σ.k.label tr).CanFlow Label.pub tr.erase := by
    obtain ⟨-, hv⟩ := h1
    rcases hv with ⟨k, m, hkm, hkl, -, -, -⟩ | ⟨hl, -⟩
    · intro hf
      rw [hkm, node_label, labelRule_pair, hkl] at hf
      have := corrupt_of_canFlow hf
      simp only [Label.isCorrupt_meet] at this
      exact Label.not_isCorrupt_secret _ this.1
    · rw [hl]; exact secret_not_pub
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [R_1], by simp [R_1]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [R_1, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · trivial
  · refine ⟨hmi, ?_⟩
    rcases he with ⟨-, -, -, hl⟩ | ⟨-, hkp⟩
    · exact hl
    · exact (hkn hkp.2).elim⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl
  · exact ⟨_, setup_ok⟩
  · exact ⟨_, i1_ok⟩
  · exact ⟨_, r1_ok⟩

/-! ## The lemma -/

/-- **`nonce_secret`**, proven with Bob DyLean's methodology: a `Secret(m)` has a secret
    label, and `K(m)` would make it publishable. -/
theorem nonce_secret_proof : nonce_secret := by
  intro tr h _ _ m i j ⟨hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  change _ ∧ _ at hev
  obtain ⟨hmi, hml⟩ := hev
  obtain ⟨rj, hrj, hmj⟩ := hj
  have hkp : m.Publishable (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
  have e1 := Bytes.label.mono m _ _ (Trace.prefix_le trP i) (Bytes.wellFormed_of_invariant m _ hmi)
  have e2 := Bytes.label.mono m _ _ (Trace.prefix_le trP j) (Bytes.wellFormed_of_invariant m _ hkp.1)
  have hflow := hkp.2
  rw [e2, ← e1, hml] at hflow
  exact secret_not_pub hflow

end FirstTimeUser
