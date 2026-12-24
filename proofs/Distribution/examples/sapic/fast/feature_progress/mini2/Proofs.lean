/-
  Design document §14 item 31 (D99): `A_impossible` of
  `examples/sapic/fast/feature-progress/mini2.spthy`, on Tamarin's translation of the process
  `new k; ((in('r', sign(m, =k)); event A()) + (in('r', m); out('c', m); event B()))`, with Bob
  DyLean's methodology.

  The key `k` is secret (its fresh value has the label `secret`; `State_1` records it), and nothing
  is ever signed: the signature predicate is false. A publishable `sign(m, k)` would need the
  signature predicate or a publishable `k`, so the input step `inrsignmk_0_11` never runs; its state
  `State_111` has the invariant `False`, and so has `A`, which `eventA_0_111` logs after it. The
  other branch only forwards a received message (`State_121` records that it is publishable).
-/
import Distribution.examples.sapic.fast.feature_progress.mini2.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace mini2

#tamarin_proof_traces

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

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .State_1 _ k => k.Invariant tr ∧ k.label tr = Label.secret
    | .State_111 .. => False
    | .State_121 _ _ _ m => m.Publishable tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | State_1 _ k =>
      exact ⟨Bytes.Invariant.mono_fast k tr1 tr2 hle h.1,
        by rw [← Bytes.label.mono k tr1 tr2 hle (Bytes.wellFormed_of_invariant k tr1 h.1)]; exact h.2⟩
    | State_111 => exact h
    | State_121 _ _ _ m => exact Bytes.Publishable.mono_fast m tr1 tr2 hle h
    | _ => trivial

instance actInv : ActInv Action where
  inv a _ _ := match a with
    | .A => False
    | _ => True

#tamarin_proof_invariant

#tamarin_rule_kit

/-- A rule without outputs, whose actions and conclusions have trivial invariants. -/
theorem triv_ok (r : Rule Fact Action) (hout : ∀ σ fr, r.outs σ fr = [])
    (hact : ∀ σ fr, ∀ a ∈ r.actions σ fr, ∀ as tr, ActInv.inv a as tr)
    (hconc : ∀ σ fr, ∀ c ∈ r.concs σ fr, ∀ tr, FactInv.inv c tr) :
    RuleInv r (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  refine ⟨?_, fun tr' _ _ _ => ⟨fun c hc => hconc σ fr c hc tr', by simp [hout]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  exact hact σ fr a ha _ _⟩

theorem newk_ok : RuleInv newk_0_ (fun _ _ => (fun _ => Label.secret, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, newk_0_, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newk_0_]⟩⟩
  intro c hc
  simp only [newk_0_, List.mem_singleton] at hc
  subst hc
  obtain ⟨hi, hl, -⟩ := lift3 hle (hfr 0 (by decide))
  exact ⟨hi, hl⟩⟩

/-- **`sign(m, k)` is not received**: it would be publishable, with a secret `k`. -/
theorem insign_ok : RuleInv inrsignmk_0_11 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.State_1 σ.prog_ σ.«k.1»))) (by simp [inrsignmk_0_11])
  have h2 := hprems (Prem.linear (LFact.In (app sig "sign" [σ.«m.1», σ.«k.1»])))
    (by simp [inrsignmk_0_11])
  simp only [Prem.fact, stateInv_user, stateInv_In, Sym.sign] at h1 h2
  rcases sign_inv h2 with hs | hk
  · exact hs.elim
  · exact (secret_not_pub (by rw [← h1.2]; exact hk.2)).elim⟩

theorem inrm_ok : RuleInv inrm_0_12 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.In σ.«m.2»)) (by simp [inrm_0_12])
  simp only [Prem.fact, stateInv_In] at h
  refine ⟨by simp [eventInv_mkInstance, inrm_0_12, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [inrm_0_12]⟩⟩
  intro c hc
  simp only [inrm_0_12, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ tr tr' hle h⟩

theorem outcm_ok : RuleInv outcm_0_121 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.State_121 σ.prog_ σ.prog_121 σ.«k.1» σ.«m.2»)))
    (by simp [outcm_0_121])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, outcm_0_121, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [outcm_0_121, List.mem_singleton] at hc
    subst hc
    trivial
  · intro m hm
    simp only [outcm_0_121, List.mem_singleton] at hm
    subst hm
    exact Bytes.Publishable.mono_fast _ tr tr' hle h⟩

theorem eventA_ok : RuleInv eventA_0_111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.State_111 σ.prog_ σ.prog_111 σ.«k.1» σ.«m.1»)))
    (by simp [eventA_0_111])
  exact h.elim⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, triv_ok _ (fun _ _ => rfl) (by simp [MessageIDRule, ActInv.inv]) (by simp [MessageIDRule, FactInv.inv])⟩
  · exact ⟨_, triv_ok _ (fun _ _ => rfl) (by simp [Init, ActInv.inv]) (by simp [Init, FactInv.inv])⟩
  · exact ⟨_, newk_ok⟩
  · exact ⟨_, insign_ok⟩
  · exact ⟨_, eventA_ok⟩
  · exact ⟨_, inrm_ok⟩
  · exact ⟨_, outcm_ok⟩
  · exact ⟨_, triv_ok _ (fun _ _ => rfl) (by simp [eventB_0_1211, ActInv.inv]) (by simp [eventB_0_1211])⟩

theorem A_impossible_proof : A_impossible := by
  intro tr h _ _ ⟨t, ht⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := ht
  exact Trace.eventInv_of_eventLoggedAt ri t trP hinv hri _ hmem

end mini2
