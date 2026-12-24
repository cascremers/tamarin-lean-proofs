/-
  Design document §14 item 31 (D99): `no_acceptP` of `examples/sapic/fast/basic/match_new.spthy`, on
  Tamarin's translation of the processes `P = in(c); new a; let t = <a, 'test'> in
  in(<=t, 'toto'>); event AcceptP()` and `Q` (the same with the received `c` for `a`), with Bob
  DyLean's methodology.

  `a` is secret (its fresh value has the label `secret`; `State_1111` records it) and nothing is
  ever sent. A publishable `<<a, 'test'>, 'toto'>` would have a publishable `a` (pairs are generic
  nodes, whose label is the meet of their arguments'), so the input step `inatesttoto_0_1111`
  never runs; its state `State_11111` has the invariant `False`, and so has `AcceptP`.
-/
import Distribution.examples.sapic.fast.basic.match_new.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF
open Tamarin.Notation

namespace Test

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
    | .State_1111 a _ => a.Invariant tr ∧ a.label tr = Label.secret
    | .State_11111 .. => False
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | State_1111 a _ =>
      exact ⟨Bytes.Invariant.mono_fast a tr1 tr2 hle h.1,
        by rw [← Bytes.label.mono a tr1 tr2 hle (Bytes.wellFormed_of_invariant a tr1 h.1)]; exact h.2⟩
    | State_11111 => exact h
    | _ => trivial

instance actInv : ActInv Action where
  inv a _ _ := match a with
    | .AcceptP => False
    | _ => True

#tamarin_proof_invariant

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

theorem newa_ok : RuleInv newa_0_111 (fun _ _ => (fun _ => Label.secret, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, newa_0_111, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newa_0_111]⟩⟩
  intro c hc
  simp only [newa_0_111, List.mem_singleton] at hc
  subst hc
  obtain ⟨hi, hl, -⟩ := lift3 hle (hfr 0 (by decide))
  exact ⟨hi, hl⟩⟩

/-- **`<<a, 'test'>, 'toto'>` is not received**: it would be publishable, with a secret `a`. -/
theorem in_ok : RuleInv inatesttoto_0_1111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.State_1111 σ.«a.1» σ.«c.1»))) (by simp [inatesttoto_0_1111])
  have h2 := hprems (Prem.linear (LFact.In ⟪⟪σ.«a.1», pub "test"⟫, pub "toto"⟫)) (by simp [inatesttoto_0_1111])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2
  rw [pair_node sig_known rfl, pair_node sig_known rfl] at h2
  have h3 := node_args_publishable (by decide) (by rfl) (by decide) h2 (node "pair" [σ.«a.1», pub "test"]) (by simp)
  have h4 := node_args_publishable (by decide) (by rfl) (by decide) h3 σ.«a.1» (by simp)
  exact (secret_not_pub (by rw [← h1.2]; exact h4.2)).elim⟩

theorem accept_ok : RuleInv eventAcceptP_0_11111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  exact (hprems (Prem.linear (LFact.user (Fact.State_11111 σ.«a.1» σ.«c.1»))) (by simp [eventAcceptP_0_11111])).elim⟩

attribute [local simp] Init p_0_ P_0_1 inc_0_11 newa_0_111 inatesttoto_0_1111 eventAcceptP_0_11111 p_0_111111 Q_0_2 inc_0_21 inctesttoto_0_211 eventAcceptQ_0_2111 p_0_21111

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inr.inr.inr.inl => exact ⟨_, newa_ok⟩
  case inr.inr.inr.inr.inr.inl => exact ⟨_, in_ok⟩
  case inr.inr.inr.inr.inr.inr.inl => exact ⟨_, accept_ok⟩
  all_goals exact ⟨_, triv_ok _ (fun _ _ => rfl) (by simp [ActInv.inv]) (by simp [FactInv.inv])⟩

theorem no_acceptP_proof : no_acceptP := by
  intro tr h _ _ ⟨t, ht⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := ht
  exact Trace.eventInv_of_eventLoggedAt ri t trP hinv hri _ hmem

end Test
