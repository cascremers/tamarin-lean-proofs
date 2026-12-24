/-
  Design document §14 item 31 (D99): `secret` of `examples/sapic/fast/basic/channels4.spthy`, on
  Tamarin's translation of the process `new c; ((new a; event Secret(a); out(c, a)) ||
  (in(c, x); event Received(x)))`, with Bob DyLean's methodology; built separately, as its theory
  is also named `ChannelsTestOne` (as `channels1`).

  Tamarin sees that the channel `c` is never sent, so the translation has only the private
  communication (`Message`/`Ack` facts) and sends nothing. `a` has the label `secret` (its fresh
  value's; `State_1111` records it), so `K(a)` is never logged.
-/
import Distribution.examples.sapic.fast.basic.channels4.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace ChannelsTestOne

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
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | State_1111 a _ =>
      exact ⟨Bytes.Invariant.mono_fast a tr1 tr2 hle h.1,
        by rw [← Bytes.label.mono a tr1 tr2 hle (Bytes.wellFormed_of_invariant a tr1 h.1)]; exact h.2⟩
    | _ => trivial

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Secret a => a.Invariant tr ∧ a.label tr = Label.secret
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

theorem secret_ok : RuleInv eventSecreta_0_1111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.State_1111 σ.«a.1» σ.«c.1»))) (by simp [eventSecreta_0_1111])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨?_, fun tr' _ _ _ => ⟨by simp [eventSecreta_0_1111, FactInv.inv], by simp [eventSecreta_0_1111]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [eventSecreta_0_1111, List.mem_singleton] at ha
  subst ha
  exact h⟩

attribute [local simp] Init newc_0_ p_0_1 P_0_11 newa_0_111 eventSecreta_0_1111 outca_0_11111 outca_1_11111 p_0_111111 Q_0_12 incx_0_121 incx_1_121 eventReceivedx_0_1211 p_0_12111

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inr.inr.inr.inl => exact ⟨_, newa_ok⟩
  case inr.inr.inr.inr.inr.inl => exact ⟨_, secret_ok⟩
  all_goals exact ⟨_, triv_ok _ (fun _ _ => rfl) (by simp [ActInv.inv]) (by simp [FactInv.inv])⟩

theorem secret_proof : secret := by
  intro tr h _ _ x i hi ⟨j, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  obtain ⟨hxi, hxl⟩ : _ ∧ _ := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  exact not_K_of_secret hinv hxi hxl hj

end ChannelsTestOne
