/-
  Design document §14 item 31 (D99): `secret`, `auth` and `auth2` of
  `examples/sapic/fast/feature-secret-channel/secret-channel.spthy`, on Tamarin's translation of the
  process `new skP1; new skP2; new c1; new c2; (event Secret(skP1); out(c1, skP1); out(c2, skP2) |
  in(sign('test', =skP1)); event Accept(skP1) | in(sign('test', =skP2)); event Accept2(skP2) |
  in(c1, x); event Received(x); out(sign('test', x)) | in(c2, x); event Received2(x);
  out(sign('test', x)))`, with Bob DyLean's methodology; built separately, as its theory is also
  named `ChannelsTestOne` (as `channels1` and `channels4`).

  The channels `c1`, `c2` are never sent, so the translation has only the private communication
  (`Message`/`Ack`). The keys `skP1`, `skP2` are secret, with the usages `K1`, `K2`; the channels
  are secret, with the usages `C1(skP1)`, `C2(skP2)`, which name the key that the process sends on
  them, so that a `Message(c, x)` has `x = skP1` on `c1` and `x = skP2` on `c2`. A key signs only
  after its `Received` (resp. `Received2`) event: the signature predicate (`signPredK`, which sees
  the key). So the receiver of `c1` signs with `skP1` after `Received(skP1)`, and a received
  `sign('test', skP1)` has its predicate, as `skP1` is secret: `Accept(skP1)` comes after
  `Received(skP1)`.
-/
import Distribution.examples.sapic.fast.feature_secret_channel.secret_channel.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace ChannelsTestOne

#tamarin_proof_traces

/-! ## Usages, labels and predicates -/

def K1 : Usage := { type := "SecretChannelK1", tag := "", data := none }
def K2 : Usage := { type := "SecretChannelK2", tag := "", data := none }
def C1 (k : Bytes) : Usage := { type := "SecretChannelC1", tag := "", data := some k }
def C2 (k : Bytes) : Usage := { type := "SecretChannelC2", tag := "", data := some k }

/-- `Received(k)` was logged. -/
def rcv1 (k : Bytes) (tr : ExecTrace) : Prop := ∃ i, ActionAt tr i (LAction.user (Action.Received k))
/-- `Received2(k)` was logged. -/
def rcv2 (k : Bytes) (tr : ExecTrace) : Prop := ∃ i, ActionAt tr i (LAction.user (Action.Received2 k))

theorem rcv1_later {k : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : rcv1 k tr1) : rcv1 k tr2 :=
  let ⟨i, hi⟩ := h; ⟨i, actionAt_later hle hi⟩
theorem rcv2_later {k : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : rcv2 k tr1) : rcv2 k tr2 :=
  let ⟨i, hi⟩ := h; ⟨i, actionAt_later hle hi⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  signPredK k u _ tr := (u = K1 → rcv1 k tr.erase) ∧ (u = K2 → rcv2 k tr.erase)
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  signPredK_later := .inr (by
    intro _ _ _ k u m tr1 tr2 _ _ hle h
    exact ⟨fun hu => rcv1_later (Trace.erase.mono _ _ hle) (h.1 hu),
      fun hu => rcv2_later (Trace.erase.mono _ _ hle) (h.2 hu)⟩)

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A secret value with usage `u`. -/
def kOk (k : Bytes) (u : Usage) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage u tr

/-- The values of the session: keys and channels. -/
def sess (c1 c2 k1 k2 : Bytes) (tr : ProofTrace) : Prop :=
  kOk k1 K1 tr ∧ kOk k2 K2 tr ∧ kOk c1 (C1 k1) tr ∧ kOk c2 (C2 k2) tr

theorem kOk_later {k : Bytes} {u : Usage} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : kOk k u tr1) :
    kOk k u tr2 := lift3 hle h

theorem sess_later {c1 c2 k1 k2 : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : sess c1 c2 k1 k2 tr1) :
    sess c1 c2 k1 k2 tr2 :=
  ⟨kOk_later hle h.1, kOk_later hle h.2.1, kOk_later hle h.2.2.1, kOk_later hle h.2.2.2⟩

/-- A secret value has exactly its usage. -/
theorem usage_of {k : Bytes} {u : Usage} {tr : ProofTrace} (h : kOk k u tr) : k.usage tr = u := by
  rcases h.2.2 with hu | hu
  · exact hu
  · exact (secret_not_pub (by rw [← h.2.1]; exact hu)).elim

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .State_1 k1 => kOk k1 K1 tr
    | .State_11 k1 k2 => kOk k1 K1 tr ∧ kOk k2 K2 tr
    | .State_111 c1 k1 k2 => kOk k1 K1 tr ∧ kOk k2 K2 tr ∧ kOk c1 (C1 k1) tr
    | .State_1111 c1 c2 k1 k2 | .State_11111 c1 c2 k1 k2 | .State_11112 c1 c2 k1 k2
    | .State_111111 c1 c2 k1 k2 | .State_111112 c1 c2 k1 k2 | .State_1111111 c1 c2 k1 k2
    | .State_1111112 c1 c2 k1 k2 | .State_11111111 c1 c2 k1 k2 | .State_11111112 c1 c2 k1 k2
    | .State_111111111 c1 c2 k1 k2 | .Semistate_1111111111 c1 c2 k1 k2 | .State_1111111111 c1 c2 k1 k2
    | .Semistate_11111111111 c1 c2 k1 k2 | .State_11111111111 c1 c2 k1 k2 => sess c1 c2 k1 k2 tr
    | .State_111111121 c1 c2 k1 k2 => sess c1 c2 k1 k2 tr ∧ rcv1 k1 tr.erase
    | .State_11111121 c1 c2 k1 k2 => sess c1 c2 k1 k2 tr ∧ rcv2 k2 tr.erase
    | .Message c x => c.Invariant tr ∧ (c.usage tr = C1 x ∨ c.usage tr = C2 x)
    | .Let_1111121 x c1 c2 k1 k2 | .State_1111121 c1 c2 k1 k2 x => sess c1 c2 k1 k2 tr ∧ x = k1
    | .State_11111211 c1 c2 k1 k2 x => sess c1 c2 k1 k2 tr ∧ x = k1 ∧ rcv1 x tr.erase
    | .Let_111121 x c1 c2 k1 k2 | .State_111121 c1 c2 k1 k2 x => sess c1 c2 k1 k2 tr ∧ x = k2
    | .State_1111211 c1 c2 k1 k2 x => sess c1 c2 k1 k2 tr ∧ x = k2 ∧ rcv2 x tr.erase
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono _ _ hle
    cases f with
    | State_1 k1 => exact kOk_later hle h
    | State_11 k1 k2 => exact ⟨kOk_later hle h.1, kOk_later hle h.2⟩
    | State_111 c1 k1 k2 => exact ⟨kOk_later hle h.1, kOk_later hle h.2.1, kOk_later hle h.2.2⟩
    | State_1111 | State_11111 | State_11112 | State_111111 | State_111112 | State_1111111
    | State_1111112 | State_11111111 | State_11111112 | State_111111111 | Semistate_1111111111
    | State_1111111111 | Semistate_11111111111 | State_11111111111 => exact sess_later hle h
    | State_111111121 => exact ⟨sess_later hle h.1, rcv1_later he h.2⟩
    | State_11111121 => exact ⟨sess_later hle h.1, rcv2_later he h.2⟩
    | Message c x =>
      exact ⟨Bytes.Invariant.mono_fast c tr1 tr2 hle h.1,
        by rw [← Bytes.usage.mono c tr1 tr2 hle (Bytes.wellFormed_of_invariant c tr1 h.1)]; exact h.2⟩
    | Let_1111121 | State_1111121 | Let_111121 | State_111121 => exact ⟨sess_later hle h.1, h.2⟩
    | State_11111211 => exact ⟨sess_later hle h.1, h.2.1, rcv1_later he h.2.2⟩
    | State_1111211 => exact ⟨sess_later hle h.1, h.2.1, rcv2_later he h.2.2⟩
    | _ => trivial

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Secret k => k.Invariant tr ∧ k.label tr = Label.secret
    | .Accept k => rcv1 k tr.erase
    | .Accept2 k => rcv2 k tr.erase
    | _ => True

#tamarin_proof_invariant

#tamarin_rule_kit

/-! ## The rules keep the invariant -/

/-- A rule without outputs whose actions have trivial invariants, and whose conclusions' invariants
    follow from its premises'. -/
theorem pass_ok (r : Rule Fact Action) (hout : ∀ σ fr, r.outs σ fr = [])
    (hact : ∀ σ fr, ∀ a ∈ r.actions σ fr, ∀ as tr, ActInv.inv a as tr)
    (hconc : ∀ σ fr (tr tr' : ProofTrace), tr ≤ tr' →
      (∀ p ∈ r.prems σ fr, PersistentGlobalState.GlobalStateInv.Invariant p.fact tr) →
      ∀ c ∈ r.concs σ fr, FactInv.inv c tr') :
    RuleInv r (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨?_, fun tr' hle _ _ => ⟨hconc σ fr tr tr' hle hprems, by simp [hout]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  exact hact σ fr a ha _ _⟩

set_option hygiene false in
/-- A rule whose conclusions have the invariant of its first premise (or a trivial one). -/
macro "pass " R:ident : tactic => `(tactic| (
  refine pass_ok _ (fun _ _ => rfl) (by simp [ActInv.inv, $R:ident]) ?_
  intro σ fr tr tr' hle hp c hc
  simp only [$R:ident, List.mem_cons, List.not_mem_nil, or_false] at hc
  all_goals first
    | (have h0 := prem_k hp 0 rfl
       simp only [Prem.fact, stateInv_user] at h0
       repeat' (first | (rcases hc with rfl | hc) | subst hc)
       all_goals first | trivial | exact FactInv.inv_later _ tr tr' hle h0)
    | (repeat' (first | (rcases hc with rfl | hc) | subst hc)
       all_goals trivial)))

theorem newk1_ok : RuleInv newskP_0_ (fun _ _ => (fun _ => Label.secret, K1)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, newskP_0_, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newskP_0_]⟩⟩
  intro c hc
  simp only [newskP_0_, List.mem_singleton] at hc
  subst hc
  exact lift3 hle (hfr 0 (by decide))⟩

theorem newk2_ok : RuleInv newskP_0_1 (fun _ _ => (fun _ => Label.secret, K2)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, newskP_0_1, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newskP_0_1]⟩⟩
  intro c hc
  simp only [newskP_0_1, List.mem_singleton] at hc
  subst hc
  exact ⟨kOk_later hle h, lift3 hle (hfr 0 (by decide))⟩⟩

theorem newc1_ok : RuleInv newc_0_11 (fun σ _ => (fun _ => Label.secret, C1 σ.«skP1.1»)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, newc_0_11, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newc_0_11]⟩⟩
  intro c hc
  simp only [newc_0_11, List.mem_singleton] at hc
  subst hc
  exact ⟨kOk_later hle h.1, kOk_later hle h.2, lift3 hle (hfr 0 (by decide))⟩⟩

theorem newc2_ok : RuleInv newc_0_111 (fun σ _ => (fun _ => Label.secret, C2 σ.«skP2.1»)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, newc_0_111, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newc_0_111]⟩⟩
  intro c hc
  simp only [newc_0_111, List.mem_singleton] at hc
  subst hc
  exact ⟨kOk_later hle h.1, kOk_later hle h.2.1, kOk_later hle h.2.2, lift3 hle (hfr 0 (by decide))⟩⟩

theorem secret_ok : RuleInv eventSecretskP_0_11111111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [eventSecretskP_0_11111111]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [eventSecretskP_0_11111111, List.mem_singleton] at ha
    subst ha
    exact ⟨h.1.1, h.1.2.1⟩
  · intro c hc
    simp only [eventSecretskP_0_11111111, List.mem_singleton] at hc
    subst hc
    exact sess_later hle h⟩

theorem out1_ok : RuleInv outcskP_0_111111111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, outcskP_0_111111111, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [outcskP_0_111111111]⟩⟩
  intro c hc
  simp only [outcskP_0_111111111, List.mem_cons, List.not_mem_nil, or_false] at hc
  have h' := sess_later hle h
  rcases hc with rfl | rfl
  · exact ⟨h'.2.2.1.1, .inl (usage_of h'.2.2.1)⟩
  · exact h'⟩

theorem out2_ok : RuleInv outcskP_0_1111111111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, outcskP_0_1111111111, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [outcskP_0_1111111111]⟩⟩
  intro c hc
  simp only [outcskP_0_1111111111, List.mem_cons, List.not_mem_nil, or_false] at hc
  have h' := sess_later hle h
  rcases hc with rfl | rfl
  · exact ⟨h'.2.2.2.1, .inr (usage_of h'.2.2.2)⟩
  · exact h'⟩

/-- **A received `sign('test', skP1)`** has the signature predicate: `Received(skP1)` was logged. -/
theorem insign1_ok : RuleInv insigntestskP_0_11111112 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  have h2 := prem_k hprems 1 rfl
  simp only [Prem.fact, stateInv_user, stateInv_In, Sym.sign] at h h2
  refine ⟨by simp [eventInv_mkInstance, insigntestskP_0_11111112, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [insigntestskP_0_11111112]⟩⟩
  intro c hc
  simp only [insigntestskP_0_11111112, List.mem_singleton] at hc
  subst hc
  refine ⟨sess_later hle h, rcv1_later (Trace.erase.mono _ _ hle) ?_⟩
  rcases sign_inv h2 with hs | hk
  · exact hs.1 (usage_of h.1)
  · exact (secret_not_pub (by rw [← h.1.2.1]; exact hk.2)).elim⟩

/-- **A received `sign('test', skP2)`** has the signature predicate: `Received2(skP2)` was logged. -/
theorem insign2_ok : RuleInv insigntestskP_0_1111112 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  have h2 := prem_k hprems 1 rfl
  simp only [Prem.fact, stateInv_user, stateInv_In, Sym.sign] at h h2
  refine ⟨by simp [eventInv_mkInstance, insigntestskP_0_1111112, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [insigntestskP_0_1111112]⟩⟩
  intro c hc
  simp only [insigntestskP_0_1111112, List.mem_singleton] at hc
  subst hc
  refine ⟨sess_later hle h, rcv2_later (Trace.erase.mono _ _ hle) ?_⟩
  rcases sign_inv h2 with hs | hk
  · exact hs.2 (usage_of h.2.1)
  · exact (secret_not_pub (by rw [← h.2.1.2.1]; exact hk.2)).elim⟩

theorem accept1_ok : RuleInv eventAcceptskP_0_111111121 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨?_, fun tr' hle _ _ => ⟨by simp [eventAcceptskP_0_111111121, FactInv.inv],
    by simp [eventAcceptskP_0_111111121]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [eventAcceptskP_0_111111121, List.mem_singleton] at ha
  subst ha
  exact h.2⟩

theorem accept2_ok : RuleInv eventAcceptskP_0_11111121 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨?_, fun tr' hle _ _ => ⟨by simp [eventAcceptskP_0_11111121, FactInv.inv],
    by simp [eventAcceptskP_0_11111121]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [eventAcceptskP_0_11111121, List.mem_singleton] at ha
  subst ha
  exact h.2⟩

/-- **The receive on `c1`** gets `skP1`: the channel's usage names it. -/
theorem in1_ok : RuleInv incx_0_111112 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  have h2 := prem_k hprems 1 rfl
  simp only [Prem.fact, stateInv_user] at h h2
  refine ⟨by simp [eventInv_mkInstance, incx_0_111112, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [incx_0_111112]⟩⟩
  intro c hc
  simp only [incx_0_111112, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · refine ⟨sess_later hle h, ?_⟩
    have hu := usage_of h.2.2.1
    rcases h2.2 with h3 | h3 <;> rw [hu] at h3
    · simp only [C1, Usage.mk.injEq, Option.some.injEq, true_and] at h3; exact h3.symm
    · simp [C1, C2] at h3
  · trivial⟩

/-- **The receive on `c2`** gets `skP2`: the channel's usage names it. -/
theorem in2_ok : RuleInv incx_0_11112 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  have h2 := prem_k hprems 1 rfl
  simp only [Prem.fact, stateInv_user] at h h2
  refine ⟨by simp [eventInv_mkInstance, incx_0_11112, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [incx_0_11112]⟩⟩
  intro c hc
  simp only [incx_0_11112, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · refine ⟨sess_later hle h, ?_⟩
    have hu := usage_of h.2.2.2
    rcases h2.2 with h3 | h3 <;> rw [hu] at h3
    · simp [C1, C2] at h3
    · simp only [C2, Usage.mk.injEq, Option.some.injEq, true_and] at h3; exact h3.symm
  · trivial⟩

theorem rcv1_ok : RuleInv eventReceivedx_0_1111121 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, eventReceivedx_0_1111121, ActInv.inv],
    fun tr' hle _ hlog => ⟨?_, by simp [eventReceivedx_0_1111121]⟩⟩
  intro c hc
  simp only [eventReceivedx_0_1111121, List.mem_singleton] at hc
  subst hc
  exact ⟨sess_later hle h.1, h.2, actionAt_of_logged hlog (List.mem_singleton.2 rfl)⟩⟩

theorem rcv2_ok : RuleInv eventReceivedx_0_111121 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, eventReceivedx_0_111121, ActInv.inv],
    fun tr' hle _ hlog => ⟨?_, by simp [eventReceivedx_0_111121]⟩⟩
  intro c hc
  simp only [eventReceivedx_0_111121, List.mem_singleton] at hc
  subst hc
  exact ⟨sess_later hle h.1, h.2, actionAt_of_logged hlog (List.mem_singleton.2 rfl)⟩⟩

/-- **`out(sign('test', x))` after `Received(x)`**: `x = skP1`, whose predicate holds. -/
theorem outsign1_ok : RuleInv outsigntestx_0_11111211 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, outsigntestx_0_11111211, ActInv.inv],
    fun tr' hle _ _ => ⟨by simp [outsigntestx_0_11111211, FactInv.inv], ?_⟩⟩
  intro m hm
  simp only [outsigntestx_0_11111211, List.mem_singleton] at hm
  subst hm
  obtain ⟨hs', hx, hr⟩ := h
  rw [hx] at hr ⊢
  have hk := kOk_later hle hs'.1
  rw [Sym.sign]
  refine sign_publishable (isPub_publishable rfl tr').1 hk.1 (.inl ⟨fun _ => ?_, fun hu => ?_⟩)
  · exact rcv1_later (Trace.erase.mono _ _ hle) hr
  · rw [usage_of hk] at hu; simp [K1, K2] at hu⟩

/-- **`out(sign('test', x))` after `Received2(x)`**: `x = skP2`, whose predicate holds. -/
theorem outsign2_ok : RuleInv outsigntestx_0_1111211 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, outsigntestx_0_1111211, ActInv.inv],
    fun tr' hle _ _ => ⟨by simp [outsigntestx_0_1111211, FactInv.inv], ?_⟩⟩
  intro m hm
  simp only [outsigntestx_0_1111211, List.mem_singleton] at hm
  subst hm
  obtain ⟨hs', hx, hr⟩ := h
  rw [hx] at hr ⊢
  have hk := kOk_later hle hs'.2.1
  rw [Sym.sign]
  refine sign_publishable (isPub_publishable rfl tr').1 hk.1 (.inl ⟨fun hu => ?_, fun _ => ?_⟩)
  · rw [usage_of hk] at hu; simp [K1, K2] at hu
  · exact rcv2_later (Trace.erase.mono _ _ hle) hr⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, by pass Init⟩
  · exact ⟨_, newk1_ok⟩
  · exact ⟨_, newk2_ok⟩
  · exact ⟨_, newc1_ok⟩
  · exact ⟨_, newc2_ok⟩
  · exact ⟨_, by pass p_0_1111⟩
  · exact ⟨_, by pass p_0_11111⟩
  · exact ⟨_, by pass p_0_111111⟩
  · exact ⟨_, by pass p_0_1111111⟩
  · exact ⟨_, secret_ok⟩
  · exact ⟨_, out1_ok⟩
  · exact ⟨_, by pass outcskP_1_111111111⟩
  · exact ⟨_, out2_ok⟩
  · exact ⟨_, by pass outcskP_1_1111111111⟩
  · exact ⟨_, by pass p_0_11111111111⟩
  · exact ⟨_, insign1_ok⟩
  · exact ⟨_, accept1_ok⟩
  · exact ⟨_, by pass p_0_1111111211⟩
  · exact ⟨_, insign2_ok⟩
  · exact ⟨_, accept2_ok⟩
  · exact ⟨_, by pass p_0_111111211⟩
  · exact ⟨_, in1_ok⟩
  · exact ⟨_, by pass incx_1_111112⟩
  · exact ⟨_, rcv1_ok⟩
  · exact ⟨_, outsign1_ok⟩
  · exact ⟨_, by pass p_0_111112111⟩
  · exact ⟨_, in2_ok⟩
  · exact ⟨_, by pass incx_1_11112⟩
  · exact ⟨_, rcv2_ok⟩
  · exact ⟨_, outsign2_ok⟩
  · exact ⟨_, by pass p_0_11112111⟩

/-! ## The lemmas -/

theorem secret_proof : secret := by
  intro tr h _ _ x i hi ⟨j, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  obtain ⟨hxi, hxl⟩ : _ ∧ _ := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  exact not_K_of_secret hinv hxi hxl hj

theorem auth_proof : auth := by
  intro tr h _ _ x i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  obtain ⟨j, hj⟩ : rcv1 x _ := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  rw [Trace.erase_prefix] at hj
  obtain ⟨hlt, hj'⟩ := actionAt_prefix hj
  exact ⟨j, hlt, hj'⟩

theorem auth2_proof : auth2 := by
  intro tr h _ _ x i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  obtain ⟨j, hj⟩ : rcv2 x _ := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  rw [Trace.erase_prefix] at hj
  obtain ⟨hlt, hj'⟩ := actionAt_prefix hj
  exact ⟨j, hlt, hj'⟩

end ChannelsTestOne
