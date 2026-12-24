/-
  Beyond Tamarin (improvement item 20, D267): `Client_session_key_secrecy` of
  `examples/experiments/CR_direct_intruder.spthy` ("Status: WIP (induction invariant is rather
  tough)"), which Tamarin does not decide within the corpus's limits (`results/replay.tsv` status
  `tamarin-timeout`). The theory models the intruder by protocol rules: its knowledge is the
  persistent facts `!N(t)` (and actions `!N(t)`), closed under the rule `apply_adec`. Proven with
  Bob DyLean's methodology, without hypotheses (D70); listed in the historical `beyond.tsv` inventory (coverage
  counts the lemmas that Tamarin decides, D80).

  The invariant: every `!N(t)` (fact or action) has a publishable `t`. A long-term key of `A` is
  corrupt once `LtkReveal(A)` is logged; the client's `~k` for `S` has the label of `S`'s key,
  so `aenc{'1', ~k}pk(ltkS)` is publishable (its plaintext's label flows to the key's), and
  `apply_adec` keeps publishable values publishable (the attacker could apply `adec`). So
  `!N(k)` makes the client's `k` publishable: `LtkReveal(S)` is logged.
-/
import Distribution.examples.experiments.CR_direct_intruder.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace CR_direct_intruder

#tamarin_proof_traces

#tamarin_disjointness

/-! ## Labels, usages and predicates -/

/-- The label of `A`'s long-term key: corrupt once `LtkReveal(A)` is logged. -/
def ltkLabel (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.LtkReveal A))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ltkUsage (A : Bytes) : Usage := { type := "CRDirectLtk", tag := "", data := some A }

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

/-! ## Invariants of facts and actions -/

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .N t => t.Publishable tr
    | .Ltk A l => l.Invariant tr ∧ l.label tr = ltkLabel A ∧ l.HasUsage (ltkUsage A) tr
    | .Pk A p => ∃ l, p = node "pk" [l] ∧ l.Invariant tr ∧ l.label tr = ltkLabel A ∧ l.HasUsage (ltkUsage A) tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | N t => exact Bytes.Publishable.mono_fast _ _ _ hle h
    | Ltk A l => exact lift3 hle h
    | Pk A p => obtain ⟨l, rfl, h⟩ := h; exact ⟨l, rfl, lift3 hle h⟩
    | _ => trivial

/-- `!N(t)`: `t` is publishable; `ClientKey(S, k)`: `k` has the label of `S`'s key. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .«!N» t => t.Publishable tr
    | .ClientKey S k => k.Invariant tr ∧ k.label tr = ltkLabel S
    | _ => True

#tamarin_proof_invariant

/-! ## The rules keep the invariant -/

theorem eaenc (xs : List Bytes) : app sig "aenc" xs = node "aenc" xs := app_free sig_known rfl (by decide)
theorem epk (xs : List Bytes) : app sig "pk" xs = node "pk" xs := app_free sig_known rfl (by decide)

theorem adec_ok : RuleInv apply_adec (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.N σ.m))) (by simp [apply_adec])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.N σ.k))) (by simp [apply_adec])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h1 : σ.m.Publishable tr := h1
  have h2 : σ.k.Publishable tr := h2
  have hd : adec(σ.m, σ.k).Publishable tr := app_publishable sig_known _ _ (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨h1, h2⟩)
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [apply_adec]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [apply_adec, List.mem_singleton] at ha
    subst ha
    exact hd
  · intro c hc
    simp only [apply_adec, List.mem_singleton] at hc
    subst hc
    exact Bytes.Publishable.mono_fast _ _ _ hle hd⟩

theorem register_ok : RuleInv Register_pk (fun σ _ => (fun _ => ltkLabel σ.A, ltkUsage σ.A)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, Register_pk], ?_⟩
  intro tr' hle _ _
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, by simp [Register_pk]⟩
  intro c hc
  simp only [Register_pk, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact h0
  · exact ⟨fr[0], epk _, h0⟩⟩

theorem getpk_ok : RuleInv Get_pk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hp := hprems (Prem.persistent (LFact.user (Fact.Pk σ.A σ.pk))) (by simp [Get_pk])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨l, hpk, hl, -, -⟩ := hp
  refine ⟨by simp [eventInv_mkInstance, Get_pk], fun tr' hle _ _ => ⟨?_, by simp [Get_pk]⟩⟩
  intro c hc
  simp only [Get_pk, List.mem_singleton] at hc
  subst hc
  show σ.pk.Publishable tr'
  rw [hpk]
  exact pk_publishable (Bytes.Invariant.mono_fast l tr tr' hle hl)⟩

theorem reveal_ok : RuleInv Reveal_ltk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, Reveal_ltk, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.ltk))) (by simp [Reveal_ltk])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨hl, hlab, -⟩ := hp
  refine ⟨?_, by simp [Reveal_ltk]⟩
  intro c hc
  simp only [Reveal_ltk, List.mem_singleton] at hc
  subst hc
  show σ.ltk.Publishable tr'
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.LtkReveal σ.A) (by simp [Reveal_ltk])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem client1_ok : RuleInv Client_1 (fun σ _ => (fun _ => ltkLabel σ.S, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.S σ.pkS))) (by simp [Client_1])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨lS, hpk, hlS⟩ := h1
  have h0 := hfr 0 (by decide)
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [Client_1]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Client_1, List.mem_singleton] at ha
    subst ha
    exact ⟨h0.1, h0.2.1⟩
  obtain ⟨hlSi, hlSl, -⟩ := lift3 hle hlS
  obtain ⟨hki, hkl, -⟩ := lift3 hle h0
  have hm : ⟪pub "1", fr[0]⟫.Invariant tr' := tuple_Invariant sig_known rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(pub_publishable _ _).1, hki⟩)
  have hout : (node "aenc" [⟪pub "1", fr[0]⟫, node "pk" [lS]]).Publishable tr' := by
    refine aenc_publishable hm hlSi (Bytes.wellFormed_of_invariant _ _ hlSi) (.inl ⟨?_, trivial⟩)
    refine tuple_canFlow sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨publishable_canFlow (pub_publishable _ _) _, ?_⟩
    rw [hkl, hlSl]
    exact Label.canFlow_refl _ _
  intro c hc
  simp only [Client_1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · trivial
  · show (aenc(⟪pub "1", Client_1.k fr⟫, σ.pkS)).Publishable tr'
    (try dsimp only [Client_1.k]); rw [eaenc, hpk]
    exact hout⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, adec_ok.toF⟩
  · exact ⟨_, register_ok.toF⟩
  · exact ⟨_, getpk_ok.toF⟩
  · exact ⟨_, reveal_ok.toF⟩
  · exact ⟨_, client1_ok.toF⟩

/-! ## The lemma -/

/-- **`Client_session_key_secrecy`**: `!N(k)` makes `k` publishable, so its label, `S`'s key's, is
    corrupt: `LtkReveal(S)` is logged. -/
theorem Client_session_key_secrecy_proof : Client_session_key_secrecy := by
  intro tr h _ _ S k i j ⟨hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev : k.Invariant (trP.prefix i) ∧ k.label (trP.prefix i) = ltkLabel S :=
    Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  obtain ⟨rk, hrk, hmk⟩ := hj
  have hkp : k.Publishable (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rk j trP hinv hrk _ hmk
  have e1 := Bytes.label.mono k _ _ (Trace.prefix_le trP i) (Bytes.wellFormed_of_invariant k _ hev.1)
  have e2 := Bytes.label.mono k _ _ (Trace.prefix_le trP j) (Bytes.wellFormed_of_invariant k _ hkp.1)
  have hflow := hkp.2
  rw [e2, ← e1, hev.2] at hflow
  exact hflow trP.erase (Trace.erase.mono _ _ (Trace.prefix_le trP j)) (Label.isCorrupt_pub _)

end CR_direct_intruder
