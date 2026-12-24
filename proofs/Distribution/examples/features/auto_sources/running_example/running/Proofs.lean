/-
  Beyond Tamarin (improvement item 20, D268): `nonce_secrecy` of
  `examples/features/auto-sources/running-example/running.spthy` (the running example of
  Tamarin's automatic sources), which Tamarin does not decide within the corpus's limits
  (`results/replay.tsv` status `tamarin-timeout`): without a sources lemma the responder's
  received `x` is a partial deconstruction that the backward search cannot close. Proven with
  Bob DyLean's methodology, without hypotheses (D70), as `JCS12TypingExampleNoSLProofs`;
  listed in the historical `beyond.tsv` inventory (coverage counts the lemmas that Tamarin decides, D80).

  The initiator `I` sends `aenc{'req', I, ~n}pk(R)`, the responder returns `aenc{'rep', x}pk(I)`
  for the `I` it received. The labels, usages and predicates:
  * a long-term key of `A` is corrupt once `RevLtk(A)` is logged; its usage names `A`;
  * the initiator's `~n` for `I` and `R` is known to both (`keyLabel I R`);
  * the encryption predicate of `X`'s key: the plaintext is `<'req', I, n>` with `n` of label
    `keyLabel I X`, or a `<'rep', x>`.
  The responder decrypts with its key: `x` has the label `keyLabel I R` for the `I` it read, or
  is publishable (the attacker's request, or `R`'s key is revealed), and `keyLabel I R` flows to
  `I`'s key, under which it encrypts `x`.
-/
import Distribution.examples.features.auto_sources.running_example.running.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace runningV2

#tamarin_proof_traces

#tamarin_disjointness

/-! ## Labels, usages and predicates -/

/-- The label of `A`'s long-term keys: corrupt once `RevLtk(A)` is logged. -/
def ltkLabel (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.RevLtk A))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ltkUsage (A : Bytes) : Usage := { type := "RunningLtk", tag := "", data := some A }

theorem ltkUsage_inj {A B : Bytes} (h : ltkUsage A = ltkUsage B) : A = B := by
  simp only [ltkUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

/-- The initiator's `n` for `I` and `R`: known to both. -/
def keyLabel (I R : Bytes) : Label := (ltkLabel I).join (ltkLabel R)

instance preds : AppPreds where
  encPred u m tr := ∀ X, u = ltkUsage X →
    (∃ I n, m = ⟪pub "req", I, n⟫ ∧ n.WellFormed tr ∧ n.label tr = keyLabel I X) ∨
    (∃ x, m = ⟪pub "rep", x⟫)
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h X hX
    rcases h X hX with ⟨I, n, hm, hwf, hl⟩ | h
    · exact .inl ⟨I, n, hm, Bytes.WellFormed.mono n tr1 tr2 hle hwf,
        by rw [← Bytes.label.mono n tr1 tr2 hle hwf]; exact hl⟩
    · exact .inr h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk A l => l.Invariant tr ∧ l.label tr = ltkLabel A ∧ l.HasUsage (ltkUsage A) tr
    | .Pk A p => isPub A = true ∧
        ∃ l, p = node "pk" [l] ∧ l.Invariant tr ∧ l.label tr = ltkLabel A ∧ l.HasUsage (ltkUsage A) tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Ltk A l => exact lift3 hle h
    | Pk A p => obtain ⟨hA, l, rfl, h⟩ := h; exact ⟨hA, l, rfl, lift3 hle h⟩
    | _ => trivial

/-- `SecretI(I, R, n)`: `n` is known to `I` and `R`. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .SecretI I R n => n.Invariant tr ∧ n.label tr = keyLabel I R
    | _ => True

#tamarin_proof_invariant

/-! ## The rules keep the invariant -/

theorem eaenc (xs : List Bytes) : app sig "aenc" xs = node "aenc" xs := app_free sig_known rfl (by decide)
theorem epk (xs : List Bytes) : app sig "pk" xs = node "pk" xs := app_free sig_known rfl (by decide)

/-- Tamarin's triple `<a, b, c>` is `<a, <b, c>>`. -/
theorem t3eq (a b c : Bytes) : ⟪a, b, c⟫ = ⟪a, ⟪b, c⟫⟫ := by simp [Tamarin.tuple]

theorem register_ok : RuleInv Register_pk (fun σ _ => (fun _ => ltkLabel σ.A, ltkUsage σ.A)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, Register_pk], ?_⟩
  intro tr' hle _ _
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Register_pk, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h0
    · exact ⟨hwf, fr[0], epk _, h0⟩
  · intro m hm
    simp only [Register_pk, List.mem_singleton] at hm
    subst hm
    rw [epk]
    exact pk_publishable h0.1⟩

theorem reveal_ok : RuleInv Reveal_ltk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, Reveal_ltk, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.ltkA))) (by simp [Reveal_ltk])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨hl, hlab, -⟩ := hp
  refine ⟨by simp [Reveal_ltk], ?_⟩
  intro m hm
  simp only [Reveal_ltk, List.mem_singleton] at hm
  subst hm
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.RevLtk σ.A) (by simp [Reveal_ltk])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem ruleI_ok : RuleInv Rule_I (fun σ _ => (fun _ => keyLabel σ.I σ.R, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  obtain ⟨-, -, hI, -⟩ := hwf
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.R σ.pkR))) (by simp [Rule_I])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨-, lR, hpk, hlR⟩ := h1
  have h0 := hfr 0 (by decide)
  refine ⟨?_, fun tr' hle _ _ => ⟨fun c hc => by
    simp only [Rule_I, List.mem_singleton] at hc; subst hc; trivial, ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Rule_I, List.mem_singleton] at ha
    subst ha
    exact ⟨h0.1, h0.2.1⟩
  obtain ⟨hlRi, hlRl, hlRu⟩ := lift3 hle hlR
  obtain ⟨hni, hnl, -⟩ := lift3 hle h0
  have hIp := isPub_publishable hI tr'
  have hinner : ⟪σ.I, fr[0]⟫.Invariant tr' := tuple_Invariant sig_known rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hIp.1, hni⟩)
  have hm : ⟪pub "req", σ.I, fr[0]⟫.Invariant tr' := by
    rw [t3eq]
    exact tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(pub_publishable _ _).1, hinner⟩)
  have hout : (node "aenc" [⟪pub "req", σ.I, fr[0]⟫, node "pk" [lR]]).Publishable tr' := by
    refine aenc_publishable hm hlRi (Bytes.wellFormed_of_invariant _ _ hlRi) ?_
    rcases hlRu with hu | hu
    · refine .inl ⟨?_, ?_⟩
      · rw [t3eq]
        refine tuple_canFlow sig_known rfl (by simp) ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨publishable_canFlow (pub_publishable _ _) _, tuple_canFlow sig_known rfl (by simp) ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨publishable_canFlow hIp _, ?_⟩
        rw [hnl, hlRl]
        intro trL _ hc
        simp only [keyLabel, Label.isCorrupt_join]
        exact .inr hc
      · intro X hX
        obtain rfl := ltkUsage_inj (hu.symm.trans hX)
        exact .inl ⟨σ.I, fr[0], rfl, Bytes.wellFormed_of_invariant _ _ hni, hnl⟩
    · -- `R`'s key is publishable, and so is `n`
      have hnp : fr[0].Publishable tr' := by
        refine ⟨hni, ?_⟩
        rw [hnl]
        intro trL hL hp
        have := hu trL hL hp
        rw [hlRl] at this
        simp only [keyLabel, Label.isCorrupt_join]
        exact .inr this
      refine .inr ?_
      rw [t3eq]
      refine tuple_publishable sig_known rfl (by simp) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨pub_publishable _ _, tuple_publishable sig_known rfl (by simp) ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hIp, hnp⟩
  intro o ho
  simp only [Rule_I, List.mem_singleton] at ho
  subst ho
  (try dsimp only [Rule_I.m1, Rule_I.n]); rw [eaenc, hpk]
  exact hout⟩

theorem ruleR_ok : RuleInv Rule_R (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.R σ.ltkR))) (by simp [Rule_R])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨-, hll, hlu⟩ := h1
  have h2 := hprems (Prem.linear (LFact.In aenc(⟪pub "req", σ.I, σ.x⟫, pk(σ.ltkR)))) (by simp [Rule_R])
  simp only [Prem.fact, stateInv_In, eaenc, epk] at h2
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.I σ.pkI))) (by simp [Rule_R])
  simp only [Prem.fact, stateInv_user] at h3
  obtain ⟨-, lI, hpkI, hlI⟩ := h3
  obtain ⟨hmi, henc⟩ := aenc_inv h2
  -- `x` has the label `keyLabel I R`, or is publishable
  have hxi : σ.x.Invariant tr := by
    rw [t3eq] at hmi
    exact tuple_args_Invariant sig_known rfl (tuple_args_Invariant sig_known rfl hmi ⟪σ.I, σ.x⟫ (by simp)) σ.x
      (by simp)
  have key : σ.x.label tr = keyLabel σ.I σ.R ∨ σ.x.Publishable tr := by
    rcases henc with ⟨hflow, hp⟩ | hmp
    · rcases hlu with hu | hu
      · rw [hu] at hp
        rcases hp σ.R rfl with ⟨I, n, he, -, hl⟩ | ⟨y, he⟩
        · rw [t3eq, t3eq] at he
          have := tuple_inj sig_known rfl (by simp) he
          simp only [List.cons.injEq, and_true] at this
          have := tuple_inj sig_known rfl (by simp) this.2
          simp only [List.cons.injEq, and_true] at this
          obtain ⟨rfl, rfl⟩ := this
          exact .inl hl
        · rw [t3eq] at he
          have := tuple_inj sig_known rfl (by simp) he
          simp only [List.cons.injEq, and_true] at this
          exact absurd (pub_eq_pub.1 this.1) (by decide)
      · -- `R`'s key is publishable, so is the plaintext
        have hmp : (⟪pub "req", σ.I, σ.x⟫).Publishable tr :=
          ⟨hmi, Label.canFlow_trans _ _ _ _ hflow (by rw [hll] at hu ⊢; exact hu)⟩
        rw [t3eq] at hmp
        exact .inr (tuple_args_publishable sig_known rfl
          (tuple_args_publishable sig_known rfl hmp (by simp) ⟪σ.I, σ.x⟫ (by simp)) (by simp) σ.x (by simp))
    · rw [t3eq] at hmp
      exact .inr (tuple_args_publishable sig_known rfl
        (tuple_args_publishable sig_known rfl hmp (by simp) ⟪σ.I, σ.x⟫ (by simp)) (by simp) σ.x (by simp))
  refine ⟨by simp [eventInv_mkInstance, Rule_R, ActInv.inv], fun tr' hle _ _ => ⟨fun c hc => by
    simp only [Rule_R, List.mem_singleton] at hc; subst hc; trivial, ?_⟩⟩
  intro o ho
  simp only [Rule_R, List.mem_singleton] at ho
  subst ho
  (try dsimp only [Rule_R.m2]); rw [eaenc, hpkI]
  obtain ⟨hlIi, hlIl, hlIu⟩ := lift3 hle hlI
  have hxi' := Bytes.Invariant.mono_fast _ tr tr' hle hxi
  have hm2 : (⟪pub "rep", σ.x⟫).Invariant tr' := tuple_Invariant sig_known rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(pub_publishable _ _).1, hxi'⟩)
  have hpubm : σ.x.Publishable tr' → (⟪pub "rep", σ.x⟫).Publishable tr' := fun hx =>
    tuple_publishable sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, hx⟩)
  rcases key with hl | hp
  · have hl' : σ.x.label tr' = keyLabel σ.I σ.R := by
      rw [← Bytes.label.mono _ tr tr' hle (Bytes.wellFormed_of_invariant _ _ hxi)]; exact hl
    rcases hlIu with hu | hu
    · refine aenc_publishable hm2 hlIi (Bytes.wellFormed_of_invariant _ _ hlIi) (.inl ⟨?_, ?_⟩)
      · refine tuple_canFlow sig_known rfl (by simp) ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨publishable_canFlow (pub_publishable _ _) _, ?_⟩
        rw [hl', hlIl]
        intro trL _ hc
        simp only [keyLabel, Label.isCorrupt_join]
        exact .inl hc
      · intro X _
        exact .inr ⟨σ.x, rfl⟩
    · -- `I`'s key is publishable, and so is `x`
      have hxp : σ.x.Publishable tr' := by
        refine ⟨hxi', ?_⟩
        rw [hl']
        intro trL hL hp
        have := hu trL hL hp
        rw [hlIl] at this
        simp only [keyLabel, Label.isCorrupt_join]
        exact .inl this
      exact aenc_publishable hm2 hlIi (Bytes.wellFormed_of_invariant _ _ hlIi) (.inr (hpubm hxp))
  · have hp' := Bytes.Publishable.mono_fast _ tr tr' hle hp
    exact aenc_publishable hm2 hlIi (Bytes.wellFormed_of_invariant _ _ hlIi) (.inr (hpubm hp'))⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl
  · exact ⟨_, register_ok.toF⟩
  · exact ⟨_, reveal_ok.toF⟩
  · exact ⟨_, ruleI_ok.toF⟩
  · exact ⟨_, ruleR_ok.toF⟩

/-! ## The lemma -/

/-- **`nonce_secrecy`**, proven with Bob DyLean's methodology: `K(s)` makes `s` publishable, so
    its label `keyLabel A B` is corrupt: `RevLtk(A)` or `RevLtk(B)` is logged. -/
theorem nonce_secrecy_proof : nonce_secrecy := by
  intro tr h _ _ ⟨A, B, s, i, hi, ⟨j, hj⟩, hnA, hnB⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev : s.Invariant (trP.prefix i) ∧ s.label (trP.prefix i) = keyLabel A B :=
    Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  obtain ⟨rk, hrk, hmk⟩ := hj
  have hkp : s.Publishable (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rk j trP hinv hrk _ hmk
  have e1 := Bytes.label.mono s _ _ (Trace.prefix_le trP i) (Bytes.wellFormed_of_invariant s _ hev.1)
  have e2 := Bytes.label.mono s _ _ (Trace.prefix_le trP j) (Bytes.wellFormed_of_invariant s _ hkp.1)
  have hflow := hkp.2
  rw [e2, ← e1, hev.2] at hflow
  have hc := hflow trP.erase (Trace.erase.mono _ _ (Trace.prefix_le trP j)) (Label.isCorrupt_pub _)
  simp only [keyLabel, Label.isCorrupt_join] at hc
  rcases hc with hc | hc
  · exact hnA hc
  · exact hnB hc

end runningV2
