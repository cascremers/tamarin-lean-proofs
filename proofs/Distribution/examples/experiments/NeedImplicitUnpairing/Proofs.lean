/-
  Beyond Tamarin (improvement item 20, D267): `Secret` of `examples/experiments/NeedImplicitUnpairing.spthy`,
  which Tamarin does not decide within the corpus's limits (`results/replay.tsv` status
  `tamarin-timeout`). The theory "illustrates why we require implicit unpairing to avoid
  non-termination": the responder's `In(aenc{'1', <~ni, $I>}pk(skR))` leaves `~ni` a partial
  deconstruction. Proven with Bob DyLean's methodology, without hypotheses (D70), as
  `BeyondRunningV2Proofs`; listed in the historical `beyond.tsv` inventory (coverage counts the lemmas that Tamarin
  decides, D80).

  The initiator sends `aenc{'1', <~ni, $I>}pk(R)`, the responder returns `aenc{'2', <ni, $R>}pk(I)`
  for the `I` it read. The labels, usages and predicates:
  * a long-term key of `A` is corrupt once `Rev(A)` is logged; its usage names `A`;
  * the initiator's `~ni` for `I` and `R` is known to both (`keyLabel I R`);
  * the encryption predicate of `X`'s key: the plaintext is `<'1', <n, I>>` with `n` of label
    `keyLabel I X`, or a `<'2', y>`.
  The responder decrypts with its key: `ni` has the label `keyLabel I R` for the `I` it read, or is
  publishable, and `keyLabel I R` flows to `I`'s key, under which it encrypts `ni`.
-/
import Distribution.examples.experiments.NeedImplicitUnpairing.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace NeedImplicitUnpairing

#tamarin_proof_traces

#tamarin_disjointness

/-! ## Labels, usages and predicates -/

/-- The label of `A`'s long-term keys: corrupt once `Rev(A)` is logged. -/
def ltkLabel (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.Rev A))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ltkUsage (A : Bytes) : Usage := { type := "NIULtk", tag := "", data := some A }

theorem ltkUsage_inj {A B : Bytes} (h : ltkUsage A = ltkUsage B) : A = B := by
  simp only [ltkUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

/-- The initiator's `ni` for `I` and `R`: known to both. -/
def keyLabel (I R : Bytes) : Label := (ltkLabel I).join (ltkLabel R)

instance preds : AppPreds where
  encPred u m tr := ∀ X, u = ltkUsage X →
    (∃ I n, m = ⟪pub "1", ⟪n, I⟫⟫ ∧ n.WellFormed tr ∧ n.label tr = keyLabel I X) ∨
    (∃ y, m = ⟪pub "2", y⟫)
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
    | .LTK A l => l.Invariant tr ∧ l.label tr = ltkLabel A ∧ l.HasUsage (ltkUsage A) tr
    | .PK A p => isPub A = true ∧
        ∃ l, p = node "pk" [l] ∧ l.Invariant tr ∧ l.label tr = ltkLabel A ∧ l.HasUsage (ltkUsage A) tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | LTK A l => exact lift3 hle h
    | PK A p => obtain ⟨hA, l, rfl, h⟩ := h; exact ⟨hA, l, rfl, lift3 hle h⟩
    | _ => trivial

/-- `Secret(ni, I, R)`: `ni` is known to `I` and `R`. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Secret n I R => n.Invariant tr ∧ n.label tr = keyLabel I R
    | _ => True

#tamarin_proof_invariant

/-! ## The rules keep the invariant -/

theorem eaenc (xs : List Bytes) : app sig "aenc" xs = node "aenc" xs := app_free sig_known rfl (by decide)
theorem epk (xs : List Bytes) : app sig "pk" xs = node "pk" xs := app_free sig_known rfl (by decide)

theorem register_ok : RuleInv Register_ltk (fun σ _ => (fun _ => ltkLabel σ.A, ltkUsage σ.A)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, Register_ltk], ?_⟩
  intro tr' hle _ _
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, by simp [Register_ltk]⟩
  intro c hc
  simp only [Register_ltk, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact h0
  · exact ⟨hwf, fr[0], epk _, h0⟩⟩

theorem reveal_ok : RuleInv Reveal_ltk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, Reveal_ltk, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hp := hprems (Prem.persistent (LFact.user (Fact.LTK σ.A σ.sk))) (by simp [Reveal_ltk])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨hl, hlab, -⟩ := hp
  refine ⟨by simp [Reveal_ltk], ?_⟩
  intro m hm
  simp only [Reveal_ltk, List.mem_singleton] at hm
  subst hm
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.Rev σ.A) (by simp [Reveal_ltk])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem init1_ok : RuleInv Init_1 (fun σ _ => (fun _ => keyLabel σ.I σ.R, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  obtain ⟨-, -, hI⟩ := hwf
  have h1 := hprems (Prem.persistent (LFact.user (Fact.PK σ.R σ.pkR))) (by simp [Init_1])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨-, lR, hpk, hlR⟩ := h1
  have h0 := hfr 0 (by decide)
  refine ⟨?_, fun tr' hle _ _ => ⟨fun c hc => by
    simp only [Init_1, List.mem_singleton] at hc; subst hc; trivial, ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Init_1, List.mem_singleton] at ha
    subst ha
    exact ⟨h0.1, h0.2.1⟩
  obtain ⟨hlRi, hlRl, hlRu⟩ := lift3 hle hlR
  obtain ⟨hni, hnl, -⟩ := lift3 hle h0
  have hIp := isPub_publishable hI tr'
  have hinner : ⟪fr[0], σ.I⟫.Invariant tr' := tuple_Invariant sig_known rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hni, hIp.1⟩)
  have hm : ⟪pub "1", ⟪fr[0], σ.I⟫⟫.Invariant tr' :=
    tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(pub_publishable _ _).1, hinner⟩)
  have hout : (node "aenc" [⟪pub "1", ⟪fr[0], σ.I⟫⟫, node "pk" [lR]]).Publishable tr' := by
    refine aenc_publishable hm hlRi (Bytes.wellFormed_of_invariant _ _ hlRi) ?_
    rcases hlRu with hu | hu
    · refine .inl ⟨?_, ?_⟩
      · refine tuple_canFlow sig_known rfl (by simp) ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨publishable_canFlow (pub_publishable _ _) _, tuple_canFlow sig_known rfl (by simp) ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨?_, publishable_canFlow hIp _⟩
        rw [hnl, hlRl]
        intro trL _ hc
        simp only [keyLabel, Label.isCorrupt_join]
        exact .inr hc
      · intro X hX
        obtain rfl := ltkUsage_inj (hu.symm.trans hX)
        exact .inl ⟨σ.I, fr[0], rfl, Bytes.wellFormed_of_invariant _ _ hni, hnl⟩
    · -- `R`'s key is publishable, and so is `ni`
      have hnp : fr[0].Publishable tr' := by
        refine ⟨hni, ?_⟩
        rw [hnl]
        intro trL hL hp
        have := hu trL hL hp
        rw [hlRl] at this
        simp only [keyLabel, Label.isCorrupt_join]
        exact .inr this
      refine .inr (tuple_publishable sig_known rfl (by simp) ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨pub_publishable _ _, tuple_publishable sig_known rfl (by simp) ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hnp, hIp⟩
  intro o ho
  simp only [Init_1, List.mem_singleton] at ho
  subst ho
  (try dsimp only [Init_1.ni]); rw [eaenc, hpk]
  exact hout⟩

theorem resp_ok : RuleInv Resp (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  obtain ⟨hR, -, -, -, -⟩ := hwf
  have h1 := hprems (Prem.persistent (LFact.user (Fact.LTK σ.R σ.skR))) (by simp [Resp])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨-, hll, hlu⟩ := h1
  have h2 := hprems (Prem.linear (LFact.In aenc(⟪pub "1", ⟪σ.ni, σ.I⟫⟫, pk(σ.skR)))) (by simp [Resp])
  simp only [Prem.fact, stateInv_In, eaenc, epk] at h2
  have h3 := hprems (Prem.persistent (LFact.user (Fact.PK σ.I σ.pkI))) (by simp [Resp])
  simp only [Prem.fact, stateInv_user] at h3
  obtain ⟨-, lI, hpkI, hlI⟩ := h3
  obtain ⟨hmi, henc⟩ := aenc_inv h2
  have hxi : σ.ni.Invariant tr :=
    tuple_args_Invariant sig_known rfl (tuple_args_Invariant sig_known rfl hmi ⟪σ.ni, σ.I⟫ (by simp)) σ.ni
      (by simp)
  -- `ni` has the label `keyLabel I R`, or is publishable
  have key : σ.ni.label tr = keyLabel σ.I σ.R ∨ σ.ni.Publishable tr := by
    rcases henc with ⟨hflow, hp⟩ | hmp
    · rcases hlu with hu | hu
      · rw [hu] at hp
        rcases hp σ.R rfl with ⟨I, n, he, -, hl⟩ | ⟨y, he⟩
        · have := tuple_inj sig_known rfl (by simp) he
          simp only [List.cons.injEq, and_true] at this
          have := tuple_inj sig_known rfl (by simp) this.2
          simp only [List.cons.injEq, and_true] at this
          obtain ⟨rfl, rfl⟩ := this
          exact .inl hl
        · have := tuple_inj sig_known rfl (by simp) he
          simp only [List.cons.injEq, and_true] at this
          exact absurd (pub_eq_pub.1 this.1) (by decide)
      · -- `R`'s key is publishable, so is the plaintext
        have hmp : (⟪pub "1", ⟪σ.ni, σ.I⟫⟫).Publishable tr :=
          ⟨hmi, Label.canFlow_trans _ _ _ _ hflow (by rw [hll] at hu ⊢; exact hu)⟩
        exact .inr (tuple_args_publishable sig_known rfl
          (tuple_args_publishable sig_known rfl hmp (by simp) ⟪σ.ni, σ.I⟫ (by simp)) (by simp) σ.ni (by simp))
    · exact .inr (tuple_args_publishable sig_known rfl
        (tuple_args_publishable sig_known rfl hmp (by simp) ⟪σ.ni, σ.I⟫ (by simp)) (by simp) σ.ni (by simp))
  refine ⟨by simp [eventInv_mkInstance, Resp, ActInv.inv], fun tr' hle _ _ => ⟨by simp [Resp], ?_⟩⟩
  intro o ho
  simp only [Resp, List.mem_singleton] at ho
  subst ho
  rw [eaenc, hpkI]
  obtain ⟨hlIi, hlIl, hlIu⟩ := lift3 hle hlI
  have hxi' := Bytes.Invariant.mono_fast _ tr tr' hle hxi
  have hRp := isPub_publishable hR tr'
  have hin : (⟪σ.ni, σ.R⟫).Invariant tr' := tuple_Invariant sig_known rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hxi', hRp.1⟩)
  have hm2 : (⟪pub "2", ⟪σ.ni, σ.R⟫⟫).Invariant tr' := tuple_Invariant sig_known rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(pub_publishable _ _).1, hin⟩)
  have hpubm : σ.ni.Publishable tr' → (⟪pub "2", ⟪σ.ni, σ.R⟫⟫).Publishable tr' := fun hx =>
    tuple_publishable sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨pub_publishable _ _, tuple_publishable sig_known rfl (by simp) ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hx, hRp⟩)
  rcases key with hl | hp
  · have hl' : σ.ni.label tr' = keyLabel σ.I σ.R := by
      rw [← Bytes.label.mono _ tr tr' hle (Bytes.wellFormed_of_invariant _ _ hxi)]; exact hl
    rcases hlIu with hu | hu
    · refine aenc_publishable hm2 hlIi (Bytes.wellFormed_of_invariant _ _ hlIi) (.inl ⟨?_, ?_⟩)
      · refine tuple_canFlow sig_known rfl (by simp) ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨publishable_canFlow (pub_publishable _ _) _, tuple_canFlow sig_known rfl (by simp) ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨?_, publishable_canFlow hRp _⟩
        rw [hl', hlIl]
        intro trL _ hc
        simp only [keyLabel, Label.isCorrupt_join]
        exact .inl hc
      · intro X _
        exact .inr ⟨_, rfl⟩
    · -- `I`'s key is publishable, and so is `ni`
      have hxp : σ.ni.Publishable tr' := by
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

theorem init2_ok : RuleInv Init_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, Init_2, ActInv.inv], fun _ _ _ _ => ⟨by simp [Init_2], by simp [Init_2]⟩⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, register_ok.toF⟩
  · exact ⟨_, reveal_ok.toF⟩
  · exact ⟨_, init1_ok.toF⟩
  · exact ⟨_, resp_ok.toF⟩
  · exact ⟨_, init2_ok.toF⟩

/-! ## The lemma -/

/-- **`Secret`**, proven with Bob DyLean's methodology: `K(m)` makes `m` publishable, so its label
    `keyLabel I R` is corrupt: `Rev(I)` or `Rev(R)` is logged. -/
theorem Secret_proof : Secret := by
  intro tr h _ _ m I R i j ⟨hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev : m.Invariant (trP.prefix i) ∧ m.label (trP.prefix i) = keyLabel I R :=
    Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  obtain ⟨rk, hrk, hmk⟩ := hj
  have hkp : m.Publishable (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rk j trP hinv hrk _ hmk
  have e1 := Bytes.label.mono m _ _ (Trace.prefix_le trP i) (Bytes.wellFormed_of_invariant m _ hev.1)
  have e2 := Bytes.label.mono m _ _ (Trace.prefix_le trP j) (Bytes.wellFormed_of_invariant m _ hkp.1)
  have hflow := hkp.2
  rw [e2, ← e1, hev.2] at hflow
  have hc := hflow trP.erase (Trace.erase.mono _ _ (Trace.prefix_le trP j)) (Label.isCorrupt_pub _)
  simp only [keyLabel, Label.isCorrupt_join] at hc
  exact hc

end NeedImplicitUnpairing
