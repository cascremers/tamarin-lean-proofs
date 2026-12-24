/-
  Beyond Tamarin (improvement item 20, D268): the proof below, copied unchanged from
  `Distribution/examples/loops/Minimal_Typing_Example/Proofs.lean` except for this comment and the import, checked against
  `examples/features/auto-sources/tamarin-repo/loops/Minimal_Typing_Example-without-SL.spthy`, which is `examples/features/auto-sources/tamarin-repo/loops/Minimal_Typing_Example.spthy` without its sources lemma.
  Tamarin does not decide `Responder_secrecy` of this theory within the corpus's limits (60 s, 4 GB;
  `results/replay.tsv` status `tamarin-timeout`): without the sources lemma its backward search
  meets partial deconstructions that it cannot close (the theory is an input of Tamarin's
  `--auto-sources` tests). The translator omits sources lemmas (they mention `KU`), so the Lean
  theories differ only in that lemma's text, and the proof never used it: invariants on labels
  and stored facts do the work of a sources lemma. Listed in the historical `beyond.tsv` inventory; coverage
  counts in-scope lemmas only (D80).

  The sibling's comment follows.
-/
/-
  Design document §16 (D70): the lemma `Responder_secrecy` of
  `examples/features/auto-sources/tamarin-repo/loops/Minimal_Typing_Example.spthy`, proven with
  Bob DyLean's methodology, without hypotheses.

  The shared keys are fresh values `k` (`!Key(k)`), revealed by `Rev(k)`. The labels, usages and
  predicates:
  * a key `k` has the label `keyLabel k`, corrupt once `Rev(k)` is logged, and the usage
    `keyUsage k`, which names the key: a usage that depends on the fresh value (`RuleInvU`,
    `TraceInvU.lean`);
  * the initiator's `sec` has the label of its key; `pub` is public;
  * the encryption predicate: an encrypted pair `<sec, pub>` has a `sec` with the label of the
    key that the encryption key's usage names, and a publishable `pub`. The responder decrypts
    under its key `key`, so `sec` has the label `keyLabel key`, or `key` is corrupt.
-/
import Distribution.examples.features.auto_sources.tamarin_repo.loops.Minimal_Typing_Example_without_SL.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.TraceInvU

open DY Tamarin
open Tamarin.Notation

namespace Minimal_Typing_Example

#tamarin_proof_traces

/-! ## Labels, usages and predicates -/

/-- The label of the key `k`: corrupt once `Rev(k)` is logged. -/
def keyLabel (k : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.Rev k))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

/-- The usage of the key `k`, which names it. -/
def keyUsage (k : Bytes) : Usage := { type := "MinimalTypingKey", tag := "", data := some k }

theorem keyUsage_inj {k k' : Bytes} (h : keyUsage k = keyUsage k') : k = k' := by
  simp only [keyUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

instance preds : AppPreds where
  encPred u m tr := ∀ sec pub, m = ⟪sec, pub⟫ →
    ∃ k, u = keyUsage k ∧ sec.WellFormed tr ∧ sec.label tr = keyLabel k ∧ pub.WellFormed tr ∧
      (pub.label tr).CanFlow Label.pub tr.erase
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h sec pub hm
    obtain ⟨k, hu, hwf, hl, hpw, hp⟩ := h sec pub hm
    exact ⟨k, hu, Bytes.WellFormed.mono sec tr1 tr2 hle hwf,
      by rw [← Bytes.label.mono sec tr1 tr2 hle hwf]; exact hl, Bytes.WellFormed.mono pub tr1 tr2 hle hpw,
      by rw [← Bytes.label.mono pub tr1 tr2 hle hpw]
         exact fun trL hle' hc => hp trL (Trace.le_trans _ _ _ (Trace.erase.mono tr1 tr2 hle) hle') hc⟩
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Key k => k.Invariant tr ∧ k.label tr = keyLabel k ∧ k.HasUsage (keyUsage k) tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Key k => exact lift3 hle h

/-- `Secret(sec, key)`: `sec` has the label of `key`, or `key` is corrupt. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Secret sec key => (sec.Invariant tr ∧ sec.label tr = keyLabel key) ∨ (keyLabel key).IsCorrupt tr.erase
    | _ => True

#tamarin_proof_invariant

/-! ## The rules keep the invariant -/

theorem esenc (xs : List Bytes) : app sig "senc" xs = node "senc" xs := app_free sig_known rfl (by decide)

theorem setup_ok : RuleInvU Setup_Key (fun _ _ => (fun v => keyLabel v, fun v => keyUsage v)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  refine ⟨by simp [eventInv_mkInstance, Setup_Key], ?_⟩
  intro tr' hle _ _
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, by simp [Setup_Key]⟩
  intro c hc
  simp only [Setup_Key, List.mem_singleton] at hc
  subst hc
  exact h0⟩

theorem reveal_ok : RuleInv Reveal_Key (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, Reveal_Key, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hp := hprems (Prem.persistent (LFact.user (Fact.Key σ.k))) (by simp [Reveal_Key])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨hl, hlab, -⟩ := hp
  refine ⟨by simp [Reveal_Key], ?_⟩
  intro m hm
  simp only [Reveal_Key, List.mem_singleton] at hm
  subst hm
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.Rev σ.k) (by simp [Reveal_Key])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

/-- The labels of the initiator's fresh values: `sec` (the first) has the label of the key. -/
def initLabels (σ : Initiator.Vars) (i : Nat) : (Bytes → Label) × Usage :=
  if i = 0 then (fun _ => keyLabel σ.k, Usage.nothing) else (fun _ => Label.pub, Usage.nothing)

theorem init_ok : RuleInv Initiator initLabels := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  refine ⟨by simp [eventInv_mkInstance, Initiator, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Key σ.k))) (by simp [Initiator])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hki, hkl, hku⟩ := lift3 hle h1
  have h0 := lift3 hle (hfr 0 (by decide))
  simp only [initLabels, ↓reduceIte] at h0
  obtain ⟨hsi, hsl, -⟩ := h0
  have h1' := lift3 hle (hfr 1 (by decide))
  simp only [initLabels, show (1 : Nat) ≠ 0 from by decide, ↓reduceIte] at h1'
  have hpub : fr[1].Publishable tr' := ⟨h1'.1, by rw [h1'.2.1]; exact Label.canFlow_refl _ _⟩
  have hm : ⟪fr[0], fr[1]⟫.Invariant tr' :=
    tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hsi, hpub.1⟩)
  have hout : (node "senc" [⟪fr[0], fr[1]⟫, σ.k]).Publishable tr' := by
    refine senc_publishable hm hki ?_
    rcases hku with hu | hu
    · refine .inl ⟨?_, ?_⟩
      · refine tuple_canFlow sig_known rfl (by simp) ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨by rw [hsl, hkl]; exact Label.canFlow_refl _ _, publishable_canFlow hpub _⟩
      · intro sec pub he
        have := tuple_inj sig_known rfl (by simp) he
        simp only [List.cons.injEq, and_true] at this
        obtain ⟨rfl, rfl⟩ := this
        exact ⟨σ.k, hu, Bytes.wellFormed_of_invariant _ _ hsi, hsl,
          Bytes.wellFormed_of_invariant _ _ hpub.1, hpub.2⟩
    · -- the key is publishable, and so is `sec`, which has its label
      have hsp : fr[0].Publishable tr' := ⟨hsi, by rw [hsl, ← hkl]; exact hu⟩
      refine .inr ⟨tuple_publishable sig_known rfl (by simp) ?_, ⟨hki, hu⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hsp, hpub⟩
  refine ⟨by simp [Initiator], ?_⟩
  intro o ho
  simp only [Initiator, List.mem_singleton] at ho
  subst ho
  (try dsimp only [Initiator.msg, Initiator.pub, Initiator.sec]; rw [esenc])
  exact hout⟩

theorem resp_ok : RuleInv Responder (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Key σ.key))) (by simp [Responder])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hki, hkl, hku⟩ := h1
  have h2 := hprems (Prem.linear (LFact.In senc(⟪σ.sec, σ.pub⟫, σ.key)))
    (by simp [Responder])
  simp only [Prem.fact, stateInv_In, esenc] at h2
  obtain ⟨hmi, henc⟩ := senc_inv h2
  have hsi : σ.sec.Invariant tr := tuple_args_Invariant sig_known rfl hmi σ.sec (by simp)
  have hcor : (σ.key.label tr).CanFlow Label.pub tr.erase → (keyLabel σ.key).IsCorrupt tr.erase := fun h =>
    corrupt_of_canFlow (by rw [← hkl]; exact h)
  have key : (σ.sec.label tr = keyLabel σ.key ∨ (keyLabel σ.key).IsCorrupt tr.erase) ∧
      σ.pub.Publishable tr := by
    rcases henc with ⟨-, hp⟩ | ⟨hmp, hkp⟩
    · obtain ⟨k, hu, -, hl, -, hpub⟩ := hp σ.sec σ.pub rfl
      refine ⟨?_, tuple_args_Invariant sig_known rfl hmi σ.pub (by simp), hpub⟩
      rcases hku with hu' | hu'
      · rw [hu'] at hu
        obtain rfl := keyUsage_inj hu
        exact .inl hl
      · exact .inr (hcor hu')
    · exact ⟨.inr (hcor hkp.2), tuple_args_publishable sig_known rfl hmp (by simp) σ.pub (by simp)⟩
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Responder, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · trivial
    · rcases key.1 with hl | hc
      · exact .inl ⟨hsi, hl⟩
      · exact .inr hc
  intro tr' hle _ _
  refine ⟨by simp [Responder], ?_⟩
  intro o ho
  simp only [Responder, List.mem_singleton] at ho
  subst ho
  exact Bytes.Publishable.mono_fast _ tr tr' hle key.2⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvU r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl
  · exact ⟨_, setup_ok⟩
  · exact ⟨_, reveal_ok.toU⟩
  · exact ⟨_, init_ok.toU⟩
  · exact ⟨_, resp_ok.toU⟩

/-! ## The lemma -/

/-- **`Responder_secrecy`**, proven with Bob DyLean's methodology: `K(sec)` makes `sec`
    publishable, so its label, the key's, is corrupt: `Rev(key)` is logged. -/
theorem Responder_secrecy_proof : Responder_secrecy := by
  intro tr h _ _ sec key i j ⟨hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  change (_ ∧ _) ∨ _ at hev
  rw [Trace.erase_prefix] at hev
  rcases hev with ⟨hmi, hml⟩ | ⟨q, hq⟩
  · obtain ⟨rk, hrk, hmk⟩ := hj
    have hkp : sec.Publishable (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rk j trP hinv hrk _ hmk
    have e1 := Bytes.label.mono sec _ _ (Trace.prefix_le trP i)
      (Bytes.wellFormed_of_invariant sec _ hmi)
    have e2 := Bytes.label.mono sec _ _ (Trace.prefix_le trP j)
      (Bytes.wellFormed_of_invariant sec _ hkp.1)
    have hflow := hkp.2
    rw [e2, ← e1, hml] at hflow
    exact hflow trP.erase (Trace.erase.mono _ _ (Trace.prefix_le trP j)) (Label.isCorrupt_pub _)
  · exact ⟨q, (actionAt_prefix hq).2⟩

end Minimal_Typing_Example

