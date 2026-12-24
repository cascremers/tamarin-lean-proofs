/-
  The lemmas `secrecy`, `noninjectiveagreement_A` and
  `noninjectiveagreement_B` of `examples/features/auto-sources/spore/Lowe_AS_Concrete_RPC.spthy`
  (BAN concrete Andrew Secure RPC with Lowe's fix: `B`'s name in the second message), proven
  with DyLean's methodology, without hypotheses.

  The theory's equation `pred(succ(x)) = x` makes `succ` a transparent constructor (`Role.transp`).
  The labels, usages and predicates (`secrecy` as for `AS_Concrete_RPC`, `Distribution/examples/features/auto_sources/spore/AS_Concrete_RPC/Proofs.lean`):
  * the long-term key `sk` of `A` and `B` has the symmetric label `keyLabel A B`, corrupt once
    `Reveal(A, B)` or `Reveal(B, A)` is logged, and the usage `keyUsage A B sk`, which names the
    key itself (a usage that depends on the fresh value, `RuleInvU`);
  * `B`'s session key `kabp` for `x` under `sk` has the label `keyLabel x B` and the usage
    `kabpUsage x B sk`;
  * the encryption predicate: an encrypted `<'2', na, k, B'>` under a key with the usage
    `keyUsage X Y s` was made by `B'` for its peer `x` (`{x, B'} = {X, Y}`) after
    `Running_B(x, B', <'A', 'B', s, k>)`, and `k` has the label `keyLabel X Y` and the usage
    `kabpUsage x B' s`; an encrypted `<'3', na>` under a key with the usage `kabpUsage x B s` was
    made after `Running_A(x, B, <'A', 'B', s, na>)`.
  `A` decrypts the second message under its `sk` with `B`, whose usage names `sk`: the session
  key is `B`'s for `A` under `sk`; `B` decrypts the third message under its `kabp`.
-/
import Distribution.examples.features.auto_sources.spore.Lowe_AS_Concrete_RPC.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.TraceInvU

open DY Tamarin
open Tamarin.Notation

namespace LoweBanConcreteAndrewSecureRPC

#tamarin_proof_traces

/-! ## Labels, usages and predicates -/

/-- Corrupt once `Reveal(X, Y)` is logged. -/
def revLabel (X Y : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.Reveal X Y))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

/-- The long-term key of `A` and `B`. -/
def keyLabel (A B : Bytes) : Label := (revLabel A B).join (revLabel B A)

theorem keyLabel_comm (A B : Bytes) : keyLabel A B = keyLabel B A := Label.join_comm _ _

/-- The usage of the long-term key `s` of `X` and `Y`, which names it. -/
def keyUsage (X Y s : Bytes) : Usage :=
  { type := "LoweRpcKey", tag := "", data := some (node "pair" [X, node "pair" [Y, s]]) }

/-- The usage of `B`'s session key for `x` under the long-term key `s`. -/
def kabpUsage (x B s : Bytes) : Usage :=
  { type := "LoweRpcKabp", tag := "", data := some (node "pair" [x, node "pair" [B, s]]) }

theorem keyUsage_inj {X Y s X' Y' s' : Bytes} (h : keyUsage X Y s = keyUsage X' Y' s') :
    X = X' ∧ Y = Y' ∧ s = s' := by
  simp only [keyUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h
  have h1 := (node_inj h).2
  simp only [List.cons.injEq, and_true] at h1
  have h2 := (node_inj h1.2).2
  simp only [List.cons.injEq, and_true] at h2
  exact ⟨h1.1, h2.1, h2.2⟩

theorem kabpUsage_inj {x B s x' B' s' : Bytes} (h : kabpUsage x B s = kabpUsage x' B' s') :
    x = x' ∧ B = B' ∧ s = s' := by
  simp only [kabpUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h
  have h1 := (node_inj h).2
  simp only [List.cons.injEq, and_true] at h1
  have h2 := (node_inj h1.2).2
  simp only [List.cons.injEq, and_true] at h2
  exact ⟨h1.1, h2.1, h2.2⟩

instance preds : AppPreds where
  encPred u m tr :=
    (∀ na k B', m = ⟪pub "2", na, k, B'⟫ →
      ∃ X Y s x, u = keyUsage X Y s ∧ k.WellFormed tr ∧ k.label tr = keyLabel X Y ∧
        ((x = X ∧ B' = Y) ∨ (x = Y ∧ B' = X)) ∧ k.HasUsage (kabpUsage x B' s) tr ∧
        ∃ i, ActionAt tr.erase i (LAction.user (Action.Running_B x B' ⟪pub "A", pub "B", s, k⟫))) ∧
    (∀ na, m = ⟪pub "3", na⟫ → ∀ x B s, u = kabpUsage x B s →
      ∃ i, ActionAt tr.erase i (LAction.user (Action.Running_A x B ⟪pub "A", pub "B", s, na⟫)))
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h
    refine ⟨fun na k B' hm => ?_, fun na hm x B s hu => ?_⟩
    · obtain ⟨X, Y, s, x, hu, hwf, hl, hx, hku, i, hi⟩ := h.1 na k B' hm
      exact ⟨X, Y, s, x, hu, Bytes.WellFormed.mono k tr1 tr2 hle hwf,
        by rw [← Bytes.label.mono k tr1 tr2 hle hwf]; exact hl, hx, Bytes.HasUsage.mono _ _ tr1 tr2 hwf hle hku,
        i, actionAt_later (Trace.erase.mono tr1 tr2 hle) hi⟩
    · obtain ⟨i, hi⟩ := h.2 na hm x B s hu
      exact ⟨i, actionAt_later (Trace.erase.mono tr1 tr2 hle) hi⟩
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Key X Y k => k.Invariant tr ∧ k.label tr = keyLabel X Y ∧
        (k.HasUsage (keyUsage X Y k) tr ∨ k.HasUsage (keyUsage Y X k) tr)
    | .StateASend A B sk na => na.Publishable tr ∧
        ∃ i, ActionAt tr.erase i (LAction.user (Action.Running_A A B ⟪pub "A", pub "B", sk, na⟫))
    | .StateB x B sk _ kabp => kabp.Invariant tr ∧ kabp.label tr = keyLabel x B ∧
        kabp.HasUsage (kabpUsage x B sk) tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Key X Y k =>
      obtain ⟨hi, hl, hu | hu⟩ := h
      · obtain ⟨a, b, c⟩ := lift3 hle ⟨hi, hl, hu⟩; exact ⟨a, b, .inl c⟩
      · obtain ⟨a, b, c⟩ := lift3 hle ⟨hi, hl, hu⟩; exact ⟨a, b, .inr c⟩
    | StateASend A B sk na =>
      obtain ⟨hp, i, hi⟩ := h
      exact ⟨Bytes.Publishable.mono_fast na tr1 tr2 hle hp, i, actionAt_later (Trace.erase.mono tr1 tr2 hle) hi⟩
    | StateB x B sk na kabp => exact lift3 hle h
    | _ => trivial

/-- `Secret(A, B, m)`: `m` has the label of the long-term key of `A` and `B`, or that key is
    corrupt. `Reveal(X, Y)` comes with `Reveal(Y, X)`. `Commit_A(A, B, t)`: `B` ran with `A` and
    `t`, or their key is corrupt; `Commit_B(x, B, t)`: `x` ran with `B` and `t`, or their key is
    corrupt. -/
instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Secret A B m => (m.Invariant tr ∧ m.label tr = keyLabel A B) ∨ (keyLabel A B).IsCorrupt tr.erase
    | .Reveal X Y => LAction.user (Action.Reveal Y X) ∈ acts
    | .Commit_A A B t =>
      (∃ j, ActionAt tr.erase j (LAction.user (Action.Running_B A B t))) ∨ (keyLabel A B).IsCorrupt tr.erase
    | .Commit_B A B t =>
      (∃ j, ActionAt tr.erase j (LAction.user (Action.Running_A A B t))) ∨ (keyLabel A B).IsCorrupt tr.erase
    | _ => True

#tamarin_proof_invariant

/-! ## The rules keep the invariant -/

theorem esenc (xs : List Bytes) : app sig "senc" xs = node "senc" xs := app_free sig_known rfl (by decide)

/-- The tags `'2'` and `'3'` differ. -/
theorem two_ne_three {na na' k B : Bytes} (he : ⟪pub "3", na⟫ = ⟪pub "2", na', k, B⟫) : False := by
  rw [tuple_cons sig_known rfl, tuple_cons sig_known rfl] at he
  have := (node_inj he).2
  simp only [List.cons.injEq] at this
  exact absurd (pub_eq_pub.1 this.1) (by decide)

/-- A tuple whose label flows to `pub` has components whose labels do. -/
theorem tuple_canFlow_pub {tr : ProofTrace} {xs : List Bytes}
    (h : ((tuple sig xs).label tr).CanFlow Label.pub tr.erase) : ∀ a ∈ xs, (a.label tr).CanFlow Label.pub tr.erase :=
  fun a ha trL hle hp => tuple_corrupt sig_known rfl (h trL hle hp) a ha

theorem create_ok :
    RuleInvU Create_Key (fun σ _ => (fun _ => keyLabel σ.A σ.B, fun v => keyUsage σ.A σ.B v)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  have h0 := hfr 0 (by decide)
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Create_Key, List.mem_singleton] at ha
    subst ha
    exact .inl ⟨h0.1, h0.2.1⟩
  intro tr' hle _ _
  obtain ⟨hi, hl, hu⟩ := lift3 hle h0
  refine ⟨?_, by simp [Create_Key]⟩
  intro c hc
  simp only [Create_Key, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨hi, hl, .inl hu⟩
  · exact ⟨hi, hl.trans (keyLabel_comm _ _), .inr hu⟩⟩

theorem reveal_ok : RuleInv Reveal_sk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Reveal_sk, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · show LAction.user (Action.Reveal σ.B σ.A) ∈ _
      simp [Reveal_sk]
    · show LAction.user (Action.Reveal σ.A σ.B) ∈ _
      simp [Reveal_sk]
  intro tr' hle _ hlog
  have hp := hprems (Prem.persistent (LFact.user (Fact.Key σ.A σ.B σ.sk))) (by simp [Reveal_sk])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨hl, hlab, -⟩ := hp
  refine ⟨by simp [Reveal_sk], ?_⟩
  intro m hm
  simp only [Reveal_sk, List.mem_singleton] at hm
  subst hm
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.Reveal σ.A σ.B) (by simp [Reveal_sk])
  intro trL hleL _
  simp only [keyLabel, Label.isCorrupt_join]
  exact .inl ⟨i, actionAt_later hleL hi⟩⟩

theorem a1_ok : RuleInv A_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ _
  obtain ⟨hA, -, -⟩ := hwf
  refine ⟨by simp [eventInv_mkInstance, A_1, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have h0 := lift3 hle (hfr 0 (by decide))
  have hna : fr[0].Publishable tr' := ⟨h0.1, by rw [h0.2.1]; exact Label.canFlow_refl _ _⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [A_1, List.mem_singleton] at hc
    subst hc
    exact ⟨hna, actionAt_of_logged hlog (by simp [A_1])⟩
  intro o ho
  simp only [A_1, List.mem_singleton] at ho
  subst ho
  refine tuple_publishable sig_known rfl (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨pub_publishable _ _, isPub_publishable hA tr', hna⟩⟩

theorem b1_ok : RuleInv B_1 (fun σ _ => (fun _ => keyLabel σ.x σ.B, kabpUsage σ.x σ.B σ.sk)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  obtain ⟨-, -, hB, -⟩ := hwf
  have h0 := hfr 0 (by decide)
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [B_1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact .inl ⟨h0.1, h0.2.1⟩
    · trivial
  intro tr' hle _ hlog
  have h1 := hprems (Prem.linear (LFact.In ⟪pub "1", σ.x, σ.na⟫)) (by simp [B_1])
  simp only [Prem.fact, stateInv_In] at h1
  have hna := Bytes.Publishable.mono_fast _ tr tr' hle
    (tuple_args_publishable sig_known rfl h1 (by simp) σ.na (by simp))
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Key σ.x σ.B σ.sk))) (by simp [B_1])
  simp only [Prem.fact, stateInv_user] at h2
  obtain ⟨hki, hkl, hku⟩ := h2
  have hk : σ.sk.Invariant tr' ∧ σ.sk.label tr' = keyLabel σ.x σ.B ∧
      (σ.sk.HasUsage (keyUsage σ.x σ.B σ.sk) tr' ∨ σ.sk.HasUsage (keyUsage σ.B σ.x σ.sk) tr') := by
    rcases hku with hu | hu
    · obtain ⟨a, b, c⟩ := lift3 hle ⟨hki, hkl, hu⟩; exact ⟨a, b, .inl c⟩
    · obtain ⟨a, b, c⟩ := lift3 hle ⟨hki, hkl, hu⟩; exact ⟨a, b, .inr c⟩
  obtain ⟨hki', hkl', hku'⟩ := hk
  obtain ⟨hYi, hYl, hYu⟩ := lift3 hle h0
  have hrun := actionAt_of_logged hlog
    (a := Action.Running_B σ.x σ.B ⟪pub "A", pub "B", σ.sk, fr[0]⟫)
    (by simp only [B_1, List.mem_cons]; exact .inr (.inl rfl))
  have hm : ⟪pub "2", σ.na, fr[0], σ.B⟫.Invariant tr' :=
    tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(pub_publishable _ _).1, hna.1, hYi, (isPub_publishable hB tr').1⟩)
  have hflow : (⟪pub "2", σ.na, fr[0], σ.B⟫.label tr').CanFlow (σ.sk.label tr') tr'.erase := by
    refine tuple_canFlow sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨publishable_canFlow (pub_publishable _ _) _, publishable_canFlow hna _,
      by rw [hYl, hkl']; exact Label.canFlow_refl _ _, publishable_canFlow (isPub_publishable hB tr') _⟩
  have hpred : ∀ X Y, σ.sk.usage tr' = keyUsage X Y σ.sk → fr[0].label tr' = keyLabel X Y →
      ((σ.x = X ∧ σ.B = Y) ∨ (σ.x = Y ∧ σ.B = X)) →
      AppPreds.encPred (σ.sk.usage tr') ⟪pub "2", σ.na, fr[0], σ.B⟫ tr' := by
    intro X Y hu hl hx
    refine ⟨fun na k B' he => ?_, fun na he => (two_ne_three he.symm).elim⟩
    have := tuple_inj sig_known rfl (by simp) he
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨-, -, rfl, rfl⟩ := this
    exact ⟨X, Y, σ.sk, σ.x, hu, Bytes.wellFormed_of_invariant _ _ hYi, hl, hx, hYu, hrun⟩
  have hYp : (σ.sk.label tr').CanFlow Label.pub tr'.erase → fr[0].Publishable tr' := fun h =>
    ⟨hYi, by rw [hYl, ← hkl']; exact h⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [B_1, List.mem_singleton] at hc
    subst hc
    exact ⟨hYi, hYl, hYu⟩
  intro o ho
  simp only [B_1, List.mem_singleton] at ho
  subst ho
  rw [esenc]
  refine senc_publishable hm hki' ?_
  have hpubcase : (σ.sk.label tr').CanFlow Label.pub tr'.erase →
      ⟪pub "2", σ.na, fr[0], σ.B⟫.Publishable tr' ∧ σ.sk.Publishable tr' := fun hu =>
    ⟨tuple_publishable sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, hna, hYp hu, isPub_publishable hB tr'⟩), ⟨hki', hu⟩⟩
  rcases hku' with (hu | hu) | (hu | hu)
  · exact .inl ⟨hflow, hpred _ _ hu hYl (.inl ⟨rfl, rfl⟩)⟩
  · exact .inr (hpubcase hu)
  · exact .inl ⟨hflow, hpred _ _ hu (hYl.trans (keyLabel_comm _ _)) (.inr ⟨rfl, rfl⟩)⟩
  · exact .inr (hpubcase hu)⟩

/-- The peer that the second message names: with a key of `A` and `B`, `x` is `A`. -/
theorem peer_eq {A B X Y x : Bytes} (hXY : (X = A ∧ Y = B) ∨ (X = B ∧ Y = A))
    (hx : (x = X ∧ B = Y) ∨ (x = Y ∧ B = X)) : x = A := by
  rcases hXY with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact h3.trans h1
  · exact h3.trans (h2.trans (h4.trans h1))
  · exact h3.trans (h1.trans (h4.trans h2))
  · exact h3.trans h2

theorem a2_ok : RuleInv A_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Key σ.A σ.B σ.sk))) (by simp [A_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hki, hkl, hku⟩ := h1
  have h2 := hprems (Prem.linear (LFact.user (Fact.StateASend σ.A σ.B σ.sk σ.na))) (by simp [A_2])
  simp only [Prem.fact, stateInv_user] at h2
  obtain ⟨hna, hrunA⟩ := h2
  have h3 := hprems (Prem.linear (LFact.In senc(⟪pub "2", σ.na, σ.kabp, σ.B⟫, σ.sk)))
    (by simp [A_2])
  simp only [Prem.fact, stateInv_In, esenc] at h3
  obtain ⟨hmi, henc⟩ := senc_inv h3
  have hKi : σ.kabp.Invariant tr := tuple_args_Invariant sig_known rfl hmi σ.kabp (by simp)
  have hcor : (σ.sk.label tr).CanFlow Label.pub tr.erase → (keyLabel σ.A σ.B).IsCorrupt tr.erase := fun h =>
    corrupt_of_canFlow (by rw [← hkl]; exact h)
  -- the key's usage names it, unless the key is publishable
  have husage : (σ.sk.usage tr = keyUsage σ.A σ.B σ.sk ∨ σ.sk.usage tr = keyUsage σ.B σ.A σ.sk) ∨
      (σ.sk.label tr).CanFlow Label.pub tr.erase := by
    rcases hku with (hu | hu) | (hu | hu)
    · exact .inl (.inl hu)
    · exact .inr hu
    · exact .inl (.inr hu)
    · exact .inr hu
  -- what the encryption gives: an honest session key of `B` for `A` under `sk`, or a corrupt key
  have key : (σ.kabp.label tr = keyLabel σ.A σ.B ∧ σ.kabp.HasUsage (kabpUsage σ.A σ.B σ.sk) tr ∧
      ∃ j, ActionAt tr.erase j (LAction.user (Action.Running_B σ.A σ.B
        ⟪pub "A", pub "B", σ.sk, σ.kabp⟫))) ∨
      (σ.sk.label tr).CanFlow Label.pub tr.erase := by
    rcases husage with hu | hu
    · rcases henc with ⟨-, hp⟩ | ⟨-, hkp⟩
      · obtain ⟨X, Y, s, x, hXY, -, hl, hx, hku', hrun⟩ := hp.1 σ.na σ.kabp σ.B rfl
        have hXY' : ((X = σ.A ∧ Y = σ.B) ∨ (X = σ.B ∧ Y = σ.A)) ∧ s = σ.sk := by
          rcases hu with hu | hu
          · obtain ⟨h1, h2, h3⟩ := keyUsage_inj (hXY.symm.trans hu); exact ⟨.inl ⟨h1, h2⟩, h3⟩
          · obtain ⟨h1, h2, h3⟩ := keyUsage_inj (hXY.symm.trans hu); exact ⟨.inr ⟨h1, h2⟩, h3⟩
        obtain ⟨hXY'', rfl⟩ := hXY'
        obtain rfl := peer_eq hXY'' hx
        refine .inl ⟨?_, hku', hrun⟩
        rcases hXY'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hl
        · exact hl.trans (keyLabel_comm _ _)
      · exact .inr hkp.2
    · exact .inr hu
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rcases key with ⟨hl, -⟩ | hc
      · exact .inl ⟨hKi, hl⟩
      · exact .inr (hcor hc)
    · rcases key with ⟨-, -, hrun⟩ | hc
      · exact .inl hrun
      · exact .inr (hcor hc)
  intro tr' hle _ _
  have hna' := Bytes.Publishable.mono_fast _ tr tr' hle hna
  have hKi' := Bytes.Invariant.mono_fast _ tr tr' hle hKi
  have hm : ⟪pub "3", σ.na⟫.Publishable tr' :=
    tuple_publishable sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, hna'⟩)
  -- `kabp` is publishable once `sk` is
  have hKpub : (σ.sk.label tr).CanFlow Label.pub tr.erase → σ.kabp.Publishable tr := by
    intro hu
    rcases henc with ⟨hf, -⟩ | ⟨hmp, -⟩
    · exact ⟨hKi, tuple_canFlow_pub (Label.canFlow_trans _ _ _ _ hf hu) σ.kabp (by simp)⟩
    · exact tuple_args_publishable sig_known rfl hmp (by simp) σ.kabp (by simp)
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [A_2, List.mem_singleton] at hc
    subst hc
    trivial
  intro o ho
  simp only [A_2, List.mem_singleton] at ho
  subst ho
  rw [esenc]
  refine senc_publishable hm.1 hKi' ?_
  rcases key with ⟨hl, hKu, -⟩ | hc
  · have hKu' := Bytes.HasUsage.mono _ _ tr tr' (Bytes.wellFormed_of_invariant _ _ hKi) hle hKu
    rcases hKu' with hu | hu
    · refine .inl ⟨publishable_canFlow hm _, fun na k B' he => (two_ne_three he).elim, fun na he x B s hxs => ?_⟩
      have := tuple_inj sig_known rfl (by simp) he
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨-, rfl⟩ := this
      obtain ⟨rfl, rfl, rfl⟩ := kabpUsage_inj (hu.symm.trans hxs)
      obtain ⟨i, hi⟩ := hrunA
      exact ⟨i, actionAt_later (Trace.erase.mono tr tr' hle) hi⟩
    · exact .inr ⟨hm, ⟨hKi', hu⟩⟩
  · exact .inr ⟨hm, Bytes.Publishable.mono_fast _ tr tr' hle (hKpub hc)⟩⟩

theorem b2_ok : RuleInv B_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.StateB σ.x σ.B σ.sk σ.na σ.kabp))) (by simp [B_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hKi, hKl, hKu⟩ := h1
  have h2 := hprems (Prem.linear (LFact.In senc(⟪pub "3", σ.na⟫, σ.kabp)))
    (by simp [B_2])
  simp only [Prem.fact, stateInv_In, esenc] at h2
  obtain ⟨-, henc⟩ := senc_inv h2
  have hcor : (σ.kabp.label tr).CanFlow Label.pub tr.erase → (keyLabel σ.x σ.B).IsCorrupt tr.erase := fun h =>
    corrupt_of_canFlow (by rw [← hKl]; exact h)
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [B_2, List.mem_singleton] at ha
    subst ha
    rcases henc with ⟨-, hp⟩ | ⟨-, hkp⟩
    · rcases hKu with hu | hu
      · exact .inl (hp.2 σ.na rfl σ.x σ.B σ.sk hu)
      · exact .inr (hcor hu)
    · exact .inr (hcor hkp.2)
  intro tr' hle _ _
  have h0 := lift3 hle (hfr 0 (by decide))
  have hnb : fr[0].Publishable tr' := ⟨h0.1, by rw [h0.2.1]; exact Label.canFlow_refl _ _⟩
  refine ⟨by simp [B_2], ?_⟩
  intro o ho
  simp only [B_2, List.mem_singleton] at ho
  subst ho
  refine tuple_publishable sig_known rfl (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨pub_publishable _ _, hnb⟩⟩

theorem a3_ok : RuleInv A_3 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, A_3], fun _ _ _ _ => ⟨by simp [A_3], by simp [A_3]⟩⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvU r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, create_ok⟩
  · exact ⟨_, reveal_ok.toU⟩
  · exact ⟨_, a1_ok.toU⟩
  · exact ⟨_, b1_ok.toU⟩
  · exact ⟨_, a2_ok.toU⟩
  · exact ⟨_, b2_ok.toU⟩
  · exact ⟨_, a3_ok.toU⟩

/-! ## The lemmas -/

/-- `Reveal(B, A)` comes with `Reveal(A, B)`. -/
theorem reveal_both {trP : ProofTrace} (hinv : trP.Invariant) {A B : Bytes} {q : Nat}
    (h : ActionAt trP.erase q (LAction.user (Action.Reveal B A))) :
    ActionAt trP.erase q (LAction.user (Action.Reveal A B)) := by
  obtain ⟨ri, hri, hmem⟩ := h
  have hev := Trace.eventInv_of_eventLoggedAt ri q trP hinv hri _ hmem
  exact ⟨ri, hri, hev⟩

/-- A corrupt key of `A` and `B`: `Reveal(A, B)` is logged. -/
theorem reveal_of_corrupt {trP : ProofTrace} (hinv : trP.Invariant) {A B : Bytes} {i : Nat}
    (h : (keyLabel A B).IsCorrupt (trP.prefix i).erase) : ∃ r, ActionAt trP.erase r (LAction.user (Action.Reveal A B)) := by
  rw [Trace.erase_prefix] at h
  simp only [keyLabel, Label.isCorrupt_join] at h
  rcases h with ⟨q, hq⟩ | ⟨q, hq⟩
  · exact ⟨q, (actionAt_prefix hq).2⟩
  · exact ⟨q, reveal_both hinv (actionAt_prefix hq).2⟩

/-- **`secrecy`**, proven with DyLean's methodology: `K(m)` makes `m` publishable, so the
    long-term key of `A` and `B` is corrupt: `Reveal(A, B)` or `Reveal(B, A)`, which come
    together. -/
theorem secrecy_proof : secrecy := by
  intro tr h _ _ ⟨A, B, m, i, j, hi, hj, hno⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  have hcor : (keyLabel A B).IsCorrupt trP.erase → False := by
    intro hc
    simp only [keyLabel, Label.isCorrupt_join] at hc
    rcases hc with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact hno ⟨q, hq⟩
    · exact hno ⟨q, reveal_both hinv hq⟩
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  change (_ ∧ _) ∨ _ at hev
  rcases hev with ⟨hmi, hml⟩ | hc
  · obtain ⟨rk, hrk, hmk⟩ := hj
    have hkp : m.Publishable (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rk j trP hinv hrk _ hmk
    have e1 := Bytes.label.mono m _ _ (Trace.prefix_le trP i) (Bytes.wellFormed_of_invariant m _ hmi)
    have e2 := Bytes.label.mono m _ _ (Trace.prefix_le trP j)
      (Bytes.wellFormed_of_invariant m _ hkp.1)
    have hflow := hkp.2
    rw [e2, ← e1, hml] at hflow
    exact hcor (hflow trP.erase (Trace.erase.mono _ _ (Trace.prefix_le trP j)) (Label.isCorrupt_pub _))
  · obtain ⟨r, hr⟩ := reveal_of_corrupt hinv hc
    exact hno ⟨r, hr⟩

/-- **`noninjectiveagreement_A`**, proven with DyLean's methodology. -/
theorem noninjectiveagreement_A_proof : noninjectiveagreement_A := by
  intro tr h _ _ A B t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  change (∃ j, _) ∨ _ at hev
  rcases hev with ⟨j, hj⟩ | hc
  · rw [Trace.erase_prefix] at hj
    obtain ⟨hlt, hj'⟩ := actionAt_prefix hj
    exact .inl ⟨j, hj', hlt⟩
  · exact .inr (reveal_of_corrupt hinv hc)

/-- **`noninjectiveagreement_B`**, proven with DyLean's methodology. -/
theorem noninjectiveagreement_B_proof : noninjectiveagreement_B := by
  intro tr h _ _ A B t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  change (∃ j, _) ∨ _ at hev
  rcases hev with ⟨j, hj⟩ | hc
  · rw [Trace.erase_prefix] at hj
    obtain ⟨hlt, hj'⟩ := actionAt_prefix hj
    exact .inl ⟨j, hj', hlt⟩
  · exact .inr (reveal_of_corrupt hinv hc)

end LoweBanConcreteAndrewSecureRPC

