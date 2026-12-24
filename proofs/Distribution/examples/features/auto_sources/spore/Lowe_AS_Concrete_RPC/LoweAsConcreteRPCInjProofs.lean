/-
  Design document §16 (D70): the lemmas `injectiveagreement_A` and `injectiveagreement_B` of
  `examples/features/auto-sources/spore/Lowe_AS_Concrete_RPC.spthy` (BAN concrete Andrew Secure
  RPC with Lowe's fix), proven with Bob DyLean's methodology, without hypotheses. The labels are
  those of `Distribution/examples/features/auto_sources/spore/Lowe_AS_Concrete_RPC/LoweAsConcreteRPCProofs.lean` (the non-injective agreements), with a
  finer usage of `B`'s session key: `kabpUsage x B s na k` also names the nonce `na` of the first
  message and the key `k` itself. Injectivity comes from the entries of the trace (the origin
  lemmas and `stored_inv`, which gives the invariant of a stored fact):
  * `A`'s commit consumes the linear `StateASend(…, na)` of its fresh `na` and received the second
    message under `sk` with `kabp`, whose usage then names `na`; two commits on the same `kabp`
    name the same `na`, so they consume the same fact;
  * `B`'s commit consumes `StateB(…, kabp)` of its fresh `kabp`; the third message under `kabp` was
    made by `A` after its commit on `kabp` (the encryption predicate), and that commit's `na` is
    the one in `kabp`'s usage; two commits of `B` on the same `na` lead to `A`'s one commit for
    `na` and hence to the same `kabp`.
  (Built separately because `Distribution/examples/features/auto_sources/spore/Lowe_AS_Concrete_RPC/LoweAsConcreteRPCProofs.lean` sets up the same theory.)

  The original description of the labels:

  The theory's equation `pred(succ(x)) = x` makes `succ` a transparent constructor (`Role.transp`).
  The labels, usages and predicates (`secrecy` as for `AS_Concrete_RPC`, `AsConcreteRPCProofs`):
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
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace LoweBanConcreteAndrewSecureRPC

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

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

/-- The usage of `B`'s session key `k` for `x` under the long-term key `s`, for the nonce `na`. -/
def kabpUsage (x B s na k : Bytes) : Usage :=
  { type := "LoweRpcKabp", tag := "", data := some (node "pair" [x, node "pair" [B, node "pair" [s, node "pair" [na, k]]]]) }

theorem keyUsage_inj {X Y s X' Y' s' : Bytes} (h : keyUsage X Y s = keyUsage X' Y' s') :
    X = X' ∧ Y = Y' ∧ s = s' := by
  simp only [keyUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h
  have h1 := (node_inj h).2
  simp only [List.cons.injEq, and_true] at h1
  have h2 := (node_inj h1.2).2
  simp only [List.cons.injEq, and_true] at h2
  exact ⟨h1.1, h2.1, h2.2⟩

theorem kabpUsage_inj {x B s na k x' B' s' na' k' : Bytes} (h : kabpUsage x B s na k = kabpUsage x' B' s' na' k') :
    x = x' ∧ B = B' ∧ s = s' ∧ na = na' ∧ k = k' := by
  simp only [kabpUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h
  have h1 := (node_inj h).2
  simp only [List.cons.injEq, and_true] at h1
  have h2 := (node_inj h1.2).2
  simp only [List.cons.injEq, and_true] at h2
  have h3 := (node_inj h2.2).2
  simp only [List.cons.injEq, and_true] at h3
  have h4 := (node_inj h3.2).2
  simp only [List.cons.injEq, and_true] at h4
  exact ⟨h1.1, h2.1, h3.1, h4.1, h4.2⟩

instance preds : AppPreds where
  encPred u m tr :=
    (∀ na k B', m = ⟪pub "2", na, k, B'⟫ →
      ∃ X Y s x, u = keyUsage X Y s ∧ k.WellFormed tr ∧ k.label tr = keyLabel X Y ∧
        ((x = X ∧ B' = Y) ∨ (x = Y ∧ B' = X)) ∧ k.HasUsage (kabpUsage x B' s na k) tr ∧
        ∃ i, ActionAt tr.erase i (LAction.user (Action.Running_B x B' ⟪pub "A", pub "B", s, k⟫))) ∧
    (∀ na, m = ⟪pub "3", na⟫ → ∀ x B s na0 k0, u = kabpUsage x B s na0 k0 → na = na0 ∧
      (∃ i, ActionAt tr.erase i (LAction.user (Action.Running_A x B ⟪pub "A", pub "B", s, na⟫))) ∧
      ∃ j, ActionAt tr.erase j (LAction.user (Action.Commit_A x B ⟪pub "A", pub "B", s, k0⟫)))
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h
    refine ⟨fun na k B' hm => ?_, fun na hm x B s na0 k0 hu => ?_⟩
    · obtain ⟨X, Y, s, x, hu, hwf, hl, hx, hku, i, hi⟩ := h.1 na k B' hm
      exact ⟨X, Y, s, x, hu, Bytes.WellFormed.mono k tr1 tr2 hle hwf,
        by rw [← Bytes.label.mono k tr1 tr2 hle hwf]; exact hl, hx, Bytes.HasUsage.mono _ _ tr1 tr2 hwf hle hku,
        i, actionAt_later (Trace.erase.mono tr1 tr2 hle) hi⟩
    · obtain ⟨he, ⟨i, hi⟩, j, hj⟩ := h.2 na hm x B s _ _ hu
      exact ⟨he, ⟨i, actionAt_later (Trace.erase.mono tr1 tr2 hle) hi⟩, j, actionAt_later (Trace.erase.mono tr1 tr2 hle) hj⟩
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
    | .StateB x B sk na kabp => kabp.Invariant tr ∧ kabp.label tr = keyLabel x B ∧
        kabp.HasUsage (kabpUsage x B sk na kabp) tr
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

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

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

theorem b1_ok : RuleInvU B_1 (fun σ _ => (fun _ => keyLabel σ.x σ.B, fun v => kabpUsage σ.x σ.B σ.sk σ.na v)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ _ hprems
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
  have hrun : ∃ i, ActionAt tr'.erase i (LAction.user (Action.Running_B σ.x σ.B ⟪pub "A", pub "B", σ.sk, fr[0]⟫)) :=
    ⟨tr.length, actionAt_of_loggedAt hlog (by simp [B_1] <;> rfl)⟩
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
    obtain ⟨-, rfl, rfl, rfl⟩ := this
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
  have key : (σ.kabp.label tr = keyLabel σ.A σ.B ∧ σ.kabp.HasUsage (kabpUsage σ.A σ.B σ.sk σ.na σ.kabp) tr ∧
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
  intro tr' hle _ hlog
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
    · refine .inl ⟨publishable_canFlow hm _, fun na k B' he => (two_ne_three he).elim,
        fun na he x B s na0 k0 hxs => ?_⟩
      have := tuple_inj sig_known rfl (by simp) he
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨-, rfl⟩ := this
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := kabpUsage_inj (hu.symm.trans hxs)
      obtain ⟨i, hi⟩ := hrunA
      refine ⟨rfl, ⟨i, actionAt_later (Trace.erase.mono tr tr' hle) hi⟩, ?_⟩
      exact actionAt_of_logged hlog (by simp [A_2])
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
      · exact .inl (hp.2 σ.na rfl σ.x σ.B σ.sk σ.na σ.kabp hu).2.1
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
  · exact ⟨_, b1_ok⟩
  · exact ⟨_, a2_ok.toU⟩
  · exact ⟨_, b2_ok.toU⟩
  · exact ⟨_, a3_ok.toU⟩


/-! ## The steps behind the commits -/

section

variable {es : List (Entry Fact Action)}

/-- A stored `StateASend(A, B, sk, na)`: from the `A_1` step whose fresh value is `na`. -/
theorem stASend_origin (hes : ReachableE rules es) {t : Nat} {A B sk na : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.StateASend A B sk na)))) :
    ∃ p, na = freshValue (p + 0) 32 ∧ t = p + A_1.nFresh + 1 + 0 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Create_Key, Reveal_sk, A_1, B_1, A_2, B_2, A_3] at hm; done)
  simp only [A_1, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Fact.StateASend.injEq] at hf
    exact ⟨pre.length, by (rw [← hf.2.2.2]; try dsimp only [A_1.na, B_1.kabp, B_2.nb, Create_Key.sk]; rw [freshVec_get _ _ 0 (by decide)]), rfl⟩

/-- A stored `StateB(x, B, sk, na, kabp)`: from the `B_1` step whose fresh value is `kabp`. -/
theorem stB_origin (hes : ReachableE rules es) {t : Nat} {x B sk na kabp : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.StateB x B sk na kabp)))) :
    ∃ p, kabp = freshValue (p + 0) 32 ∧ t = p + B_1.nFresh + 1 + 0 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Create_Key, Reveal_sk, A_1, B_1, A_2, B_2, A_3] at hm; done)
  simp only [B_1, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Fact.StateB.injEq] at hf
    exact ⟨pre.length, by (rw [← hf.2.2.2.2]; try dsimp only [A_1.na, B_1.kabp, B_2.nb, Create_Key.sk]; rw [freshVec_get _ _ 0 (by decide)]), rfl⟩

/-- `A`'s commit: an `A_2` step, with the facts it read; its only commit is this one. -/
theorem commitA_step (hes : ReachableE rules es) {x : Nat} {A B t : Bytes}
    (hx : ActionAt (build es) x (LAction.user (Action.Commit_A A B t))) :
    ∃ (σ : A_2.Vars) (ri : RuleInstance Action) (k0 k1 k2 : Nat), es[x]? = some (.ev ri) ∧ ri.linear[0]? = some k1 ∧
      A = σ.A ∧ B = σ.B ∧ t = ⟪pub "A", pub "B", σ.sk, σ.kabp⟫ ∧
      (∀ A' B' t', LAction.user (Action.Commit_A A' B' t') ∈ ri.actions → t' = t) ∧
      es[k0]? = some (.st (.user (Fact.Key σ.A σ.B σ.sk))) ∧
      es[k1]? = some (.st (.user (Fact.StateASend σ.A σ.B σ.sk σ.na))) ∧
      es[k2]? = some (.st (LFact.In senc(⟪pub "2", σ.na, σ.kabp, σ.B⟫, σ.sk))) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es x _).1 hx
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Create_Key, Reveal_sk, A_1, B_1, A_2, B_2, A_3] at hact; done)
  have hln : hs.length = 3 := by have := hstep.checks.1; simpa [A_2] using this
  match hs, hln with
  | [k0, k1, k2], _ =>
    have hf0 := (hstep.prem _ (List.getElem_mem (n := 0) (by simp [A_2]))).2
    have hf1 := (hstep.prem _ (List.getElem_mem (n := 1) (by simp [A_2]))).2
    have hf2 := (hstep.prem _ (List.getElem_mem (n := 2) (by simp [A_2]))).2
    simp only [A_2, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      List.getElem_cons_succ, Prem.fact] at hf0 hf1 hf2
    simp only [A_2, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Action.Commit_A.injEq] at hact
    obtain ⟨rfl, rfl, rfl⟩ := hact
    refine ⟨σ, _, k0, k1, k2, hri, by simp [Rule.instAt, mkInstance, A_2, Prem.isLinear], rfl, rfl, rfl, ?_, hf0, hf1, hf2⟩
    intro A' B' t' ht'
    simp [Rule.instAt, mkInstance, A_2] at ht'
    exact ht'.2.2

/-- `B`'s commit: a `B_2` step, with the facts it read. -/
theorem commitB_step (hes : ReachableE rules es) {x : Nat} {A B t : Bytes}
    (hx : ActionAt (build es) x (LAction.user (Action.Commit_B A B t))) :
    ∃ (σ : B_2.Vars) (ri : RuleInstance Action) (k0 k1 k2 : Nat), es[x]? = some (.ev ri) ∧ ri.linear[0]? = some k0 ∧
      A = σ.x ∧ B = σ.B ∧ t = ⟪pub "A", pub "B", σ.sk, σ.na⟫ ∧
      es[k0]? = some (.st (.user (Fact.StateB σ.x σ.B σ.sk σ.na σ.kabp))) ∧
      es[k1]? = some (.st (LFact.In senc(⟪pub "3", σ.na⟫, σ.kabp))) ∧
      es[k2]? = some (.st (.user (Fact.Key σ.x σ.B σ.sk))) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es x _).1 hx
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Create_Key, Reveal_sk, A_1, B_1, A_2, B_2, A_3] at hact; done)
  have hln : hs.length = 3 := by have := hstep.checks.1; simpa [B_2] using this
  match hs, hln with
  | [k0, k1, k2], _ =>
    have hf0 := (hstep.prem _ (List.getElem_mem (n := 0) (by simp [B_2]))).2
    have hf1 := (hstep.prem _ (List.getElem_mem (n := 1) (by simp [B_2]))).2
    have hf2 := (hstep.prem _ (List.getElem_mem (n := 2) (by simp [B_2]))).2
    simp only [B_2, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      List.getElem_cons_succ, Prem.fact] at hf0 hf1 hf2
    simp only [B_2, List.mem_cons, List.not_mem_nil, or_false, Action.Commit_B.injEq] at hact
    obtain ⟨rfl, rfl, rfl⟩ := hact
    exact ⟨σ, _, k0, k1, k2, hri, by simp [Rule.instAt, mkInstance, B_2, Prem.isLinear], rfl, rfl, rfl, hf0, hf1, hf2⟩

end

/-- The invariant of a stored fact, on the trace. -/
theorem stored_es {trP : ProofTrace} (hinv : trP.Invariant) {es : List (Entry Fact Action)}
    (hes : trP.erase = build es) {k : Nat} {f : Fact} (hk : es[k]? = some (.st (.user f))) : FactInv.inv f trP := by
  have h := stored_inv hinv (i := k) (f := LFact.user f) (by rw [hes, at?_build_st trace_disjoint es k, hk]; rfl)
  exact FactInv.inv_later f _ _ (Trace.prefix_le trP k) h

/-- A stored `In(m)`: `m` is publishable on the trace. -/
theorem stored_in {trP : ProofTrace} (hinv : trP.Invariant) {es : List (Entry Fact Action)}
    (hes : trP.erase = build es) {k : Nat} {m : Bytes} (hk : es[k]? = some (.st (LFact.In m))) : m.Publishable trP := by
  have h := stored_inv hinv (i := k) (f := LFact.In m) (by rw [hes, at?_build_st trace_disjoint es k, hk]; rfl)
  exact Bytes.Publishable.mono_fast m _ _ (Trace.prefix_le trP k) h

/-- The key `sk` of a `Key(A, B, sk)` fact, if its label is not corrupt, has the usage that names
    `A`, `B` (in some order) and `sk`. -/
theorem key_usage {trP : ProofTrace} {A B sk : Bytes}
    (hk : sk.Invariant trP ∧ sk.label trP = keyLabel A B ∧
      (sk.HasUsage (keyUsage A B sk) trP ∨ sk.HasUsage (keyUsage B A sk) trP))
    (hno : ¬ (keyLabel A B).IsCorrupt trP.erase) :
    sk.usage trP = keyUsage A B sk ∨ sk.usage trP = keyUsage B A sk := by
  have hc : ¬ (sk.label trP).CanFlow Label.pub trP.erase := fun h => hno (by rw [← hk.2.1]; exact corrupt_of_canFlow h)
  rcases hk.2.2 with (hu | hu) | (hu | hu)
  · exact .inl hu
  · exact (hc hu).elim
  · exact .inr hu
  · exact (hc hu).elim

/-- A second message under an uncorrupt `sk` of `A` and `B`: `kabp`'s usage names the nonce. -/
theorem msg2_usage {trP : ProofTrace} {A B sk na kabp B' : Bytes}
    (hk : sk.Invariant trP ∧ sk.label trP = keyLabel A B ∧
      (sk.HasUsage (keyUsage A B sk) trP ∨ sk.HasUsage (keyUsage B A sk) trP))
    (hno : ¬ (keyLabel A B).IsCorrupt trP.erase)
    (hm : senc(⟪pub "2", na, kabp, B'⟫, sk).Publishable trP) :
    ∃ x B'' s, kabp.usage trP = kabpUsage x B'' s na kabp := by
  rw [esenc] at hm
  have hu := key_usage hk hno
  rcases (senc_inv hm).2 with ⟨-, hp⟩ | ⟨-, hkp⟩
  · obtain ⟨X, Y, s, x, hXY, -, hl, -, hku, -⟩ := hp.1 na kabp B' rfl
    have hlab : kabp.label trP = keyLabel A B := by
      rcases hu with hu | hu
      · obtain ⟨rfl, rfl, -⟩ := keyUsage_inj (hXY.symm.trans hu); exact hl
      · obtain ⟨rfl, rfl, -⟩ := keyUsage_inj (hXY.symm.trans hu); exact hl.trans (keyLabel_comm _ _)
    rcases hku with hku | hku
    · exact ⟨x, B', s, hku⟩
    · exact (hno (by rw [← hlab]; exact corrupt_of_canFlow hku)).elim
  · exact (hno (by rw [← hk.2.1]; exact corrupt_of_canFlow hkp.2)).elim

/-- **Two commits of `A` on the same parameters are the same event**, if the key is uncorrupt:
    they consumed the same `StateASend` of the nonce that `kabp`'s usage names. -/
theorem commitA_unique {trP : ProofTrace} (hinv : trP.Invariant) {es : List (Entry Fact Action)}
    (hes : trP.erase = build es) (hreach : ReachableE rules es) (hl : LinearE es)
    {A B A2 B2 t : Bytes} {i i2 : Nat}
    (hi : ActionAt trP.erase i (LAction.user (Action.Commit_A A B t)))
    (hi2 : ActionAt trP.erase i2 (LAction.user (Action.Commit_A A2 B2 t)))
    (hno : ¬ (keyLabel A B).IsCorrupt trP.erase) : i = i2 := by
  rw [hes] at hi hi2
  obtain ⟨σ1, r1, a0, a1, a2, hr1, hl1, rfl, rfl, rfl, -, hk1, hs1, hm1⟩ := commitA_step hreach hi
  obtain ⟨σ2, r2, b0, b1, b2, hr2, hl2, -, -, ht, -, -, hs2, hm2⟩ := commitA_step hreach hi2
  have := tuple_inj sig_known rfl (by simp) ht
  simp only [List.cons.injEq, and_true, true_and] at this
  obtain ⟨hsk, hkabp⟩ := this
  have hK1 : σ1.sk.Invariant trP ∧ σ1.sk.label trP = keyLabel σ1.A σ1.B ∧
      (σ1.sk.HasUsage (keyUsage σ1.A σ1.B σ1.sk) trP ∨ σ1.sk.HasUsage (keyUsage σ1.B σ1.A σ1.sk) trP) :=
    stored_es hinv hes hk1
  have hM1 := stored_in hinv hes hm1
  have hM2 := stored_in hinv hes hm2
  rw [← hsk, ← hkabp] at hM2
  obtain ⟨x1, B1, s1, hu1⟩ := msg2_usage hK1 hno hM1
  obtain ⟨x2, B2', s2, hu2⟩ := msg2_usage hK1 hno hM2
  obtain ⟨-, -, -, hna, -⟩ := kabpUsage_inj (hu1.symm.trans hu2)
  obtain ⟨p1, hp1, rfl⟩ := stASend_origin hreach hs1
  obtain ⟨p2, hp2, rfl⟩ := stASend_origin hreach hs2
  rw [hp1, hp2] at hna
  have hp := (freshValue_inj₂ hna).1
  have hk : p1 + A_1.nFresh + 1 + 0 = p2 + A_1.nFresh + 1 + 0 := by omega
  rw [hk] at hl1
  exact (hl _ _ 0 0 _ r1 r2 hr1 hr2 hl1 hl2).1

/-- `Reveal(B, A)` comes with `Reveal(A, B)`. -/
theorem reveal_both {trP : ProofTrace} (hinv : trP.Invariant) {A B : Bytes} {q : Nat}
    (h : ActionAt trP.erase q (LAction.user (Action.Reveal B A))) :
    ActionAt trP.erase q (LAction.user (Action.Reveal A B)) := by
  obtain ⟨ri, hri, hmem⟩ := h
  have hev := Trace.eventInv_of_eventLoggedAt ri q trP hinv hri _ hmem
  exact ⟨ri, hri, hev⟩

/-- A corrupt key of `A` and `B` on the trace: `Reveal(A, B)` is logged. -/
theorem reveal_of_corrupt' {trP : ProofTrace} (hinv : trP.Invariant) {A B : Bytes}
    (h : (keyLabel A B).IsCorrupt trP.erase) : ∃ r, ActionAt trP.erase r (LAction.user (Action.Reveal A B)) := by
  simp only [keyLabel, Label.isCorrupt_join] at h
  rcases h with ⟨q, hq⟩ | ⟨q, hq⟩
  · exact ⟨q, hq⟩
  · exact ⟨q, reveal_both hinv hq⟩

/-- **`injectiveagreement_A`**, proven with Bob DyLean's methodology. -/
theorem injectiveagreement_A_proof : injectiveagreement_A := by
  intro tr h hlin _ A B t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨es, hes, hreach⟩ := build_of_reachable trace_disjoint h
  have hl : LinearE es := (linear_build trace_disjoint es).1 (hes ▸ hlin)
  by_cases hc : (keyLabel A B).IsCorrupt trP.erase
  · exact .inr (reveal_of_corrupt' hinv hc)
  obtain ⟨ri, hri, hmem⟩ := id hi
  have hev := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  change (∃ j, _) ∨ _ at hev
  rcases hev with ⟨j, hj⟩ | hc'
  · rw [Trace.erase_prefix] at hj
    obtain ⟨hlt, hj'⟩ := actionAt_prefix hj
    exact .inl ⟨j, hj', hlt, fun ⟨A2, B2, i2, hi2, hne⟩ => hne (commitA_unique hinv hes hreach hl hi hi2 hc).symm⟩
  · exact (hc ((keyLabel A B).isCorrupt_mono _ _ (prefix_erase_le trP i) hc')).elim

/-- A third message under `B`'s uncorrupt `kabp`: `A` committed on `kabp`. -/
theorem msg3_commit {trP : ProofTrace} {x B sk na kabp : Bytes}
    (hK : kabp.Invariant trP ∧ kabp.label trP = keyLabel x B ∧ kabp.HasUsage (kabpUsage x B sk na kabp) trP)
    (hno : ¬ (keyLabel x B).IsCorrupt trP.erase)
    (hm : senc(⟪pub "3", na⟫, kabp).Publishable trP) :
    ∃ j, ActionAt trP.erase j (LAction.user (Action.Commit_A x B ⟪pub "A", pub "B", sk, kabp⟫)) := by
  rw [esenc] at hm
  have hc : ¬ (kabp.label trP).CanFlow Label.pub trP.erase := fun h => hno (by rw [← hK.2.1]; exact corrupt_of_canFlow h)
  rcases (senc_inv hm).2 with ⟨-, hp⟩ | ⟨-, hkp⟩
  · rcases hK.2.2 with hu | hu
    · exact (hp.2 na rfl x B sk na kabp hu).2.2
    · exact (hc hu).elim
  · exact (hc hkp.2).elim

/-- The usage of an uncorrupt session key of `B`. -/
theorem kabp_usage {trP : ProofTrace} {x B sk na kabp : Bytes}
    (hK : kabp.Invariant trP ∧ kabp.label trP = keyLabel x B ∧ kabp.HasUsage (kabpUsage x B sk na kabp) trP)
    (hno : ¬ (keyLabel x B).IsCorrupt trP.erase) : kabp.usage trP = kabpUsage x B sk na kabp := by
  rcases hK.2.2 with hu | hu
  · exact hu
  · exact (hno (by rw [← hK.2.1]; exact corrupt_of_canFlow hu)).elim

/-- **Two commits of `B` on the same parameters are the same event**, if the key is uncorrupt:
    their third messages lead to `A`'s one commit for the nonce, so to the same `kabp`, and the two
    steps consumed the same `StateB` of that `kabp`. -/
theorem commitB_unique {trP : ProofTrace} (hinv : trP.Invariant) {es : List (Entry Fact Action)}
    (hes : trP.erase = build es) (hreach : ReachableE rules es) (hl : LinearE es)
    {A B A2 B2 t : Bytes} {i i2 : Nat}
    (hi : ActionAt trP.erase i (LAction.user (Action.Commit_B A B t)))
    (hi2 : ActionAt trP.erase i2 (LAction.user (Action.Commit_B A2 B2 t)))
    (hno : ¬ (keyLabel A B).IsCorrupt trP.erase) : i = i2 := by
  rw [hes] at hi hi2
  obtain ⟨σ1, r1, a0, a1, a2, hr1, hl1, rfl, rfl, rfl, hsb1, hm1, hk1⟩ := commitB_step hreach hi
  obtain ⟨σ2, r2, b0, b1, b2, hr2, hl2, -, -, ht, hsb2, hm2, hk2⟩ := commitB_step hreach hi2
  have := tuple_inj sig_known rfl (by simp) ht
  simp only [List.cons.injEq, and_true, true_and] at this
  obtain ⟨hsk, hna⟩ := this
  have hS1 : σ1.kabp.Invariant trP ∧ σ1.kabp.label trP = keyLabel σ1.x σ1.B ∧
      σ1.kabp.HasUsage (kabpUsage σ1.x σ1.B σ1.sk σ1.na σ1.kabp) trP := stored_es hinv hes hsb1
  have hS2 : σ2.kabp.Invariant trP ∧ σ2.kabp.label trP = keyLabel σ2.x σ2.B ∧
      σ2.kabp.HasUsage (kabpUsage σ2.x σ2.B σ2.sk σ2.na σ2.kabp) trP := stored_es hinv hes hsb2
  have hK1 : σ1.sk.Invariant trP ∧ σ1.sk.label trP = keyLabel σ1.x σ1.B ∧
      (σ1.sk.HasUsage (keyUsage σ1.x σ1.B σ1.sk) trP ∨ σ1.sk.HasUsage (keyUsage σ1.B σ1.x σ1.sk) trP) :=
    stored_es hinv hes hk1
  have hK2 : σ2.sk.Invariant trP ∧ σ2.sk.label trP = keyLabel σ2.x σ2.B ∧
      (σ2.sk.HasUsage (keyUsage σ2.x σ2.B σ2.sk) trP ∨ σ2.sk.HasUsage (keyUsage σ2.B σ2.x σ2.sk) trP) :=
    stored_es hinv hes hk2
  have hlab : keyLabel σ2.x σ2.B = keyLabel σ1.x σ1.B := by rw [← hK2.2.1, ← hK1.2.1, hsk]
  have hno2 : ¬ (keyLabel σ2.x σ2.B).IsCorrupt trP.erase := by rw [hlab]; exact hno
  -- `A`'s commits on the two session keys
  obtain ⟨j1, hj1⟩ := msg3_commit hS1 hno (stored_in hinv hes hm1)
  obtain ⟨j2, hj2⟩ := msg3_commit hS2 hno2 (stored_in hinv hes hm2)
  rw [hes] at hj1 hj2
  obtain ⟨τ1, q1, c0, c1, c2, hq1, hql1, hA1, hB1, ht1, huniq1, hkA1, hsA1, hmA1⟩ := commitA_step hreach hj1
  obtain ⟨τ2, q2, d0, d1, d2, hq2, hql2, hA2, hB2, ht2, -, hkA2, hsA2, hmA2⟩ := commitA_step hreach hj2
  have e1 := tuple_inj sig_known rfl (by simp) ht1
  simp only [List.cons.injEq, and_true, true_and] at e1
  have e2 := tuple_inj sig_known rfl (by simp) ht2
  simp only [List.cons.injEq, and_true, true_and] at e2
  -- their nonces are the one in the keys' usages
  have hKA1 : τ1.sk.Invariant trP ∧ τ1.sk.label trP = keyLabel τ1.A τ1.B ∧
      (τ1.sk.HasUsage (keyUsage τ1.A τ1.B τ1.sk) trP ∨ τ1.sk.HasUsage (keyUsage τ1.B τ1.A τ1.sk) trP) :=
    stored_es hinv hes hkA1
  have hKA2 : τ2.sk.Invariant trP ∧ τ2.sk.label trP = keyLabel τ2.A τ2.B ∧
      (τ2.sk.HasUsage (keyUsage τ2.A τ2.B τ2.sk) trP ∨ τ2.sk.HasUsage (keyUsage τ2.B τ2.A τ2.sk) trP) :=
    stored_es hinv hes hkA2
  obtain ⟨_, _, _, hu1⟩ := msg2_usage hKA1 (by rw [← hA1, ← hB1]; exact hno) (stored_in hinv hes hmA1)
  obtain ⟨_, _, _, hu2⟩ := msg2_usage hKA2 (by rw [← hA2, ← hB2]; exact hno2) (stored_in hinv hes hmA2)
  have hv1 := kabp_usage hS1 hno
  have hv2 := kabp_usage hS2 hno2
  rw [e1.2] at hv1
  rw [e2.2] at hv2
  obtain ⟨-, -, -, hn1, -⟩ := kabpUsage_inj (hu1.symm.trans hv1)
  obtain ⟨-, -, -, hn2, -⟩ := kabpUsage_inj (hu2.symm.trans hv2)
  -- the two `A_2` steps consumed the `StateASend` of the same nonce: they are the same step
  obtain ⟨p1, hp1, rfl⟩ := stASend_origin hreach hsA1
  obtain ⟨p2, hp2, rfl⟩ := stASend_origin hreach hsA2
  have hn : freshValue (p1 + 0) 32 = freshValue (p2 + 0) 32 := by rw [← hp1, ← hp2, hn1, hn2, hna]
  have hp := (freshValue_inj₂ hn).1
  have hk : p1 + A_1.nFresh + 1 + 0 = p2 + A_1.nFresh + 1 + 0 := by omega
  rw [hk] at hql1
  obtain rfl := (hl _ _ 0 0 _ q1 q2 hq1 hq2 hql1 hql2).1
  obtain rfl : q1 = q2 := by rw [hq1] at hq2; simpa using hq2
  -- its one commit names both session keys
  obtain ⟨q, hq, hmq⟩ := (actionAt_build trace_disjoint es j1 _).1 hj2
  obtain rfl : q = q1 := by rw [hq1] at hq; simpa using hq.symm
  have hkk := huniq1 _ _ _ hmq
  have e3 := tuple_inj sig_known rfl (by simp) hkk
  simp only [List.cons.injEq, and_true, true_and] at e3
  -- so the two `B_2` steps consumed the same `StateB`
  obtain ⟨pa, hpa, rfl⟩ := stB_origin hreach hsb1
  obtain ⟨pb, hpb, rfl⟩ := stB_origin hreach hsb2
  have hkab : freshValue (pa + 0) 32 = freshValue (pb + 0) 32 := by rw [← hpa, ← hpb, e3.2]
  have hp' := (freshValue_inj₂ hkab).1
  have hk' : pa + B_1.nFresh + 1 + 0 = pb + B_1.nFresh + 1 + 0 := by omega
  rw [hk'] at hl1
  exact (hl _ _ 0 0 _ r1 r2 hr1 hr2 hl1 hl2).1

/-- **`injectiveagreement_B`**, proven with Bob DyLean's methodology. -/
theorem injectiveagreement_B_proof : injectiveagreement_B := by
  intro tr h hlin _ A B t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨es, hes, hreach⟩ := build_of_reachable trace_disjoint h
  have hl : LinearE es := (linear_build trace_disjoint es).1 (hes ▸ hlin)
  by_cases hc : (keyLabel A B).IsCorrupt trP.erase
  · exact .inr (reveal_of_corrupt' hinv hc)
  obtain ⟨ri, hri, hmem⟩ := id hi
  have hev := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  change (∃ j, _) ∨ _ at hev
  rcases hev with ⟨j, hj⟩ | hc'
  · rw [Trace.erase_prefix] at hj
    obtain ⟨hlt, hj'⟩ := actionAt_prefix hj
    exact .inl ⟨j, hj', hlt, fun ⟨A2, B2, i2, hi2, hne⟩ => hne (commitB_unique hinv hes hreach hl hi hi2 hc).symm⟩
  · exact (hc ((keyLabel A B).isCorrupt_mono _ _ (prefix_erase_le trP i) hc')).elim

end LoweBanConcreteAndrewSecureRPC
