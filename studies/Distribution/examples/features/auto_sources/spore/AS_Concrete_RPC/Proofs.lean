/-
  Design document §16 (D70): the lemma `secrecy` of
  `examples/features/auto-sources/spore/AS_Concrete_RPC.spthy` (BAN concrete Andrew Secure RPC),
  proven with Bob DyLean's methodology, without hypotheses.

  The theory's equation `pred(succ(x)) = x` makes `succ` a transparent constructor (`Role.transp`).
  The labels, usages and predicates:
  * the long-term key of `A` and `B` (`!Key(A, B, k)` and `!Key(B, A, k)`) is known to both: its
    label `keyLabel A B` is corrupt once `Reveal(A, B)` or `Reveal(B, A)` is logged (`Reveal_sk`
    logs both), and it is symmetric (`Label.join_comm`); its usage names `A` and `B`;
  * `B`'s session key `kabp` has the label of the long-term key it is sent under;
  * the encryption predicate: an encrypted `<'2', na, k>` has a `k` with the label of the
    long-term key of the encryption key's usage. `A` decrypts `<'2', na, kabp>` under its key with
    `B`, so `kabp` has the label of that key, or the key is corrupt.
-/
import Distribution.examples.features.auto_sources.spore.AS_Concrete_RPC.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace BanConcreteAndrewSecureRPC

#tamarin_proof_traces

/-! ## Labels, usages and predicates -/

/-- Corrupt once `Reveal(X, Y)` is logged. -/
def revLabel (X Y : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.Reveal X Y))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

/-- The long-term key of `A` and `B`. -/
def keyLabel (A B : Bytes) : Label := (revLabel A B).join (revLabel B A)

theorem keyLabel_comm (A B : Bytes) : keyLabel A B = keyLabel B A := Label.join_comm _ _

def keyUsage (A B : Bytes) : Usage := { type := "RpcKey", tag := "", data := some (node "pair" [A, B]) }

theorem keyUsage_inj {A B A' B' : Bytes} (h : keyUsage A B = keyUsage A' B') : A = A' ∧ B = B' := by
  simp only [keyUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h
  have := (node_inj h).2
  simpa using this

instance preds : AppPreds where
  encPred u m tr := ∀ na k, m = ⟪pub "2", na, k⟫ →
    ∃ X Y, u = keyUsage X Y ∧ k.WellFormed tr ∧ k.label tr = keyLabel X Y
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h na k hm
    obtain ⟨X, Y, hu, hwf, hl⟩ := h na k hm
    exact ⟨X, Y, hu, Bytes.WellFormed.mono k tr1 tr2 hle hwf, by rw [← Bytes.label.mono k tr1 tr2 hle hwf]; exact hl⟩
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Key X Y k => k.Invariant tr ∧ k.label tr = keyLabel X Y ∧
        (k.HasUsage (keyUsage X Y) tr ∨ k.HasUsage (keyUsage Y X) tr)
    | .StateASend _ _ _ na => na.Publishable tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Key X Y k =>
      obtain ⟨hi, hl, hu | hu⟩ := h
      · obtain ⟨a, b, c⟩ := lift3 hle ⟨hi, hl, hu⟩; exact ⟨a, b, .inl c⟩
      · obtain ⟨a, b, c⟩ := lift3 hle ⟨hi, hl, hu⟩; exact ⟨a, b, .inr c⟩
    | StateASend _ _ _ na => exact Bytes.Publishable.mono_fast na tr1 tr2 hle h
    | _ => trivial

/-- `Secret(A, B, m)`: `m` has the label of the long-term key of `A` and `B`, or that key is
    corrupt. `Reveal(X, Y)` comes with `Reveal(Y, X)`. -/
instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Secret A B m => (m.Invariant tr ∧ m.label tr = keyLabel A B) ∨ (keyLabel A B).IsCorrupt tr.erase
    | .Reveal X Y => LAction.user (Action.Reveal Y X) ∈ acts
    | _ => True

#tamarin_proof_invariant

/-! ## The rules keep the invariant -/

theorem esenc (xs : List Bytes) : app sig "senc" xs = node "senc" xs := app_free sig_known rfl (by decide)

/-- An encrypted `<'3', na>` is not an encrypted `<'2', na', k>`. -/
theorem encPred_three {u : Usage} {na : Bytes} {tr : ProofTrace} :
    AppPreds.encPred u ⟪pub "3", na⟫ tr := by
  intro na' k he
  rw [tuple_cons sig_known rfl, tuple_cons sig_known rfl] at he
  have := (node_inj he).2
  simp only [List.cons.injEq] at this
  exact absurd (pub_eq_pub.1 this.1) (by decide)

theorem create_ok : RuleInv Create_Key (fun σ _ => (fun _ => keyLabel σ.A σ.B, keyUsage σ.A σ.B)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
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
  intro tr' hle _ _
  have h0 := lift3 hle (hfr 0 (by decide))
  have hna : fr[0].Publishable tr' := ⟨h0.1, by rw [h0.2.1]; exact Label.canFlow_refl _ _⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [A_1, List.mem_singleton] at hc
    subst hc
    exact hna
  intro o ho
  simp only [A_1, List.mem_singleton] at ho
  subst ho
  refine tuple_publishable sig_known rfl (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨pub_publishable _ _, isPub_publishable hA tr', hna⟩⟩

theorem b1_ok : RuleInv B_1 (fun σ _ => (fun _ => keyLabel σ.x σ.B, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h0 := hfr 0 (by decide)
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [B_1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact .inl ⟨h0.1, h0.2.1⟩
    · trivial
  intro tr' hle _ _
  have h1 := hprems (Prem.linear (LFact.In ⟪pub "1", σ.x, σ.na⟫)) (by simp [B_1])
  simp only [Prem.fact, stateInv_In] at h1
  have hna := Bytes.Publishable.mono_fast _ tr tr' hle
    (tuple_args_publishable sig_known rfl h1 (by simp) σ.na (by simp))
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Key σ.x σ.B σ.sk))) (by simp [B_1])
  simp only [Prem.fact, stateInv_user] at h2
  obtain ⟨hki, hkl, hku⟩ := h2
  have hk : σ.sk.Invariant tr' ∧ σ.sk.label tr' = keyLabel σ.x σ.B ∧
      (σ.sk.HasUsage (keyUsage σ.x σ.B) tr' ∨ σ.sk.HasUsage (keyUsage σ.B σ.x) tr') := by
    rcases hku with hu | hu
    · obtain ⟨a, b, c⟩ := lift3 hle ⟨hki, hkl, hu⟩; exact ⟨a, b, .inl c⟩
    · obtain ⟨a, b, c⟩ := lift3 hle ⟨hki, hkl, hu⟩; exact ⟨a, b, .inr c⟩
  obtain ⟨hki', hkl', hku'⟩ := hk
  obtain ⟨hYi, hYl, -⟩ := lift3 hle h0
  have hm : ⟪pub "2", σ.na, fr[0]⟫.Invariant tr' :=
    tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(pub_publishable _ _).1, hna.1, hYi⟩)
  have hflow : (⟪pub "2", σ.na, fr[0]⟫.label tr').CanFlow (σ.sk.label tr') tr'.erase := by
    refine tuple_canFlow sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨publishable_canFlow (pub_publishable _ _) _, publishable_canFlow hna _,
      by rw [hYl, hkl']; exact Label.canFlow_refl _ _⟩
  have hpred : ∀ X Y, σ.sk.usage tr' = keyUsage X Y → fr[0].label tr' = keyLabel X Y →
      AppPreds.encPred (σ.sk.usage tr') ⟪pub "2", σ.na, fr[0]⟫ tr' := by
    intro X Y hu hl na k he
    have := tuple_inj sig_known rfl (by simp) he
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨-, -, rfl⟩ := this
    exact ⟨X, Y, hu, Bytes.wellFormed_of_invariant _ _ hYi, hl⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [B_1, List.mem_singleton] at hc
    subst hc
    trivial
  intro o ho
  simp only [B_1, List.mem_singleton] at ho
  subst ho
  rw [esenc]
  refine senc_publishable hm hki' ?_
  rcases hku' with (hu | hu) | (hu | hu)
  · exact .inl ⟨hflow, hpred _ _ hu hYl⟩
  · -- the key is publishable, and so is `kabp`, which has its label
    refine .inr ⟨tuple_publishable sig_known rfl (by simp) ?_, ⟨hki', hu⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    have hYp : fr[0].Publishable tr' := ⟨hYi, by rw [hYl, ← hkl']; exact hu⟩
    exact ⟨pub_publishable _ _, hna, hYp⟩
  · exact .inl ⟨hflow, hpred _ _ hu (by rw [hYl, keyLabel_comm])⟩
  · refine .inr ⟨tuple_publishable sig_known rfl (by simp) ?_, ⟨hki', hu⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    have hYp : fr[0].Publishable tr' := ⟨hYi, by rw [hYl, ← hkl']; exact hu⟩
    exact ⟨pub_publishable _ _, hna, hYp⟩⟩

theorem a2_ok : RuleInv A_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Key σ.A σ.B σ.sk))) (by simp [A_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hki, hkl, hku⟩ := h1
  have h2 := hprems (Prem.linear (LFact.user (Fact.StateASend σ.A σ.B σ.sk σ.na))) (by simp [A_2])
  simp only [Prem.fact, stateInv_user] at h2
  have h3 := hprems (Prem.linear (LFact.In senc(⟪pub "2", σ.na, σ.kabp⟫, σ.sk)))
    (by simp [A_2])
  simp only [Prem.fact, stateInv_In, esenc] at h3
  obtain ⟨hmi, henc⟩ := senc_inv h3
  have hKi : σ.kabp.Invariant tr := tuple_args_Invariant sig_known rfl hmi σ.kabp (by simp)
  have hcor : (σ.sk.label tr).CanFlow Label.pub tr.erase → (keyLabel σ.A σ.B).IsCorrupt tr.erase := fun h =>
    corrupt_of_canFlow (by rw [← hkl]; exact h)
  have key : σ.kabp.label tr = keyLabel σ.A σ.B ∨ (keyLabel σ.A σ.B).IsCorrupt tr.erase := by
    rcases henc with ⟨-, hp⟩ | ⟨-, hkp⟩
    · rcases hku with (hu | hu) | (hu | hu)
      · obtain ⟨X, Y, hXY, -, hl⟩ := hp σ.na σ.kabp rfl
        rw [hu] at hXY
        obtain ⟨rfl, rfl⟩ := keyUsage_inj hXY
        exact .inl hl
      · exact .inr (hcor hu)
      · obtain ⟨X, Y, hXY, -, hl⟩ := hp σ.na σ.kabp rfl
        rw [hu] at hXY
        obtain ⟨rfl, rfl⟩ := keyUsage_inj hXY
        exact .inl (by rw [hl, keyLabel_comm])
      · exact .inr (hcor hu)
    · exact .inr (hcor hkp.2)
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rcases key with hl | hc
      · exact .inl ⟨hKi, hl⟩
      · exact .inr hc
    · trivial
  intro tr' hle _ _
  have hna := Bytes.Publishable.mono_fast _ tr tr' hle h2
  have hKi' := Bytes.Invariant.mono_fast _ tr tr' hle hKi
  have hm : ⟪pub "3", σ.na⟫.Publishable tr' :=
    tuple_publishable sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, hna⟩)
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [A_2, List.mem_singleton] at hc
    subst hc
    trivial
  intro o ho
  simp only [A_2, List.mem_singleton] at ho
  subst ho
  rw [esenc]
  exact senc_publishable hm.1 hKi' (.inl ⟨publishable_canFlow hm _, encPred_three⟩)⟩

theorem b2_ok : RuleInv B_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, B_2, ActInv.inv], ?_⟩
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

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, create_ok⟩
  · exact ⟨_, reveal_ok⟩
  · exact ⟨_, a1_ok⟩
  · exact ⟨_, b1_ok⟩
  · exact ⟨_, a2_ok⟩
  · exact ⟨_, b2_ok⟩
  · exact ⟨_, a3_ok⟩

/-! ## The lemma -/

/-- `Reveal(B, A)` comes with `Reveal(A, B)`. -/
theorem reveal_both {trP : ProofTrace} (hinv : trP.Invariant) {A B : Bytes} {q : Nat}
    (h : ActionAt trP.erase q (LAction.user (Action.Reveal B A))) :
    ActionAt trP.erase q (LAction.user (Action.Reveal A B)) := by
  obtain ⟨ri, hri, hmem⟩ := h
  have hev := Trace.eventInv_of_eventLoggedAt ri q trP hinv hri _ hmem
  exact ⟨ri, hri, hev⟩

/-- **`secrecy`**, proven with Bob DyLean's methodology: `K(m)` makes `m` publishable, so the
    long-term key of `A` and `B` is corrupt: `Reveal(A, B)` or `Reveal(B, A)`, which come
    together. -/
theorem secrecy_proof : secrecy := by
  intro tr h _ _ ⟨A, B, m, i, j, hi, hj, hno⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  have hcor : (keyLabel A B).IsCorrupt trP.erase → False := by
    intro hc
    simp only [keyLabel, Label.isCorrupt_join] at hc
    rcases hc with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact hno ⟨q, hq⟩
    · exact hno ⟨q, reveal_both hinv hq⟩
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  change (_ ∧ _) ∨ _ at hev
  rw [Trace.erase_prefix] at hev
  rcases hev with ⟨hmi, hml⟩ | hc
  · obtain ⟨rk, hrk, hmk⟩ := hj
    have hkp : m.Publishable (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rk j trP hinv hrk _ hmk
    have e1 := Bytes.label.mono m _ _ (Trace.prefix_le trP i) (Bytes.wellFormed_of_invariant m _ hmi)
    have e2 := Bytes.label.mono m _ _ (Trace.prefix_le trP j)
      (Bytes.wellFormed_of_invariant m _ hkp.1)
    have hflow := hkp.2
    rw [e2, ← e1, hml] at hflow
    exact hcor (hflow trP.erase (Trace.erase.mono _ _ (Trace.prefix_le trP j)) (Label.isCorrupt_pub _))
  · exact hcor ((keyLabel A B).isCorrupt_mono _ _ (Trace.prefix_le _ i) hc)

end BanConcreteAndrewSecureRPC

