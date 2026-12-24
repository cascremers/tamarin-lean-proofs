import Distribution.examples.features.auto_sources.spore.AS_RPC.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace AndrewSecureRPC

#tamarin_proof_traces

/-- Corrupt once `Reveal(X, Y)` is logged. -/
def revLabel (X Y : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.Reveal X Y))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

/-- The long-term key of `A` and `B`. -/
def keyLabel (A B : Bytes) : Label := (revLabel A B).join (revLabel B A)

theorem keyLabel_comm (A B : Bytes) : keyLabel A B = keyLabel B A := Label.join_comm _ _

/-- The first three messages carry public challenges. In message four the
new key has the confidentiality label of the symmetric encryption key. -/
instance preds : AppPreds where
  encPred _ _ _ := False
  encPredK key _ m tr :=
    (∃ tag body, m = ⟪tag, body⟫ ∧ tag ≠ pub "4" ∧ (m.label tr).CanFlow Label.pub tr.erase) ∨
    (∃ n tail, m = ⟪pub "4", n, tail⟫ ∧ n.WellFormed tr ∧ n.label tr = key.label tr)
  signPred _ _ _ := False
  hashPred _ _ := False
  commit _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intros; assumption
  signPred_later := by intros; assumption
  hashPred_later := by intros; assumption
  encPredK_later := .inr (by
    intro _ _ _ k u m tr tr' hk hm le h
    rcases h with ⟨tag, body, eq, ne, flow⟩ | ⟨n, tail, eq, wf, lab⟩
    · exact .inl ⟨tag, body, eq, ne, by
        rw [← Bytes.label.mono m tr tr' le hm]
        exact Label.CanFlow.mono _ _ _ _ (Trace.erase.mono _ _ le) flow⟩
    · exact .inr ⟨n, tail, eq, Bytes.WellFormed.mono _ _ _ le wf, by
        rw [← Bytes.label.mono n tr tr' le wf, ← Bytes.label.mono k tr tr' le hk]; exact lab⟩)

#tamarin_proof_bytes

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Key A B k => k.Invariant tr ∧ k.label tr = keyLabel A B
    | .StateB _ _ _ na _ => na.Publishable tr
    | _ => True
  inv_later := by
    intro f tr tr' le h
    cases f with
    | Key A B k =>
      exact ⟨Bytes.Invariant.mono_fast _ _ _ le h.1, by
        rw [← Bytes.label.mono k tr tr' le (Bytes.wellFormed_of_invariant _ _ h.1)]; exact h.2⟩
    | StateB _ _ _ na _ => exact Bytes.Publishable.mono_fast _ _ _ le h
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

private theorem pair_inj {a b c d : Bytes} (eq : ⟪a,b⟫ = ⟪c,d⟫) : a = c ∧ b = d := by
  simpa using tuple_inj sig_known rfl (xs := [a,b]) (ys := [c,d]) rfl eq

private theorem pair_pub {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    ⟪a,b⟫.Publishable tr :=
  tuple_publishable sig_known rfl (by simp) (by simpa using And.intro ha hb)

private theorem component {a b : Bytes} {tr : ProofTrace} (h : ⟪a,b⟫.Publishable tr) :
    b.Publishable tr := tuple_args_publishable sig_known rfl h (by simp) b (by simp)

private theorem succ_pub {a : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) :
    (app sig "succ" [a]).Publishable tr := app_publishable sig_known _ _ (by simpa using ha)

private theorem send_challenge {tag : String} {x k : Bytes} {tr : ProofTrace} (h : tag ≠ "4")
    (hp : x.Publishable tr) (hk : k.Invariant tr) : senc(⟪pub tag, x⟫, k).Publishable tr := by
  have hm := pair_pub (pub_publishable tag tr) hp
  rw [esenc]
  exact senc_publishable hm.1 hk (.inl ⟨publishable_canFlow hm _, .inl
    ⟨_, _, rfl, fun eq => h (pub_eq_pub.1 eq), hm.2⟩⟩)

private theorem receive_challenge {tag : String} {x k : Bytes} {tr : ProofTrace}
    (h : tag ≠ "4") (hp : senc(⟪pub tag, x⟫, k).Publishable tr) : x.Publishable tr := by
  rw [esenc] at hp
  obtain ⟨hi, ⟨_, pred⟩ | ⟨hm, _⟩⟩ := senc_inv hp
  · rcases pred with ⟨_, _, _, _, flow⟩ | ⟨n, tail, eq, _, _⟩
    · exact component ⟨hi, flow⟩
    · exact False.elim (h (pub_eq_pub.1 (pair_inj eq).1))
  · exact component hm

private theorem send_key {n tail k : Bytes} {tr : ProofTrace} (hn : n.Invariant tr)
    (ht : tail.Publishable tr) (hk : k.Invariant tr) (hl : n.label tr = k.label tr) :
    senc(⟪pub "4", n, tail⟫, k).Publishable tr := by
  have hm : ⟪pub "4", n, tail⟫.Invariant tr := tuple_Invariant sig_known rfl (by simp) (by
    simpa using And.intro (pub_publishable "4" tr).1 (And.intro hn ht.1))
  rw [esenc]
  refine senc_publishable hm hk (.inl ⟨tuple_canFlow sig_known rfl (by simp) ?_,
    .inr ⟨_, _, rfl, Bytes.wellFormed_of_invariant _ _ hn, hl⟩⟩)
  simpa using And.intro (publishable_canFlow (pub_publishable "4" tr) (k.label tr))
    (And.intro (hl ▸ Label.canFlow_refl (k.label tr) tr.erase) (publishable_canFlow ht (k.label tr)))

private theorem receive_key {n tail k A B : Bytes} {tr : ProofTrace}
    (hk : k.label tr = keyLabel A B) (hp : senc(⟪pub "4", n, tail⟫, k).Publishable tr) :
    (n.Invariant tr ∧ n.label tr = keyLabel A B) ∨ (keyLabel A B).IsCorrupt tr.erase := by
  rw [esenc] at hp
  obtain ⟨hi, ⟨_, pred⟩ | ⟨_, kp⟩⟩ := senc_inv hp
  · rcases pred with ⟨tag, _, eq, ne, _⟩ | ⟨v, t, eq, _, hl⟩
    · exact False.elim (ne (pair_inj eq).1.symm)
    · have eqv := (pair_inj (pair_inj eq).2).1
      exact .inl ⟨tuple_args_Invariant sig_known rfl hi n (by simp), eqv ▸ hl.trans hk⟩
  · exact .inr (hk ▸ corrupt_of_canFlow kp.2)

theorem create_ok : RuleInv Create_Key (fun σ _ => (fun _ => keyLabel σ.A σ.B, Usage.nothing)) := ⟨by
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
  · exact ⟨hi, hl⟩
  · exact ⟨hi, hl.trans (keyLabel_comm _ _)⟩⟩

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
  obtain ⟨hl, hlab⟩ := hp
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
  intro σ hs fr tr hwf _ hf _ pre
  obtain ⟨ha, _, _⟩ := hwf
  refine ⟨by simp [eventInv_mkInstance, A_1, ActInv.inv], ?_⟩
  intro tr' le _ _
  have fresh := lift3 le (hf 0 (by decide))
  have hn : fr[0].Publishable tr' := ⟨fresh.1, by rw [fresh.2.1]; exact Label.canFlow_refl _ _⟩
  have key := pre (.persistent (.user (Fact.Key σ.A σ.B σ.sk))) (by simp [A_1])
  have hk := Bytes.Invariant.mono_fast _ tr tr' le key.1
  refine ⟨by simp [A_1, FactInv.inv], ?_⟩
  intro o ho
  simp only [A_1, List.mem_singleton] at ho
  subst ho
  exact pair_pub (isPub_publishable ha _) (send_challenge (by decide) hn hk)⟩

theorem b1_ok : RuleInv B_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hf _ pre
  refine ⟨by simp [eventInv_mkInstance, B_1, ActInv.inv], ?_⟩
  intro tr' le _ _
  have fresh := lift3 le (hf 0 (by decide))
  have hn : fr[0].Publishable tr' := ⟨fresh.1, by rw [fresh.2.1]; exact Label.canFlow_refl _ _⟩
  have key := pre (.persistent (.user (Fact.Key σ.x σ.B σ.sk))) (by simp [B_1])
  have hin := pre (.linear (.In ⟪σ.x, senc(⟪pub "1", σ.xna⟫, σ.sk)⟫)) (by simp [B_1])
  have hx := Bytes.Publishable.mono_fast _ tr tr' le (receive_challenge (by decide) (component hin))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [B_1, List.mem_singleton] at hc
    subst hc
    exact hx
  intro o ho
  simp only [B_1, List.mem_singleton] at ho
  subst ho
  exact send_challenge (by decide) (pair_pub (succ_pub hx) hn) (Bytes.Invariant.mono_fast _ _ _ le key.1)⟩

theorem a2_ok : RuleInv A_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  refine ⟨by simp [eventInv_mkInstance, A_2, ActInv.inv], ?_⟩
  intro tr' le _ _
  have key := pre (.persistent (.user (Fact.Key σ.A σ.B σ.sk))) (by simp [A_2])
  have hin := pre (.linear (.In senc(⟪pub "2", app sig "succ" [σ.na], σ.xnb⟫, σ.sk))) (by simp [A_2])
  have hx := component (receive_challenge (by decide) hin)
  refine ⟨by simp [A_2, FactInv.inv], ?_⟩
  intro o ho
  simp only [A_2, List.mem_singleton] at ho
  subst ho
  exact send_challenge (by decide) (succ_pub (Bytes.Publishable.mono_fast _ _ _ le hx))
    (Bytes.Invariant.mono_fast _ _ _ le key.1)⟩

/- The fourth message ends with a fresh nonce in the original protocol. -/
private def finalTail (nonce _challenge : Bytes) : Bytes := nonce

private theorem finalTail_pub {nonce challenge : Bytes} {tr : ProofTrace}
    (hn : nonce.Publishable tr) (_ : challenge.Publishable tr) : (finalTail nonce challenge).Publishable tr := hn

theorem b2_ok : RuleInv B_2 (fun σ i => (fun _ => if i = 1 then keyLabel σ.x σ.B else Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hf _ pre
  have key := pre (.persistent (.user (Fact.Key σ.x σ.B σ.sk))) (by simp [B_2])
  have newKey := hf 1 (by decide)
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [B_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact .inl ⟨newKey.1, newKey.2.1⟩
    · trivial
    · trivial
  intro tr' le _ _
  have nonce := lift3 le (hf 0 (by decide))
  have hn : fr[0].Publishable tr' := ⟨nonce.1, by rw [nonce.2.1]; exact Label.canFlow_refl _ _⟩
  have newKey' := lift3 le newKey
  have lab : σ.sk.label tr' = keyLabel σ.x σ.B := by
    rw [← Bytes.label.mono _ tr tr' le (Bytes.wellFormed_of_invariant _ _ key.1)]; exact key.2
  refine ⟨by simp [B_2], ?_⟩
  intro o ho
  simp only [B_2, List.mem_singleton] at ho
  subst ho
  have state := pre (.linear (.user (Fact.StateB σ.x σ.B σ.sk σ.xna σ.nb))) (by simp [B_2])
  have tail := finalTail_pub hn (Bytes.Publishable.mono_fast _ tr tr' le state)
  exact send_key newKey'.1 tail (Bytes.Invariant.mono_fast _ _ _ le key.1) (newKey'.2.1.trans lab.symm)⟩

theorem a3_ok : RuleInv A_3 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have key := pre (.persistent (.user (Fact.Key σ.A σ.B σ.sk))) (by simp [A_3])
  have hin := pre (.linear (.In senc(⟪pub "4", σ.nsk, finalTail σ.nnb σ.na⟫, σ.sk))) (by simp [A_3, finalTail] <;> rfl)
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [A_3], by simp [A_3]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [A_3, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · trivial
  · exact receive_key key.2 hin⟩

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

end AndrewSecureRPC

