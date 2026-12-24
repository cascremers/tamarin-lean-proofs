import Distribution.examples.features.auto_sources.spore.Yahalom.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace Yahalom.InitiatorAgreement

#tamarin_proof_traces

def owner (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.Compromise A))
  isCorrupt_mono _ _ le := fun ⟨i, h⟩ => ⟨i, actionAt_later le h⟩

def keyUse (A : Bytes) : Usage := { type := "YahalomLongTerm", tag := "", data := some A }

private theorem use_inj {A B : Bytes} (h : keyUse A = keyUse B) : A = B := by
  simpa [keyUse] using h

/-- An initiation accepted by A has a matching responder run, or one of its
two principals has been compromised. -/
def contacted (A B t : Bytes) (tr : ExecTrace) : Prop :=
  (∃ i, ActionAt tr i (LAction.user (Action.RunningB B A t))) ∨ (owner A).IsCorrupt tr ∨ (owner B).IsCorrupt tr

private theorem contacted_later {A B t : Bytes} {tr tr' : ExecTrace} (le : tr ≤ tr') (h : contacted A B t tr) :
    contacted A B t tr' := by
  rcases h with ⟨i, hi⟩ | ha | hb
  · exact .inl ⟨i, actionAt_later le hi⟩
  · exact .inr (.inl ((owner A).isCorrupt_mono _ _ le ha))
  · exact .inr (.inr ((owner B).isCorrupt_mono _ _ le hb))

instance preds : AppPreds where
  encPred u m tr :=
    (m.label tr).CanFlow Label.pub tr.erase ∧
    (∀ A B na nb, m = ⟪pub "1", A, na, nb⟫ → u = keyUse B → contacted A B ⟪na,nb⟫ tr.erase) ∧
    (∀ A B n na nb, m = ⟪pub "2", B, n, na, nb⟫ → u = keyUse A → contacted A B ⟪na,nb⟫ tr.erase)
  signPred _ _ _ := False
  hashPred _ _ := False
  commit _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr tr' wf le h
    obtain ⟨flow, one, two⟩ := h
    have e := Trace.erase.mono _ _ le
    exact ⟨by rw [← Bytes.label.mono _ tr tr' le wf]; exact Label.CanFlow.mono _ _ _ _ e flow,
      fun A B na nb eq use => contacted_later e (one A B na nb eq use),
      fun A B n na nb eq use => contacted_later e (two A B n na nb eq use)⟩
  signPred_later := by intros; assumption
  hashPred_later := by intros; assumption

#tamarin_proof_bytes

abbrev longKey (A k : Bytes) (tr : ProofTrace) :=
  k.Invariant tr ∧ k.label tr = owner A ∧ k.HasUsage (keyUse A) tr

private theorem long_later {A k : Bytes} {tr tr' : ProofTrace} (le : tr ≤ tr') (h : longKey A k tr) :
    longKey A k tr' := lift3 le h

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .LongtermKey k A => longKey A k tr ∧ A.Publishable tr
    | .ShorttermKey k _ _ => k.Publishable tr
    | .StateA1 _ B _ => B.Publishable tr
    | _ => True
  inv_later := by
    intro f tr tr' le h
    cases f <;> first | exact ⟨long_later le h.1, Bytes.Publishable.mono_fast _ _ _ le h.2⟩
                      | exact Bytes.Publishable.mono_fast _ _ _ le h | trivial

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .CommitA A B t => contacted A B t tr.erase
    | _ => True

#tamarin_proof_invariant

private theorem esenc (xs : List Bytes) : app sig "senc" xs = node "senc" xs := app_free sig_known rfl (by decide)

private theorem pair_inj {a b c d : Bytes} (eq : ⟪a,b⟫ = ⟪c,d⟫) : a = c ∧ b = d := by
  simpa using tuple_inj sig_known rfl (xs := [a,b]) (ys := [c,d]) rfl eq

private theorem pair_pub {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    ⟪a,b⟫.Publishable tr :=
  tuple_publishable sig_known rfl (by simp) (by simpa using And.intro ha hb)

private theorem pair_parts {a b : Bytes} {tr : ProofTrace} (h : ⟪a,b⟫.Publishable tr) :
    a.Publishable tr ∧ b.Publishable tr :=
  ⟨tuple_args_publishable sig_known rfl h (by simp) a (by simp), tuple_args_publishable sig_known rfl h (by simp) b (by simp)⟩

private theorem plaintext {m k : Bytes} {tr : ProofTrace} (hp : senc(m,k).Publishable tr) : m.Publishable tr := by
  rw [esenc] at hp
  obtain ⟨hi, ⟨_, flow, _⟩ | ⟨hm, _⟩⟩ := senc_inv hp
  · exact ⟨hi, flow⟩
  · exact hm

private theorem other {tag : String} {m k : Bytes} {tr : ProofTrace} (h1 : tag ≠ "1") (h2 : tag ≠ "2")
    (hp : m.Publishable tr) (hk : k.Invariant tr) : senc(⟪pub tag,m⟫,k).Publishable tr := by
  have hm := pair_pub (pub_publishable tag tr) hp
  rw [esenc]
  refine senc_publishable hm.1 hk (.inl ⟨publishable_canFlow hm _, hm.2, ?_, ?_⟩)
  · intro _ _ _ _ eq _
    exact False.elim (h1 (pub_eq_pub.1 (pair_inj eq).1))
  · intro _ _ _ _ _ eq _
    exact False.elim (h2 (pub_eq_pub.1 (pair_inj eq).1))

private theorem first_send {A B na nb k : Bytes} {tr : ProofTrace} (hk : longKey B k tr)
    (hp : ⟪pub "1", A, na, nb⟫.Publishable tr) (good : contacted A B ⟪na,nb⟫ tr.erase) :
    senc(⟪pub "1", A, na, nb⟫,k).Publishable tr := by
  rw [esenc]
  refine senc_publishable hp.1 hk.1 ?_
  rcases hk.2.2 with use | flow
  · refine .inl ⟨publishable_canFlow hp _, hp.2, ?_, ?_⟩
    · intro a b x y eq ub
      have hh := tuple_inj sig_known rfl (by simp) eq
      simp only [List.cons.injEq, and_true, true_and] at hh
      obtain ⟨rfl,rfl,rfl⟩ := hh
      exact use_inj (use.symm.trans ub) ▸ good
    · intro _ _ _ _ _ eq _
      exact False.elim ((by decide : "1" ≠ "2") (pub_eq_pub.1 (pair_inj eq).1))
  · exact .inr ⟨hp, hk.1, flow⟩

private theorem first_read {A B na nb k : Bytes} {tr : ProofTrace} (hk : longKey B k tr)
    (hp : senc(⟪pub "1", A, na, nb⟫,k).Publishable tr) : contacted A B ⟪na,nb⟫ tr.erase := by
  rw [esenc] at hp
  obtain ⟨_, ⟨_, _, one, _⟩ | ⟨_, kp⟩⟩ := senc_inv hp
  · rcases hk.2.2 with use | flow
    · exact one A B na nb rfl use
    · exact .inr (.inr (hk.2.1 ▸ corrupt_of_canFlow flow))
  · exact .inr (.inr (hk.2.1 ▸ corrupt_of_canFlow kp.2))

private theorem second_send {A B n na nb k : Bytes} {tr : ProofTrace} (hk : longKey A k tr)
    (hp : ⟪pub "2", B, n, na, nb⟫.Publishable tr) (good : contacted A B ⟪na,nb⟫ tr.erase) :
    senc(⟪pub "2", B, n, na, nb⟫,k).Publishable tr := by
  rw [esenc]
  refine senc_publishable hp.1 hk.1 ?_
  rcases hk.2.2 with use | flow
  · refine .inl ⟨publishable_canFlow hp _, hp.2, ?_, ?_⟩
    · intro _ _ _ _ eq _
      exact False.elim ((by decide : "2" ≠ "1") (pub_eq_pub.1 (pair_inj eq).1))
    · intro a b v x y eq ua
      have hh := tuple_inj sig_known rfl (by simp) eq
      simp only [List.cons.injEq, and_true, true_and] at hh
      obtain ⟨rfl,rfl,rfl,rfl⟩ := hh
      exact use_inj (use.symm.trans ua) ▸ good
  · exact .inr ⟨hp, hk.1, flow⟩

private theorem second_read {A B n na nb k : Bytes} {tr : ProofTrace} (hk : longKey A k tr)
    (hp : senc(⟪pub "2", B, n, na, nb⟫,k).Publishable tr) : contacted A B ⟪na,nb⟫ tr.erase := by
  rw [esenc] at hp
  obtain ⟨_, ⟨_, _, _, two⟩ | ⟨_, kp⟩⟩ := senc_inv hp
  · rcases hk.2.2 with use | flow
    · exact two A B n na nb rfl use
    · exact .inr (.inl (hk.2.1 ▸ corrupt_of_canFlow flow))
  · exact .inr (.inl (hk.2.1 ▸ corrupt_of_canFlow kp.2))

private theorem init_ok : RuleInv Init (fun σ _ => (fun _ => owner σ.X, keyUse σ.X)) := ⟨by
  intro σ hs fr tr wf _ fresh _ _
  refine ⟨by simp [eventInv_mkInstance, Init, ActInv.inv], ?_⟩
  intro tr' le _ _
  refine ⟨?_, by simp [Init]⟩
  intro c hc
  simp only [Init, List.mem_singleton] at hc
  subst hc
  exact ⟨long_later le (fresh 0 (by decide)), isPub_publishable wf tr'⟩⟩

private theorem long_reveal : RuleInv Reveal_Longterm_Key (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  refine ⟨by simp [eventInv_mkInstance, Reveal_Longterm_Key, ActInv.inv], ?_⟩
  intro tr' le _ log
  have key := long_later le (pre (.persistent (.user (Fact.LongtermKey σ.sk σ.A))) (by simp [Reveal_Longterm_Key])).1
  obtain ⟨i, hi⟩ := actionAt_of_logged log (a := Action.Compromise σ.A) (by simp [Reveal_Longterm_Key])
  refine ⟨by simp [Reveal_Longterm_Key], ?_⟩
  intro o ho
  simp only [Reveal_Longterm_Key, List.mem_singleton] at ho
  subst ho
  exact ⟨key.1, by rw [key.2.1]; exact fun _ le _ => ⟨i, actionAt_later le hi⟩⟩⟩

private theorem short_reveal : RuleInv Reveal_Shortterm_Key (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  refine ⟨by simp [eventInv_mkInstance, Reveal_Shortterm_Key, ActInv.inv], ?_⟩
  intro tr' le _ _
  have kp := pre (.persistent (.user (Fact.ShorttermKey σ.kab σ.B σ.A))) (by simp [Reveal_Shortterm_Key])
  refine ⟨by simp [Reveal_Shortterm_Key], ?_⟩
  intro o ho
  simp only [Reveal_Shortterm_Key, List.mem_singleton] at ho
  subst ho
  exact Bytes.Publishable.mono_fast _ _ _ le kp⟩

private theorem a1_ok : RuleInv A_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr wf _ fresh _ _
  refine ⟨by simp [eventInv_mkInstance, A_1], ?_⟩
  intro tr' le _ _
  have nonce := lift3 le (fresh 0 (by decide))
  have hp : fr[0].Publishable tr' := ⟨nonce.1, by rw [nonce.2.1]; exact Label.canFlow_refl _ _⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [A_1, List.mem_singleton] at hc
    subst hc
    exact isPub_publishable wf.2 _
  intro m hm
  simp only [A_1, List.mem_singleton] at hm
  subst hm
  exact pair_pub (isPub_publishable wf.1 _) hp⟩

private theorem b1_ok : RuleInv B_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  refine ⟨by simp [eventInv_mkInstance, B_1, ActInv.inv], ?_⟩
  intro tr' le _ log
  have nonce := lift3 le (fresh 0 (by decide))
  have hp : fr[0].Publishable tr' := ⟨nonce.1, by rw [nonce.2.1]; exact Label.canFlow_refl _ _⟩
  have hk := pre (.persistent (.user (Fact.LongtermKey σ.ykbs σ.yB))) (by simp [B_1])
  have pair : ⟪σ.yA,σ.yna⟫.Publishable tr' := Bytes.Publishable.mono_fast _ tr tr' le
    (pre (.linear (.In _)) (by simp [B_1]))
  obtain ⟨ha, hn⟩ := pair_parts pair
  have ⟨j, hj⟩ := actionAt_of_logged log (a := Action.RunningB σ.yB σ.yA ⟪σ.yna,fr[0]⟫) (by simp [B_1] <;> rfl)
  have msg := first_send (long_later le hk.1) (pair_pub (pub_publishable "1" _) (pair_pub ha (pair_pub hn hp)))
    (.inl ⟨j, hj⟩)
  refine ⟨by simp [B_1, FactInv.inv], ?_⟩
  intro m hm
  simp only [B_1, List.mem_singleton] at hm
  subst hm
  exact pair_pub (Bytes.Publishable.mono_fast _ _ _ le hk.2) msg⟩

private theorem server_ok : RuleInv S_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  refine ⟨by simp [eventInv_mkInstance, S_1, ActInv.inv], ?_⟩
  intro tr' le _ _
  have fresh' := lift3 le (fresh 0 (by decide))
  have sess : fr[0].Publishable tr' := ⟨fresh'.1, by rw [fresh'.2.1]; exact Label.canFlow_refl _ _⟩
  have ka := pre (.persistent (.user (Fact.LongtermKey σ.zkas σ.zA))) (by simp [S_1])
  have kb := pre (.persistent (.user (Fact.LongtermKey σ.zkbs σ.zB))) (by simp [S_1])
  have hin : ⟪σ.zB,senc(⟪pub "1",σ.zA,σ.zna,σ.znb⟫,σ.zkbs)⟫.Publishable tr' :=
    Bytes.Publishable.mono_fast _ tr tr' le (pre (.linear (.In _)) (by simp [S_1]))
  have msg := (pair_parts hin).2
  have good := first_read (long_later le kb.1) msg
  have nonces := (pair_parts (pair_parts (plaintext msg)).2).2
  have a := Bytes.Publishable.mono_fast _ _ _ le ka.2
  have b := Bytes.Publishable.mono_fast _ _ _ le kb.2
  have response := second_send (long_later le ka.1)
    (pair_pub (pub_publishable "2" _) (pair_pub b (pair_pub sess nonces))) good
  refine ⟨by simp [S_1], ?_⟩
  intro m hm
  simp only [S_1, List.mem_singleton] at hm
  subst hm
  exact pair_pub response (other (by decide) (by decide) (pair_pub a sess) (long_later le kb.1).1)⟩

private theorem a2_ok : RuleInv A_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have hk := pre (.persistent (.user (Fact.LongtermKey σ.xkas σ.xA))) (by simp [A_2])
  have hin : ⟪senc(⟪pub "2",σ.xB,σ.xkab,σ.na,σ.xnb⟫,σ.xkas),σ.xcfw⟫.Publishable tr := pre (.linear (.In _)) (by simp [A_2])
  have msg := (pair_parts hin).1
  have good := second_read hk.1 msg
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> first | exact good | trivial
  intro tr' le _ _
  have mp := Bytes.Publishable.mono_fast _ _ _ le (plaintext msg)
  have ks := pair_parts (pair_parts (pair_parts mp).2).2
  have nonce := (pair_parts ks.2).2
  refine ⟨by simp [A_2], ?_⟩
  intro m hm
  simp only [A_2, List.mem_singleton] at hm
  subst hm
  exact pair_pub (Bytes.Publishable.mono_fast _ _ _ le (pair_parts hin).2)
    (other (by decide) (by decide) nonce ks.1.1)⟩


private theorem b2_ok : RuleInv B_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, B_2, ActInv.inv], fun _ _ _ _ => ⟨by simp [B_2], by simp [B_2]⟩⟩⟩

private theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨_, init_ok⟩ | exact ⟨_, long_reveal⟩ | exact ⟨_, short_reveal⟩
                  | exact ⟨_, a1_ok⟩ | exact ⟨_, b1_ok⟩ | exact ⟨_, server_ok⟩
                  | exact ⟨_, a2_ok⟩ | exact ⟨_, b2_ok⟩

private theorem authenticated : noninjectiveagreement_A := by
  intro tr hr _ _ A B t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr hr
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  change contacted A B t (trP.prefix i).erase at hev
  rw [Trace.erase_prefix] at hev
  rcases hev with ⟨j,hj⟩ | ⟨j,hj⟩ | ⟨j,hj⟩
  · exact .inl ⟨j, (actionAt_prefix hj).2, (actionAt_prefix hj).1⟩
  · exact .inr (.inl ⟨j, (actionAt_prefix hj).2⟩)
  · exact .inr (.inr ⟨j, (actionAt_prefix hj).2⟩)

end Yahalom.InitiatorAgreement

namespace Yahalom

theorem noninjectiveagreement_A_proof : noninjectiveagreement_A := InitiatorAgreement.authenticated

end Yahalom
