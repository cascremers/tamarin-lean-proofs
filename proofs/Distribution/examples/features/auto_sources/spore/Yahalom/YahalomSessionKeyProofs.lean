import Distribution.examples.features.auto_sources.spore.Yahalom.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace Yahalom

#tamarin_proof_traces

def owner (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.Compromise A))
  isCorrupt_mono _ _ le := fun ⟨i, h⟩ => ⟨i, actionAt_later le h⟩

abbrev owners (A B : Bytes) := (owner A).join (owner B)

/-- The responder's ticket contains the new key. The BAN variant also binds
its responder nonce in the same field. -/
private def ticketField (n _nonce : Bytes) : Bytes := n

instance preds : AppPreds where
  encPred _ _ _ := False
  encPredK key _ m tr :=
    (∃ peer n tail, m = ⟪pub "2", peer, n, tail⟫ ∧ n.WellFormed tr ∧
      n.label tr = (key.label tr).join (owner peer) ∧ tail.WellFormed tr ∧
      (tail.label tr).CanFlow Label.pub tr.erase) ∨
    (∃ peer n nonce, m = ⟪pub "3", peer, ticketField n nonce⟫ ∧ n.WellFormed tr ∧
      n.label tr = (key.label tr).join (owner peer)) ∨
    (∃ tag tail, m = ⟪tag, tail⟫ ∧ tag ≠ pub "2" ∧ tag ≠ pub "3" ∧
      (m.label tr).CanFlow Label.pub tr.erase)
  signPred _ _ _ := False
  hashPred _ _ := False
  commit _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intros; assumption
  signPred_later := by intros; assumption
  hashPred_later := by intros; assumption
  encPredK_later := .inr (by
    intro _ _ _ k u m tr tr' hk hm le h
    rcases h with ⟨p, n, ticket, eq, wf, lab, wt, flow⟩ | ⟨p, n, t, eq, wf, lab⟩ | ⟨tag, tail, eq, h1, h2, flow⟩
    · exact .inl ⟨p, n, ticket, eq, Bytes.WellFormed.mono _ _ _ le wf, by
        rw [← Bytes.label.mono n tr tr' le wf, ← Bytes.label.mono k tr tr' le hk]; exact lab,
        Bytes.WellFormed.mono _ _ _ le wt, by
          rw [← Bytes.label.mono ticket tr tr' le wt]
          exact Label.CanFlow.mono _ _ _ _ (Trace.erase.mono _ _ le) flow⟩
    · exact .inr (.inl ⟨p, n, t, eq, Bytes.WellFormed.mono _ _ _ le wf, by
        rw [← Bytes.label.mono n tr tr' le wf, ← Bytes.label.mono k tr tr' le hk]; exact lab⟩)
    · exact .inr (.inr ⟨tag, tail, eq, h1, h2, by
        rw [← Bytes.label.mono m tr tr' le hm]
        exact Label.CanFlow.mono _ _ _ _ (Trace.erase.mono _ _ le) flow⟩))

#tamarin_proof_bytes

abbrev keyAt (key : Bytes) (L : Label) (tr : ProofTrace) :=
  key.Invariant tr ∧ key.label tr = L

private theorem key_later {key : Bytes} {L : Label} {tr tr' : ProofTrace}
    (le : tr ≤ tr') (h : keyAt key L tr) : keyAt key L tr' :=
  ⟨Bytes.Invariant.mono_fast _ _ _ le h.1, by
    rw [← Bytes.label.mono key tr tr' le (Bytes.wellFormed_of_invariant _ _ h.1)]; exact h.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .LongtermKey k A => keyAt k (owner A) tr ∧ A.Publishable tr
    | .ShorttermKey k A B => keyAt k (owners A B) tr
    | _ => True
  inv_later := by
    intro f tr tr' le h
    cases f <;> first | exact key_later le h | exact ⟨key_later le h.1, Bytes.Publishable.mono_fast _ _ _ le h.2⟩ | trivial

abbrev safeKey (A B k : Bytes) (tr : ProofTrace) :=
  keyAt k (owners A B) tr ∨ (owners A B).IsCorrupt tr.erase

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Secret A B k => safeKey A B k tr
    | _ => True

#tamarin_proof_invariant

private theorem esenc (xs : List Bytes) : app sig "senc" xs = node "senc" xs := app_free sig_known rfl (by decide)

private theorem pair_inj {a b c d : Bytes} (eq : ⟪a,b⟫ = ⟪c,d⟫) : a = c ∧ b = d := by
  simpa using tuple_inj sig_known rfl (xs := [a,b]) (ys := [c,d]) rfl eq

private theorem ticket_inj {a b x y : Bytes} (eq : ticketField a x = ticketField b y) : a = b := eq
private theorem ticket_inv {n nonce : Bytes} {tr : ProofTrace} (h : (ticketField n nonce).Invariant tr) :
    n.Invariant tr := h
private theorem ticket_shape {n nonce : Bytes} {tr : ProofTrace} {L : Label}
    (hn : n.Invariant tr) (flow : (n.label tr).CanFlow L tr.erase) (_ : nonce.Publishable tr) :
    (ticketField n nonce).Invariant tr ∧ ((ticketField n nonce).label tr).CanFlow L tr.erase := ⟨hn, flow⟩

private theorem init_ok : RuleInv Init (fun σ _ => (fun _ => owner σ.X, Usage.nothing)) := ⟨by
  intro σ hs fr tr wf _ fresh _ _
  refine ⟨by simp [eventInv_mkInstance, Init, ActInv.inv], ?_⟩
  intro tr' le _ _
  refine ⟨?_, by simp [Init]⟩
  intro c hc
  simp only [Init, List.mem_singleton] at hc
  subst hc
  exact ⟨key_later le ⟨(fresh 0 (by decide)).1, (fresh 0 (by decide)).2.1⟩, isPub_publishable wf tr'⟩⟩

private theorem long_reveal : RuleInv Reveal_Longterm_Key (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  refine ⟨by simp [eventInv_mkInstance, Reveal_Longterm_Key, ActInv.inv], ?_⟩
  intro tr' le _ log
  have key := key_later le (pre (.persistent (.user (Fact.LongtermKey σ.sk σ.A))) (by simp [Reveal_Longterm_Key])).1
  obtain ⟨i, hi⟩ := actionAt_of_logged log (a := Action.Compromise σ.A) (by simp [Reveal_Longterm_Key])
  refine ⟨by simp [Reveal_Longterm_Key], ?_⟩
  intro o ho
  simp only [Reveal_Longterm_Key, List.mem_singleton] at ho
  subst ho
  exact ⟨key.1, by rw [key.2]; exact fun _ le _ => ⟨i, actionAt_later le hi⟩⟩⟩

private theorem short_reveal : RuleInv Reveal_Shortterm_Key (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  refine ⟨by simp [eventInv_mkInstance, Reveal_Shortterm_Key, ActInv.inv], ?_⟩
  intro tr' le _ log
  have key := key_later le (pre (.persistent (.user (Fact.ShorttermKey σ.kab σ.B σ.A))) (by simp [Reveal_Shortterm_Key]))
  obtain ⟨i, hi⟩ := actionAt_of_logged log (a := Action.Compromise σ.B) (by simp [Reveal_Shortterm_Key])
  refine ⟨by simp [Reveal_Shortterm_Key], ?_⟩
  intro o ho
  simp only [Reveal_Shortterm_Key, List.mem_singleton] at ho
  subst ho
  exact ⟨key.1, by rw [key.2]; exact fun _ le _ => .inl ⟨i, actionAt_later le hi⟩⟩⟩

private theorem pair_pub {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    ⟪a,b⟫.Publishable tr :=
  tuple_publishable sig_known rfl (by simp) (by simpa using And.intro ha hb)

private theorem pair_parts {a b : Bytes} {tr : ProofTrace} (h : ⟪a,b⟫.Publishable tr) :
    a.Publishable tr ∧ b.Publishable tr :=
  ⟨tuple_args_publishable sig_known rfl h (by simp) a (by simp), tuple_args_publishable sig_known rfl h (by simp) b (by simp)⟩

private theorem send_public {tag : String} {m k : Bytes} {tr : ProofTrace} (h2 : tag ≠ "2") (h3 : tag ≠ "3")
    (hp : m.Publishable tr) (hk : k.Invariant tr) : senc(⟪pub tag,m⟫,k).Publishable tr := by
  have hm := pair_pub (pub_publishable tag tr) hp
  rw [esenc]
  exact senc_publishable hm.1 hk (.inl ⟨publishable_canFlow hm _, .inr (.inr
    ⟨_, _, rfl, fun e => h2 (pub_eq_pub.1 e), fun e => h3 (pub_eq_pub.1 e), hm.2⟩)⟩)

private theorem read_public {n k : Bytes} {tr : ProofTrace} (hp : senc(⟪pub "1",n⟫,k).Publishable tr) :
    n.Publishable tr := by
  rw [esenc] at hp
  obtain ⟨hi, ⟨_, pred⟩ | ⟨hm, _⟩⟩ := senc_inv hp
  · rcases pred with ⟨_, _, _, eq, _⟩ | ⟨_, _, _, eq, _⟩ | ⟨_, _, _, _, _, flow⟩
    · exact False.elim ((by decide : "1" ≠ "2") (pub_eq_pub.1 (pair_inj eq).1))
    · exact False.elim ((by decide : "1" ≠ "3") (pub_eq_pub.1 (pair_inj eq).1))
    · exact (pair_parts ⟨hi, flow⟩).2
  · exact (pair_parts hm).2

private theorem make_reply {A B n tail k : Bytes} {tr : ProofTrace}
    (hn : keyAt n (owners A B) tr) (hb : B.Publishable tr) (ht : tail.Publishable tr)
    (hk : keyAt k (owner A) tr) : senc(⟪pub "2", B, n, tail⟫, k).Publishable tr := by
  have tag := pub_publishable "2" tr
  rw [esenc]
  refine senc_publishable (tuple_Invariant sig_known rfl (by simp) ?_) hk.1 (.inl
    ⟨tuple_canFlow sig_known rfl (by simp) ?_, .inl ⟨B, n, tail, rfl, Bytes.wellFormed_of_invariant _ _ hn.1,
      by rw [hn.2, hk.2], Bytes.wellFormed_of_invariant _ _ ht.1, ht.2⟩⟩)
  · simpa using And.intro tag.1 ⟨hb.1, hn.1, ht.1⟩
  · have flow : (n.label tr).CanFlow (k.label tr) tr.erase := by
      rw [hn.2, hk.2]; exact Label.join_canFlow_left _ _ _
    simpa using And.intro (publishable_canFlow tag (k.label tr))
      ⟨publishable_canFlow hb (k.label tr), flow, publishable_canFlow ht (k.label tr)⟩

private theorem make_ticket {A B n nonce k : Bytes} {tr : ProofTrace}
    (hn : keyAt n (owners A B) tr) (ha : A.Publishable tr) (hp : nonce.Publishable tr)
    (hk : keyAt k (owner B) tr) : senc(⟪pub "3", A, ticketField n nonce⟫, k).Publishable tr := by
  have tag := pub_publishable "3" tr
  have flow : (n.label tr).CanFlow (k.label tr) tr.erase := by
    rw [hn.2, hk.2]; exact Label.join_canFlow_right _ _ _
  have field := ticket_shape hn.1 flow hp
  rw [esenc]
  refine senc_publishable (tuple_Invariant sig_known rfl (by simp) ?_) hk.1 (.inl
    ⟨tuple_canFlow sig_known rfl (by simp) ?_, .inr (.inl ⟨A, n, nonce, rfl,
      Bytes.wellFormed_of_invariant _ _ hn.1, by rw [hn.2, hk.2, Label.join_comm]⟩)⟩)
  · simpa using And.intro tag.1 ⟨ha.1, field.1⟩
  · simpa using And.intro (publishable_canFlow tag (k.label tr)) ⟨publishable_canFlow ha (k.label tr), field.2⟩

private theorem read_reply {A B n tail k : Bytes} {tr : ProofTrace} (hk : keyAt k (owner A) tr)
    (hp : senc(⟪pub "2", B, n, tail⟫, k).Publishable tr) :
    safeKey A B n tr ∧ n.Invariant tr ∧ tail.Publishable tr := by
  rw [esenc] at hp
  obtain ⟨hi, pred⟩ := senc_inv hp
  have hki := tuple_args_Invariant sig_known rfl hi n (by simp)
  rcases pred with ⟨_, ⟨_, _, _, eq, _, lab, _, flow⟩ | ⟨_, _, _, eq, _⟩ | ⟨_,_,eq,ne,_,_⟩⟩ | ⟨hm, kp⟩
  · have h := tuple_inj sig_known rfl (by simp) eq
    simp only [List.cons.injEq, and_true, true_and] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨.inl ⟨hki, by rw [lab,hk.2]⟩, hki, tuple_args_Invariant sig_known rfl hi tail (by simp), flow⟩
  · exact False.elim ((by decide : "2" ≠ "3") (pub_eq_pub.1 (pair_inj eq).1))
  · exact False.elim (ne (pair_inj eq).1.symm)
  · exact ⟨.inr (.inl (hk.2 ▸ corrupt_of_canFlow kp.2)), hki,
      tuple_args_publishable sig_known rfl hm (by simp) tail (by simp)⟩

private theorem read_ticket {A B n nonce k : Bytes} {tr : ProofTrace} (hk : keyAt k (owner B) tr)
    (hp : senc(⟪pub "3", A, ticketField n nonce⟫, k).Publishable tr) : safeKey B A n tr := by
  rw [esenc] at hp
  obtain ⟨hi, ⟨_, pred⟩ | ⟨_, kp⟩⟩ := senc_inv hp
  · rcases pred with ⟨_, _, _, eq, _⟩ | ⟨p, v, nn, eq, _, lab⟩ | ⟨_, _, eq, _, ne, _⟩
    · exact False.elim ((by decide : "3" ≠ "2") (pub_eq_pub.1 (pair_inj eq).1))
    · obtain ⟨rfl, he⟩ := pair_inj (pair_inj eq).2
      have hv := ticket_inj he
      exact .inl ⟨ticket_inv (tuple_args_Invariant sig_known rfl hi (ticketField n nonce) (by simp)), hv ▸ lab.trans (by rw [hk.2])⟩
    · exact False.elim (ne (pair_inj eq).1.symm)
  · exact .inr (.inl (hk.2 ▸ corrupt_of_canFlow kp.2))

private theorem a1_ok : RuleInv A_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr wf _ fresh _ _
  refine ⟨by simp [eventInv_mkInstance, A_1], ?_⟩
  intro tr' le _ _
  have nonce := lift3 le (fresh 0 (by decide))
  have hp : fr[0].Publishable tr' := ⟨nonce.1, by rw [nonce.2.1]; exact Label.canFlow_refl _ _⟩
  refine ⟨by simp [A_1, FactInv.inv], ?_⟩
  intro m hm
  simp only [A_1, List.mem_singleton] at hm
  subst hm
  exact pair_pub (isPub_publishable wf.1 _) hp⟩

private theorem b1_ok : RuleInv B_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  refine ⟨by simp [eventInv_mkInstance, B_1, ActInv.inv], ?_⟩
  intro tr' le _ _
  have nonce := lift3 le (fresh 0 (by decide))
  have hp : fr[0].Publishable tr' := ⟨nonce.1, by rw [nonce.2.1]; exact Label.canFlow_refl _ _⟩
  have hk := pre (.persistent (.user (Fact.LongtermKey σ.ykbs σ.yB))) (by simp [B_1])
  have pair : ⟪σ.yA,σ.yna⟫.Publishable tr' := Bytes.Publishable.mono_fast _ tr tr' le
    (pre (.linear (.In _)) (by simp [B_1]))
  obtain ⟨ha, hn⟩ := pair_parts pair
  have key := key_later le hk.1
  refine ⟨by simp [B_1, FactInv.inv], ?_⟩
  intro m hm
  simp only [B_1, List.mem_singleton] at hm
  subst hm
  exact pair_pub (Bytes.Publishable.mono_fast _ _ _ le hk.2) (send_public (by decide) (by decide) (pair_pub ha (pair_pub hn hp)) key.1)⟩

private theorem server_ok : RuleInv S_1 (fun σ _ => (fun _ => owners σ.zA σ.zB, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  refine ⟨by simp [eventInv_mkInstance, S_1, ActInv.inv], ?_⟩
  intro tr' le _ _
  have kA := pre (.persistent (.user (Fact.LongtermKey σ.zkas σ.zA))) (by simp [S_1])
  have kB := pre (.persistent (.user (Fact.LongtermKey σ.zkbs σ.zB))) (by simp [S_1])
  have sess : keyAt fr[0] (owners σ.zA σ.zB) tr' :=
    key_later le ⟨(fresh 0 (by decide)).1, (fresh 0 (by decide)).2.1⟩
  have hin : ⟪σ.zB,senc(⟪pub "1",σ.zA,σ.zna,σ.znb⟫,σ.zkbs)⟫.Publishable tr' := Bytes.Publishable.mono_fast _ tr tr' le
    (pre (.linear (.In _)) (by simp [S_1]))
  have req := pair_parts (read_public (pair_parts hin).2)
  have reply := make_reply sess (Bytes.Publishable.mono_fast _ _ _ le kB.2) req.2 (key_later le kA.1)
  have ticket := make_ticket sess req.1 (pair_parts req.2).2 (key_later le kB.1)
  refine ⟨by simp [S_1], ?_⟩
  intro m hm
  simp only [S_1, List.mem_singleton] at hm
  subst hm
  exact pair_pub reply ticket⟩

private theorem a2_ok : RuleInv A_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have hk := pre (.persistent (.user (Fact.LongtermKey σ.xkas σ.xA))) (by simp [A_2])
  have hin : ⟪senc(⟪pub "2",σ.xB,σ.xkab,σ.na,σ.xnb⟫,σ.xkas),σ.xcfw⟫.Publishable tr := pre (.linear (.In _)) (by simp [A_2])
  obtain ⟨safe, ki, tail⟩ := read_reply hk.1 (pair_parts hin).1
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> first | exact safe | trivial
  intro tr' le _ _
  refine ⟨by simp [A_2], ?_⟩
  intro m hm
  simp only [A_2, List.mem_singleton] at hm
  subst hm
  have nonce := Bytes.Publishable.mono_fast _ tr tr' le (pair_parts tail).2
  exact pair_pub (Bytes.Publishable.mono_fast _ _ _ le (pair_parts hin).2)
    (send_public (by decide) (by decide) nonce (Bytes.Invariant.mono_fast _ _ _ le ki))⟩

private theorem b2_ok : RuleInv B_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have hk := pre (.persistent (.user (Fact.LongtermKey σ.ykbs σ.yB))) (by simp [B_2])
  have hin : ⟪senc(⟪pub "3",σ.yA,σ.ykab⟫,σ.ykbs),senc(⟪pub "4",σ.nb⟫,σ.ykab)⟫.Publishable tr := pre (.linear (.In _)) (by simp [B_2])
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [B_2], by simp [B_2]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [B_2, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · trivial
  · exact read_ticket (nonce := σ.nb) hk.1 (pair_parts hin).1⟩

private theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨_, init_ok⟩ | exact ⟨_, long_reveal⟩ | exact ⟨_, short_reveal⟩
                  | exact ⟨_, a1_ok⟩ | exact ⟨_, b1_ok⟩ | exact ⟨_, server_ok⟩
                  | exact ⟨_, a2_ok⟩ | exact ⟨_, b2_ok⟩

theorem secrecy_proof : secrecy := by
  intro tr hr _ _ A B n i hi
  by_cases hb : ∃ j, ActionAt tr j (LAction.user (Action.Compromise B))
  · exact .inr (.inl hb)
  by_cases ha : ∃ j, ActionAt tr j (LAction.user (Action.Compromise A))
  · exact .inr (.inr ha)
  left
  rintro ⟨j, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr hr
  have honest : ¬ (owners A B).IsCorrupt trP.erase := fun h => h.elim ha hb
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  change keyAt n (owners A B) (trP.prefix i) ∨ _ at hev
  rcases hev with hk | hc
  · obtain ⟨rj, hrj, hmemj⟩ := hj
    have pub : n.Publishable (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmemj
    have known := Bytes.Publishable.mono_fast _ _ _ (Trace.prefix_le trP j) pub
    have key := key_later (Trace.prefix_le trP i) hk
    exact honest (key.2 ▸ corrupt_of_canFlow known.2)
  · exact honest ((owners A B).isCorrupt_mono _ _ (Trace.erase.mono _ _ (Trace.prefix_le trP i)) hc)

end Yahalom
