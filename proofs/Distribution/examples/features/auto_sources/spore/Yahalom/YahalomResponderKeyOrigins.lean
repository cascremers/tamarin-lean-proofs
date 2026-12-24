import Distribution.examples.features.auto_sources.spore.Yahalom.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace Yahalom.ResponderAgreement

#tamarin_proof_traces

def longUse (p : Bytes) : Usage := { type := "YahalomLongTerm", tag := "", data := some p }
def sessionUse (a b : Bytes) : Usage := { type := "YahalomSession", tag := "", data := some (node "pair" [a,b]) }

private theorem long_inj {a b : Bytes} (eq : longUse a = longUse b) : a = b := by simpa [longUse] using eq
private theorem session_inj {a b c d : Bytes} (eq : sessionUse a b = sessionUse c d) : a = c ∧ b = d := by
  have he : node "pair" [a,b] = node "pair" [c,d] := by simpa [sessionUse] using eq
  simpa using (node_inj he).2

def owner (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.Compromise A))
  isCorrupt_mono _ _ le := fun ⟨i, h⟩ => ⟨i, actionAt_later le h⟩

abbrev owners (A B : Bytes) := (owner A).join (owner B)

def observed (a : Action) (tr : ExecTrace) := ∃ i, ActionAt tr i (LAction.user a)

private theorem observed_later {a : Action} {tr tr' : ExecTrace} (le : tr ≤ tr') (h : observed a tr) :
    observed a tr' := let ⟨i, hi⟩ := h; ⟨i, actionAt_later le hi⟩

def publicInfo [Bytes.WellFormed.Def] [Bytes.label.Def] (m : Bytes) (tr : ProofTrace) :=
  m.WellFormed tr ∧ (m.label tr).CanFlow Label.pub tr.erase

def sessionInfo [Bytes.WellFormed.Def] [Bytes.label.Def] [Bytes.usage.Def] (A B k : Bytes) (tr : ProofTrace) :=
  k.WellFormed tr ∧ k.label tr = owners A B ∧ k.HasUsage (sessionUse A B) tr

private def ack (_A _B nb : Bytes) : Bytes := ⟪pub "4",nb⟫

instance authPreds : AppPreds where
  encPred _ _ _ := False
  encPredK key u m tr :=
    (∃ tail, m = ⟪pub "1",tail⟫ ∧ publicInfo tail tr) ∨
    (∃ A B k tail, m = ⟪pub "2",B,k,tail⟫ ∧ u = longUse A ∧ sessionInfo A B k tr ∧ publicInfo tail tr) ∨
    (∃ A B k, m = ⟪pub "3",A,k⟫ ∧ u = longUse B ∧ sessionInfo A B k tr) ∨
    (∃ A B na nb, m = ack A B nb ∧ u = sessionUse A B ∧ observed (Action.RunningA A B ⟪key,na,nb⟫) tr.erase)
  signPred _ _ _ := False
  hashPred _ _ := False
  commit _ := False

instance authPredsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intros; assumption
  signPred_later := by intros; assumption
  hashPred_later := by intros; assumption
  encPredK_later := .inr (by
    intro _ _ _ key u m tr tr' _ _ le h
    have e := Trace.erase.mono _ _ le
    have pubinfo {v} (h : publicInfo v tr) : publicInfo v tr' :=
      ⟨Bytes.WellFormed.mono _ _ _ le h.1, by rw [← Bytes.label.mono v tr tr' le h.1]; exact Label.CanFlow.mono _ _ _ _ e h.2⟩
    have sess {a b k} (h : sessionInfo a b k tr) : sessionInfo a b k tr' :=
      ⟨Bytes.WellFormed.mono _ _ _ le h.1, by rw [← Bytes.label.mono k tr tr' le h.1]; exact h.2.1,
        Bytes.HasUsage.mono _ _ _ _ h.1 le h.2.2⟩
    rcases h with ⟨tail,eq,p⟩ | ⟨a,b,k,tail,eq,use,sk,p⟩ | ⟨a,b,k,eq,use,sk⟩ | ⟨a,b,na,nb,eq,use,run⟩
    · exact .inl ⟨tail,eq,pubinfo p⟩
    · exact .inr (.inl ⟨a,b,k,tail,eq,use,sess sk,pubinfo p⟩)
    · exact .inr (.inr (.inl ⟨a,b,k,eq,use,sess sk⟩))
    · exact .inr (.inr (.inr ⟨a,b,na,nb,eq,use,observed_later e run⟩)))

#tamarin_proof_bytes

abbrev tagged (k : Bytes) (L : Label) (u : Usage) (tr : ProofTrace) :=
  k.Invariant tr ∧ k.label tr = L ∧ k.HasUsage u tr

abbrev long (A k : Bytes) := tagged k (owner A) (longUse A)
abbrev session (A B k : Bytes) := tagged k (owners A B) (sessionUse A B)

def accepted (A B k : Bytes) (tr : ProofTrace) :=
  session A B k tr ∨ (k.Publishable tr ∧ (owners A B).IsCorrupt tr.erase)

private theorem accepted_later {A B k : Bytes} {tr tr' : ProofTrace} (le : tr ≤ tr') (h : accepted A B k tr) :
    accepted A B k tr' :=
  h.imp (lift3 le) (fun ⟨p,c⟩ => ⟨Bytes.Publishable.mono_fast _ _ _ le p,
    (owners A B).isCorrupt_mono _ _ (Trace.erase.mono _ _ le) c⟩)

instance authFacts : FactInv Fact where
  inv f tr := match f with
    | .LongtermKey k A => long A k tr ∧ A.Publishable tr
    | .ShorttermKey k _ _ => k.Publishable tr
    | .StateA1 _ B _ => B.Publishable tr
    | _ => True
  inv_later := by
    intro f tr tr' le h
    cases f <;> first | exact ⟨lift3 le h.1, Bytes.Publishable.mono_fast _ _ _ le h.2⟩
                      | exact Bytes.Publishable.mono_fast _ _ _ le h | trivial

abbrev candidate (A B k nb : Bytes) (tr : ExecTrace) :=
  (∃ na, observed (Action.RunningA A B ⟪k,na,nb⟫) tr) ∨ (owners A B).IsCorrupt tr

instance authActions : ActInv Action where
  inv a _ tr := match a with
    | .CommitB B A t => ∃ k na nb, t = ⟪k,na,nb⟫ ∧ candidate A B k nb tr.erase
    | _ => True

#tamarin_proof_invariant

private theorem esenc (xs : List Bytes) : app sig "senc" xs = node "senc" xs := app_free sig_known rfl (by decide)

private theorem pair_inj {a b c d : Bytes} (eq : ⟪a,b⟫ = ⟪c,d⟫) : a = c ∧ b = d := by
  simpa using tuple_inj sig_known rfl (xs := [a,b]) (ys := [c,d]) rfl eq

private theorem ack_nonce {A B x y : Bytes} (eq : ack A B x = ack A B y) : x = y := by
  exact (pair_inj eq).2

private theorem tag_ne {a b : String} {x y : Bytes} (h : a ≠ b) : ⟪pub a,x⟫ ≠ ⟪pub b,y⟫ :=
  fun eq => h (pub_eq_pub.1 (pair_inj eq).1)

private theorem pub_info {m : Bytes} {tr : ProofTrace} (hp : m.Publishable tr) : publicInfo m tr :=
  ⟨Bytes.wellFormed_of_invariant _ _ hp.1, hp.2⟩

private theorem sess_info {A B k : Bytes} {tr : ProofTrace} (h : session A B k tr) : sessionInfo A B k tr :=
  ⟨Bytes.wellFormed_of_invariant _ _ h.1, h.2⟩

private theorem encrypt {k m : Bytes} {tr : ProofTrace} {L : Label} {u : Usage}
    (hk : tagged k L u tr) (hm : m.Invariant tr) (hf : (m.label tr).CanFlow (k.label tr) tr.erase)
    (honest : AppPreds.encPredK k u m tr) : senc(m,k).Publishable tr := by
  rw [esenc]
  refine senc_publishable hm hk.1 ?_
  rcases hk.2.2 with use | flow
  · exact .inl ⟨hf, use ▸ honest⟩
  · exact .inr ⟨⟨hm, Label.canFlow_trans _ _ _ _ hf flow⟩, hk.1, flow⟩

private theorem decrypt {k m : Bytes} {tr : ProofTrace} {L : Label} {u : Usage}
    (hk : tagged k L u tr) (hp : senc(m,k).Publishable tr) :
    m.Invariant tr ∧ (AppPreds.encPredK k u m tr ∨ (m.Publishable tr ∧ L.IsCorrupt tr.erase)) := by
  rw [esenc] at hp
  obtain ⟨hm, ⟨hf, pred⟩ | ⟨mp, kp⟩⟩ := senc_inv hp
  · rcases hk.2.2 with use | flow
    · exact ⟨hm, .inl (use ▸ pred)⟩
    · exact ⟨hm, .inr ⟨⟨hm, Label.canFlow_trans _ _ _ _ hf flow⟩, hk.2.1 ▸ corrupt_of_canFlow flow⟩⟩
  · exact ⟨hm, .inr ⟨mp, hk.2.1 ▸ corrupt_of_canFlow kp.2⟩⟩

private theorem init_ok : RuleInv Init (fun σ _ => (fun _ => owner σ.X, longUse σ.X)) := ⟨by
  intro σ hs fr tr wf _ fresh _ _
  refine ⟨by simp [eventInv_mkInstance, Init, ActInv.inv], ?_⟩
  intro tr' le _ _
  refine ⟨?_, by simp [Init]⟩
  intro c hc
  simp only [Init, List.mem_singleton] at hc
  subst hc
  exact ⟨lift3 le (fresh 0 (by decide)), isPub_publishable wf tr'⟩⟩

private theorem long_reveal : RuleInv Reveal_Longterm_Key (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  refine ⟨by simp [eventInv_mkInstance, Reveal_Longterm_Key, ActInv.inv], ?_⟩
  intro tr' le _ log
  have key := lift3 le (pre (.persistent (.user (Fact.LongtermKey σ.sk σ.A))) (by simp [Reveal_Longterm_Key])).1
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

private theorem pair_pub {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    ⟪a,b⟫.Publishable tr :=
  tuple_publishable sig_known rfl (by simp) (by simpa using And.intro ha hb)

private theorem pair_parts {a b : Bytes} {tr : ProofTrace} (h : ⟪a,b⟫.Publishable tr) :
    a.Publishable tr ∧ b.Publishable tr :=
  ⟨tuple_args_publishable sig_known rfl h (by simp) a (by simp), tuple_args_publishable sig_known rfl h (by simp) b (by simp)⟩

private theorem enc_public {m k : Bytes} {tr : ProofTrace} (hp : m.Publishable tr) (hk : k.Publishable tr) :
    senc(m,k).Publishable tr := by rw [esenc]; exact senc_publishable hp.1 hk.1 (.inr ⟨hp,hk⟩)

private theorem dec_public {m k : Bytes} {tr : ProofTrace} (hp : senc(m,k).Publishable tr) (hk : k.Publishable tr) :
    m.Publishable tr := by
  rw [esenc] at hp
  obtain ⟨hm, ⟨hf, _⟩ | ⟨plain,_⟩⟩ := senc_inv hp
  · exact ⟨hm, Label.canFlow_trans _ _ _ _ hf hk.2⟩
  · exact plain

private theorem request {tail k : Bytes} {tr : ProofTrace} (hp : tail.Publishable tr) (hk : k.Invariant tr) :
    senc(⟪pub "1",tail⟫,k).Publishable tr := by
  have hm := pair_pub (pub_publishable "1" tr) hp
  rw [esenc]
  exact senc_publishable hm.1 hk (.inl ⟨publishable_canFlow hm _, .inl ⟨tail,rfl,pub_info hp⟩⟩)

private theorem read_request {tail k : Bytes} {tr : ProofTrace} (hp : senc(⟪pub "1",tail⟫,k).Publishable tr) :
    tail.Publishable tr := by
  rw [esenc] at hp
  obtain ⟨hi, ⟨_, pred⟩ | ⟨hm,_⟩⟩ := senc_inv hp
  · rcases pred with ⟨v,eq,p⟩ | ⟨_,_,_,_,eq,_⟩ | ⟨_,_,_,eq,_⟩ | ⟨_,_,_,_,eq,_⟩
    · obtain rfl := (pair_inj eq).2
      exact ⟨tuple_args_Invariant sig_known rfl hi tail (by simp),p.2⟩
    all_goals exact False.elim (tag_ne (by decide) eq)
  · exact (pair_parts hm).2

private theorem make_reply {A B n tail k : Bytes} {tr : ProofTrace}
    (hn : session A B n tr) (hb : B.Publishable tr) (ht : tail.Publishable tr)
    (hk : long A k tr) : senc(⟪pub "2", B, n, tail⟫, k).Publishable tr := by
  have tag := pub_publishable "2" tr
  refine encrypt hk (tuple_Invariant sig_known rfl (by simp) ?_) (tuple_canFlow sig_known rfl (by simp) ?_)
    (.inr (.inl ⟨A,B,n,tail,rfl,rfl,sess_info hn,pub_info ht⟩))
  · simpa using And.intro tag.1 ⟨hb.1, hn.1, ht.1⟩
  · have flow : (n.label tr).CanFlow (k.label tr) tr.erase := by
      rw [hn.2.1,hk.2.1]; exact Label.join_canFlow_left _ _ _
    simpa using And.intro (publishable_canFlow tag (k.label tr))
      ⟨publishable_canFlow hb (k.label tr), flow, publishable_canFlow ht (k.label tr)⟩

private theorem make_ticket {A B n k : Bytes} {tr : ProofTrace}
    (hn : session A B n tr) (ha : A.Publishable tr) (hk : long B k tr) : senc(⟪pub "3", A, n⟫, k).Publishable tr := by
  have tag := pub_publishable "3" tr
  refine encrypt hk (tuple_Invariant sig_known rfl (by simp) ?_) (tuple_canFlow sig_known rfl (by simp) ?_)
    (.inr (.inr (.inl ⟨A,B,n,rfl,rfl,sess_info hn⟩)))
  · simpa using And.intro tag.1 ⟨ha.1, hn.1⟩
  · have flow : (n.label tr).CanFlow (k.label tr) tr.erase := by
      rw [hn.2.1,hk.2.1]; exact Label.join_canFlow_right _ _ _
    simpa using And.intro (publishable_canFlow tag (k.label tr)) ⟨publishable_canFlow ha (k.label tr),flow⟩

private theorem read_reply {A B n tail k : Bytes} {tr : ProofTrace} (hk : long A k tr)
    (hp : senc(⟪pub "2",B,n,tail⟫,k).Publishable tr) : accepted A B n tr ∧ tail.Publishable tr := by
  obtain ⟨hi,pred | ⟨hm,hc⟩⟩ := decrypt hk hp
  · rcases pred with ⟨_,eq,_⟩ | ⟨a,b,v,t,eq,use,sk,p⟩ | ⟨_,_,_,eq,_⟩ | ⟨_,_,_,_,eq,_⟩
    · exact False.elim (tag_ne (by decide) eq)
    · obtain rfl := long_inj use
      have hh := tuple_inj sig_known rfl (by simp) eq
      simp only [List.cons.injEq, and_true, true_and] at hh
      obtain ⟨rfl,rfl,rfl⟩ := hh
      exact ⟨.inl ⟨tuple_args_Invariant sig_known rfl hi n (by simp),sk.2⟩,
        tuple_args_Invariant sig_known rfl hi tail (by simp),p.2⟩
    all_goals exact False.elim (tag_ne (by decide) eq)
  · exact ⟨.inr ⟨tuple_args_publishable sig_known rfl hm (by simp) n (by simp),.inl hc⟩,
      tuple_args_publishable sig_known rfl hm (by simp) tail (by simp)⟩

private theorem read_ticket {A B n k : Bytes} {tr : ProofTrace} (hk : long B k tr)
    (hp : senc(⟪pub "3",A,n⟫,k).Publishable tr) : accepted A B n tr := by
  obtain ⟨hi,pred | ⟨hm,hc⟩⟩ := decrypt hk hp
  · rcases pred with ⟨_,eq,_⟩ | ⟨_,_,_,_,eq,_⟩ | ⟨a,b,v,eq,use,sk⟩ | ⟨_,_,_,_,eq,_⟩
    · exact False.elim (tag_ne (by decide) eq)
    · exact False.elim (tag_ne (by decide) eq)
    · obtain rfl := long_inj use
      have hh := tuple_inj sig_known rfl (by simp) eq
      simp only [List.cons.injEq, and_true, true_and] at hh
      obtain ⟨rfl,rfl⟩ := hh
      exact .inl ⟨tuple_args_Invariant sig_known rfl hi n (by simp),sk.2⟩
    · exact False.elim (tag_ne (by decide) eq)
  · exact .inr ⟨tuple_args_publishable sig_known rfl hm (by simp) n (by simp),.inr hc⟩

private theorem acknowledge {A B k na nb : Bytes} {tr : ProofTrace} (key : accepted A B k tr)
    (hp : (ack A B nb).Publishable tr) (run : observed (Action.RunningA A B ⟪k,na,nb⟫) tr.erase) :
    senc(ack A B nb,k).Publishable tr := by
  rcases key with auth | ⟨kp,_⟩
  · exact encrypt auth hp.1 (publishable_canFlow hp _) (.inr (.inr (.inr ⟨A,B,na,nb,rfl,rfl,run⟩)))
  · exact enc_public hp kp

private theorem read_ack {A B k nb : Bytes} {tr : ProofTrace} (key : accepted A B k tr)
    (hp : senc(ack A B nb,k).Publishable tr) : candidate A B k nb tr.erase := by
  rcases key with auth | ⟨_,hc⟩
  · obtain ⟨_,pred | ⟨_,hc⟩⟩ := decrypt auth hp
    · rcases pred with ⟨_,eq,_⟩ | ⟨_,_,_,_,eq,_⟩ | ⟨_,_,_,eq,_⟩ | ⟨a,b,na,n,eq,use,run⟩
      · exact False.elim (tag_ne (by decide) eq)
      · exact False.elim (tag_ne (by decide) eq)
      · exact False.elim (tag_ne (by decide) eq)
      · obtain ⟨rfl,rfl⟩ := session_inj use
        obtain rfl := ack_nonce eq
        exact .inl ⟨na,run⟩
    · exact .inr hc
  · exact .inr hc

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
  intro tr' le _ _
  have nonce := lift3 le (fresh 0 (by decide))
  have hp : fr[0].Publishable tr' := ⟨nonce.1, by rw [nonce.2.1]; exact Label.canFlow_refl _ _⟩
  have hk := pre (.persistent (.user (Fact.LongtermKey σ.ykbs σ.yB))) (by simp [B_1])
  have pair : ⟪σ.yA,σ.yna⟫.Publishable tr' := Bytes.Publishable.mono_fast _ tr tr' le
    (pre (.linear (.In _)) (by simp [B_1]))
  obtain ⟨ha, hn⟩ := pair_parts pair
  have key := lift3 le hk.1
  refine ⟨by simp [B_1, FactInv.inv], ?_⟩
  intro m hm
  simp only [B_1, List.mem_singleton] at hm
  subst hm
  exact pair_pub (Bytes.Publishable.mono_fast _ _ _ le hk.2) (request (pair_pub ha (pair_pub hn hp)) key.1)⟩

private theorem server_ok : RuleInv S_1 (fun σ _ => (fun _ => owners σ.zA σ.zB, sessionUse σ.zA σ.zB)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  refine ⟨by simp [eventInv_mkInstance, S_1, ActInv.inv], ?_⟩
  intro tr' le _ _
  have kA := pre (.persistent (.user (Fact.LongtermKey σ.zkas σ.zA))) (by simp [S_1])
  have kB := pre (.persistent (.user (Fact.LongtermKey σ.zkbs σ.zB))) (by simp [S_1])
  have sess : session σ.zA σ.zB fr[0] tr' :=
    lift3 le (fresh 0 (by decide))
  have hin : ⟪σ.zB,senc(⟪pub "1",σ.zA,σ.zna,σ.znb⟫,σ.zkbs)⟫.Publishable tr' := Bytes.Publishable.mono_fast _ tr tr' le
    (pre (.linear (.In _)) (by simp [S_1]))
  have req := pair_parts (read_request (pair_parts hin).2)
  have reply := make_reply sess (Bytes.Publishable.mono_fast _ _ _ le kB.2) req.2 (lift3 le kA.1)
  have ticket := make_ticket sess req.1 (lift3 le kB.1)
  refine ⟨by simp [S_1], ?_⟩
  intro m hm
  simp only [S_1, List.mem_singleton] at hm
  subst hm
  exact pair_pub reply ticket⟩

private theorem a2_ok : RuleInv A_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have hk := pre (.persistent (.user (Fact.LongtermKey σ.xkas σ.xA))) (by simp [A_2])
  have hin : ⟪senc(⟪pub "2",σ.xB,σ.xkab,σ.na,σ.xnb⟫,σ.xkas),σ.xcfw⟫.Publishable tr := pre (.linear (.In _)) (by simp [A_2])
  obtain ⟨key, tail⟩ := read_reply hk.1 (pair_parts hin).1
  refine ⟨by simp [eventInv_mkInstance, A_2, ActInv.inv], ?_⟩
  intro tr' le _ logged
  have run := actionAt_of_logged logged (a := Action.RunningA σ.xA σ.xB ⟪σ.xkab,σ.na,σ.xnb⟫) (by simp [A_2])
  refine ⟨by simp [A_2], ?_⟩
  intro m hm
  simp only [A_2, List.mem_singleton] at hm
  subst hm
  have nonce := Bytes.Publishable.mono_fast _ tr tr' le (pair_parts tail).2
  exact pair_pub (Bytes.Publishable.mono_fast _ _ _ le (pair_parts hin).2)
    (acknowledge (accepted_later le key) (pair_pub (pub_publishable "4" tr') nonce) run)⟩

private theorem b2_ok : RuleInv B_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have hk := pre (.persistent (.user (Fact.LongtermKey σ.ykbs σ.yB))) (by simp [B_2])
  have hin : ⟪senc(⟪pub "3",σ.yA,σ.ykab⟫,σ.ykbs),senc(⟪pub "4",σ.nb⟫,σ.ykab)⟫.Publishable tr := pre (.linear (.In _)) (by simp [B_2])
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [B_2], by simp [B_2]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [B_2, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact ⟨_,_,_,rfl,read_ack (read_ticket hk.1 (pair_parts hin).1) (pair_parts hin).2⟩
  · trivial⟩

private theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨_, init_ok⟩ | exact ⟨_, long_reveal⟩ | exact ⟨_, short_reveal⟩
                  | exact ⟨_, a1_ok⟩ | exact ⟨_, b1_ok⟩ | exact ⟨_, server_ok⟩
                  | exact ⟨_, a2_ok⟩ | exact ⟨_, b2_ok⟩

/-- A responder accepting this challenge has received an earlier initiator
response to it, unless a participant was compromised. -/
theorem prior_candidate {tr : ExecTrace} (hr : tr.Reachable transition) {A B t : Bytes} {i : Nat}
    (hi : ActionAt tr i (.user (Action.CommitB B A t))) :
    ∃ k na nb, t = ⟪k,na,nb⟫ ∧
      ((∃ na' j, ActionAt tr j (.user (Action.RunningA A B ⟪k,na',nb⟫)) ∧ j < i) ∨
        (∃ j, ActionAt tr j (.user (Action.Compromise A))) ∨ (∃ j, ActionAt tr j (.user (Action.Compromise B)))) := by
  obtain ⟨trP,rfl,hinv⟩ := reachable_invariant' rules rules_ok tr hr
  obtain ⟨ri,logged,mem⟩ := hi
  have hev := Trace.eventInv_of_eventLoggedAt ri i trP hinv logged _ mem
  change ∃ k na nb, t = ⟪k,na,nb⟫ ∧ candidate A B k nb (trP.prefix i).erase at hev
  obtain ⟨k,na,nb,rfl,h⟩ := hev
  rw [Trace.erase_prefix] at h
  refine ⟨_,_,_,rfl,?_⟩
  rcases h with ⟨n,j,hj⟩ | ⟨j,hj⟩ | ⟨j,hj⟩
  · exact .inl ⟨n,j,(actionAt_prefix hj).2,(actionAt_prefix hj).1⟩
  · exact .inr (.inl ⟨j,(actionAt_prefix hj).2⟩)
  · exact .inr (.inr ⟨j,(actionAt_prefix hj).2⟩)

end Yahalom.ResponderAgreement
