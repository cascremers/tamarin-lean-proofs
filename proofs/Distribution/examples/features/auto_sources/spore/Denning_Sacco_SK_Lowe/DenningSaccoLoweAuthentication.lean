import Shared.Inputs.DenningSaccoLoweInputs
import Distribution.Shared.SharedProofCommands
import TamarinDyLean.ProofFixture
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.SemanticsIff

#tamarin_proof_fixture
set_option tamarin.corpusLemmas false
run_cmd do
  let [_, tail] := DenningSaccoLoweInputs.lowe.splitOn "\ntheory Denning_Sacco_Lowe_SK"
    | throwError "expected the Denning–Sacco theory"
  let [body, _] := tail.splitOn "#end_spthy" | throwError "expected the end of the source theory"
  SharedProofCommands.check "Denning_Sacco_Lowe_SK.lean" ("theory DenningSaccoLoweAuth" ++ body ++ "#end_spthy")

open DY Tamarin
open Tamarin.Notation

namespace DenningSaccoLoweAuth

#tamarin_proof_traces

def longUse (p : Bytes) : Usage := { type := "DenningSaccoLongTerm", tag := "", data := some p }
def sessionUse (a b : Bytes) : Usage := { type := "DenningSaccoSession", tag := "", data := some (node "pair" [a,b]) }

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

instance authPreds : AppPreds where
  encPred _ _ _ := False
  encPredK key u m tr :=
    (∃ A B k t ct, m = ⟪pub "1",B,k,t,ct⟫ ∧ u = longUse A ∧ sessionInfo A B k tr ∧ publicInfo ct tr) ∨
    (∃ A B k t, m = ⟪pub "2",k,A,t⟫ ∧ u = longUse B ∧ sessionInfo A B k tr) ∨
    (∃ A B nb, m = ⟪pub "3",nb⟫ ∧ u = sessionUse A B ∧ publicInfo nb tr ∧
      observed (Action.RunningB B A ⟪key,nb⟫) tr.erase) ∨
    (∃ A B nb, m = ⟪pub "4",app sig "h" [nb]⟫ ∧ u = sessionUse A B ∧
      observed (Action.RunningA A B ⟪key,nb⟫) tr.erase)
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
    rcases h with ⟨a,b,k,t,ct,eq,use,sk,p⟩ | ⟨a,b,k,t,eq,use,sk⟩ | ⟨a,b,n,eq,use,p,run⟩ | ⟨a,b,n,eq,use,run⟩
    · exact .inl ⟨a,b,k,t,ct,eq,use,sess sk,pubinfo p⟩
    · exact .inr (.inl ⟨a,b,k,t,eq,use,sess sk⟩)
    · exact .inr (.inr (.inl ⟨a,b,n,eq,use,pubinfo p,observed_later e run⟩))
    · exact .inr (.inr (.inr ⟨a,b,n,eq,use,observed_later e run⟩)))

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
    | .LongtermKey k A => long A k tr
    | .ShorttermKey k A B => session A B k tr
    | .StateA2 A B k => accepted A B k tr
    | .StateB B A k _ => accepted A B k tr
    | _ => True
  inv_later := by intro f tr tr' le h; cases f <;> first | exact lift3 le h | exact accepted_later le h | trivial

abbrev agreement (a : Action) (A B : Bytes) (tr : ExecTrace) := observed a tr ∨ (owners A B).IsCorrupt tr

instance authActions : ActInv Action where
  inv a _ tr := match a with
    | .CommitA A B t => agreement (Action.RunningB B A t) A B tr.erase
    | .CommitB B A t => agreement (Action.RunningA A B t) A B tr.erase
    | _ => True

#tamarin_proof_invariant

private theorem esenc (xs : List Bytes) : app sig "senc" xs = node "senc" xs := app_free sig_known rfl (by decide)

private theorem pair_inj {a b c d : Bytes} (eq : ⟪a,b⟫ = ⟪c,d⟫) : a = c ∧ b = d := by
  simpa using tuple_inj sig_known rfl (xs := [a,b]) (ys := [c,d]) rfl eq

private theorem hash_inj {a b : Bytes} (eq : app sig "h" [a] = app sig "h" [b]) : a = b := by
  rw [app_free sig_known rfl (by decide),app_free sig_known rfl (by decide)] at eq
  simpa using (node_inj eq).2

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
  intro σ hs fr tr _ _ fresh _ _
  refine ⟨by simp [eventInv_mkInstance, Init, ActInv.inv], ?_⟩
  intro tr' le _ _
  refine ⟨?_, by simp [Init]⟩
  intro c hc
  simp only [Init, List.mem_singleton] at hc
  subst hc
  exact lift3 le (fresh 0 (by decide))⟩

private theorem long_reveal : RuleInv Reveal_Longterm_Key (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  refine ⟨by simp [eventInv_mkInstance, Reveal_Longterm_Key, ActInv.inv], ?_⟩
  intro tr' le _ log
  have key := lift3 le (pre (.persistent (.user (Fact.LongtermKey σ.sk σ.A))) (by simp [Reveal_Longterm_Key]))
  obtain ⟨i, hi⟩ := actionAt_of_logged log (a := Action.Compromise σ.A) (by simp [Reveal_Longterm_Key])
  refine ⟨by simp [Reveal_Longterm_Key], ?_⟩
  intro o ho
  simp only [Reveal_Longterm_Key, List.mem_singleton] at ho
  subst ho
  exact ⟨key.1, by rw [key.2.1]; exact fun _ le _ => ⟨i, actionAt_later le hi⟩⟩⟩

private theorem short_reveal : RuleInv Reveal_Shortterm_Key (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  refine ⟨by simp [eventInv_mkInstance, Reveal_Shortterm_Key, ActInv.inv], ?_⟩
  intro tr' le _ log
  have key := lift3 le (pre (.persistent (.user (Fact.ShorttermKey σ.kab σ.B σ.A))) (by simp [Reveal_Shortterm_Key]))
  obtain ⟨i, hi⟩ := actionAt_of_logged log (a := Action.Compromise σ.B) (by simp [Reveal_Shortterm_Key])
  refine ⟨by simp [Reveal_Shortterm_Key], ?_⟩
  intro o ho
  simp only [Reveal_Shortterm_Key, List.mem_singleton] at ho
  subst ho
  exact ⟨key.1, by rw [key.2.1]; exact fun _ le _ => .inl ⟨i, actionAt_later le hi⟩⟩⟩

private theorem a1_ok : RuleInv A_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr wf _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, A_1], ?_⟩
  intro tr' _ _ _
  refine ⟨by simp [A_1, FactInv.inv], ?_⟩
  intro o ho
  simp only [A_1, List.mem_singleton] at ho
  subst ho
  exact tuple_publishable sig_known rfl (by simp) (by
    simpa using And.intro (isPub_publishable wf.1 tr') (isPub_publishable wf.2 tr'))⟩

private theorem make_ticket {A B n t k : Bytes} {tr : ProofTrace}
    (hn : session A B n tr) (ha : A.Publishable tr) (ht : t.Publishable tr)
    (hk : long B k tr) : senc(⟪pub "2", n, A, t⟫, k).Publishable tr := by
  have tag := pub_publishable "2" tr
  refine encrypt hk (tuple_Invariant sig_known rfl (by simp) ?_) (tuple_canFlow sig_known rfl (by simp) ?_)
    (.inr (.inl ⟨A, B, n, t, rfl, rfl, sess_info hn⟩))
  · simpa using And.intro tag.1 ⟨hn.1, ha.1, ht.1⟩
  · have flow : (n.label tr).CanFlow (k.label tr) tr.erase := by
      rw [hn.2.1, hk.2.1]; exact Label.join_canFlow_right _ _ _
    simpa using And.intro (publishable_canFlow tag (k.label tr))
      ⟨flow, publishable_canFlow ha (k.label tr), publishable_canFlow ht (k.label tr)⟩

private theorem make_reply {A B n t ticket k : Bytes} {tr : ProofTrace}
    (hn : session A B n tr) (hb : B.Publishable tr) (ht : t.Publishable tr)
    (hticket : ticket.Publishable tr) (hk : long A k tr) :
    senc(⟪pub "1", B, n, t, ticket⟫, k).Publishable tr := by
  have tag := pub_publishable "1" tr
  refine encrypt hk (tuple_Invariant sig_known rfl (by simp) ?_) (tuple_canFlow sig_known rfl (by simp) ?_)
    (.inl ⟨A, B, n, t, ticket, rfl, rfl, sess_info hn, pub_info hticket⟩)
  · simpa using And.intro tag.1 ⟨hb.1, hn.1, ht.1, hticket.1⟩
  · have flow : (n.label tr).CanFlow (k.label tr) tr.erase := by
      rw [hn.2.1, hk.2.1]; exact Label.join_canFlow_left _ _ _
    simpa using And.intro (publishable_canFlow tag (k.label tr)) ⟨publishable_canFlow hb (k.label tr),
      flow, publishable_canFlow ht (k.label tr), publishable_canFlow hticket (k.label tr)⟩

private theorem server_ok : RuleInv S_1 (fun σ i =>
    (fun _ => if i = 0 then owners σ.x σ.y else Label.pub, if i = 0 then sessionUse σ.x σ.y else Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  refine ⟨by simp [eventInv_mkInstance, S_1], ?_⟩
  intro tr' le _ _
  have xkey := lift3 le (pre (.persistent (.user (Fact.LongtermKey σ.kas σ.x))) (by simp [S_1]))
  have ykey := lift3 le (pre (.persistent (.user (Fact.LongtermKey σ.kbs σ.y))) (by simp [S_1]))
  have hin : ⟪σ.x,σ.y⟫.Publishable tr' := Bytes.Publishable.mono_fast _ tr tr' le
    (pre (.linear (.In ⟪σ.x,σ.y⟫)) (by simp [S_1]))
  have hx := tuple_args_publishable sig_known rfl hin (by simp) σ.x (by simp)
  have hy := tuple_args_publishable sig_known rfl hin (by simp) σ.y (by simp)
  have sn : session σ.x σ.y fr[0] tr' :=
    lift3 le (fresh 0 (by decide))
  have stamp := lift3 le (fresh 1 (by decide))
  have ht : fr[1].Publishable tr' := ⟨stamp.1, by rw [stamp.2.1]; exact Label.canFlow_refl _ _⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [S_1, List.mem_singleton] at hc
    subst hc
    exact sn
  intro m hm
  simp only [S_1, List.mem_singleton] at hm
  subst hm
  exact make_reply sn hy ht (make_ticket sn hx ht ykey) xkey⟩

private theorem read_reply {A B n t ticket k : Bytes} {tr : ProofTrace}
    (hk : long A k tr) (hp : senc(⟪pub "1",B,n,t,ticket⟫,k).Publishable tr) :
    accepted A B n tr ∧ ticket.Publishable tr := by
  obtain ⟨hi, pred | ⟨hm, hc⟩⟩ := decrypt hk hp
  · rcases pred with ⟨a,b,v,s,ct,eq,tag,sk,p⟩ | ⟨_,_,_,_,eq,_⟩ | ⟨_,_,_,eq,_⟩ | ⟨_,_,_,eq,_⟩
    · obtain rfl := long_inj tag
      have hh := tuple_inj sig_known rfl (by simp) eq
      simp only [List.cons.injEq, and_true, true_and] at hh
      obtain ⟨rfl,rfl,rfl,rfl⟩ := hh
      exact ⟨.inl ⟨tuple_args_Invariant sig_known rfl hi n (by simp), sk.2⟩,
        tuple_args_Invariant sig_known rfl hi ticket (by simp), p.2⟩
    all_goals exact False.elim (tag_ne (by decide) eq)
  · exact ⟨.inr ⟨tuple_args_publishable sig_known rfl hm (by simp) n (by simp), .inl hc⟩,
      tuple_args_publishable sig_known rfl hm (by simp) ticket (by simp)⟩

private theorem read_ticket {A B n t k : Bytes} {tr : ProofTrace} (hk : long B k tr)
    (hp : senc(⟪pub "2",n,A,t⟫,k).Publishable tr) : accepted A B n tr := by
  obtain ⟨hi, pred | ⟨hm, hc⟩⟩ := decrypt hk hp
  · rcases pred with ⟨_,_,_,_,_,eq,_⟩ | ⟨a,b,v,s,eq,tag,sk⟩ | ⟨_,_,_,eq,_⟩ | ⟨_,_,_,eq,_⟩
    · exact False.elim (tag_ne (by decide) eq)
    · obtain rfl := long_inj tag
      have hh := tuple_inj sig_known rfl (by simp) eq
      simp only [List.cons.injEq, and_true, true_and] at hh
      obtain ⟨rfl,rfl,rfl⟩ := hh
      exact .inl ⟨tuple_args_Invariant sig_known rfl hi n (by simp), sk.2⟩
    all_goals exact False.elim (tag_ne (by decide) eq)
  · exact .inr ⟨tuple_args_publishable sig_known rfl hm (by simp) n (by simp), .inr hc⟩

private theorem pair_pub {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    ⟪a,b⟫.Publishable tr := tuple_publishable sig_known rfl (by simp) (by simpa using And.intro ha hb)

private theorem enc_public {m k : Bytes} {tr : ProofTrace} (hp : m.Publishable tr) (hk : k.Publishable tr) :
    senc(m,k).Publishable tr := by rw [esenc]; exact senc_publishable hp.1 hk.1 (.inr ⟨hp,hk⟩)

private theorem dec_public {m k : Bytes} {tr : ProofTrace} (hp : senc(m,k).Publishable tr) (hk : k.Publishable tr) :
    m.Publishable tr := by
  rw [esenc] at hp
  obtain ⟨hm, ⟨hf, _⟩ | ⟨plain,_⟩⟩ := senc_inv hp
  · exact ⟨hm, Label.canFlow_trans _ _ _ _ hf hk.2⟩
  · exact plain

private theorem send_challenge {A B k nb : Bytes} {tr : ProofTrace} (key : accepted A B k tr)
    (nonce : nb.Publishable tr) (run : observed (Action.RunningB B A ⟪k,nb⟫) tr.erase) :
    senc(⟪pub "3",nb⟫,k).Publishable tr := by
  have hp := pair_pub (pub_publishable "3" tr) nonce
  rcases key with auth | ⟨kp,_⟩
  · exact encrypt auth hp.1 (publishable_canFlow hp _) (.inr (.inr (.inl
      ⟨A,B,nb,rfl,rfl,pub_info nonce,run⟩)))
  · exact enc_public hp kp

private theorem read_challenge {A B k nb : Bytes} {tr : ProofTrace} (key : accepted A B k tr)
    (hp : senc(⟪pub "3",nb⟫,k).Publishable tr) :
    agreement (Action.RunningB B A ⟪k,nb⟫) A B tr.erase ∧ nb.Publishable tr := by
  rcases key with auth | ⟨kp, hc⟩
  · obtain ⟨hi, pred | ⟨hm,hc⟩⟩ := decrypt auth hp
    · rcases pred with ⟨_,_,_,_,_,eq,_⟩ | ⟨_,_,_,_,eq,_⟩ | ⟨a,b,n,eq,use,p,run⟩ | ⟨_,_,_,eq,_⟩
      · exact False.elim (tag_ne (by decide) eq)
      · exact False.elim (tag_ne (by decide) eq)
      · obtain ⟨rfl,rfl⟩ := session_inj use
        obtain rfl := (pair_inj eq).2
        exact ⟨.inl run, tuple_args_Invariant sig_known rfl hi nb (by simp), p.2⟩
      · exact False.elim (tag_ne (by decide) eq)
    · exact ⟨.inr hc, tuple_args_publishable sig_known rfl hm (by simp) nb (by simp)⟩
  · exact ⟨.inr hc, tuple_args_publishable sig_known rfl (dec_public hp kp) (by simp) nb (by simp)⟩

private theorem send_response {A B k nb : Bytes} {tr : ProofTrace} (key : accepted A B k tr)
    (nonce : nb.Publishable tr) (run : observed (Action.RunningA A B ⟪k,nb⟫) tr.erase) :
    senc(⟪pub "4",app sig "h" [nb]⟫,k).Publishable tr := by
  have hh : (app sig "h" [nb]).Publishable tr := app_publishable sig_known _ _ (by simpa using nonce)
  have hp := pair_pub (pub_publishable "4" tr) hh
  rcases key with auth | ⟨kp,_⟩
  · exact encrypt auth hp.1 (publishable_canFlow hp _) (.inr (.inr (.inr ⟨A,B,nb,rfl,rfl,run⟩)))
  · exact enc_public hp kp

private theorem read_response {A B k nb : Bytes} {tr : ProofTrace} (key : accepted A B k tr)
    (hp : senc(⟪pub "4",app sig "h" [nb]⟫,k).Publishable tr) :
    agreement (Action.RunningA A B ⟪k,nb⟫) A B tr.erase := by
  rcases key with auth | ⟨_, hc⟩
  · obtain ⟨_, pred | ⟨_,hc⟩⟩ := decrypt auth hp
    · rcases pred with ⟨_,_,_,_,_,eq,_⟩ | ⟨_,_,_,_,eq,_⟩ | ⟨_,_,_,eq,_⟩ | ⟨a,b,n,eq,use,run⟩
      · exact False.elim (tag_ne (by decide) eq)
      · exact False.elim (tag_ne (by decide) eq)
      · exact False.elim (tag_ne (by decide) eq)
      · obtain ⟨rfl,rfl⟩ := session_inj use
        obtain rfl := hash_inj (pair_inj eq).2
        exact .inl run
    · exact .inr hc
  · exact .inr hc

private theorem a2_ok : RuleInv A_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have hk := pre (.persistent (.user (Fact.LongtermKey σ.xkas σ.A))) (by simp [A_2])
  have hi : senc(⟪pub "1", σ.B, σ.xkab, σ.xt, σ.xmb⟫, σ.xkas).Publishable tr :=
    pre (.linear (.In _)) (by simp [A_2])
  obtain ⟨key, ticket⟩ := read_reply hk hi
  refine ⟨by simp [eventInv_mkInstance, A_2], ?_⟩
  intro tr' le _ _
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [A_2, List.mem_singleton] at hc
    subst hc
    exact accepted_later le key
  intro m hm
  simp only [A_2, List.mem_singleton] at hm
  subst hm
  exact Bytes.Publishable.mono_fast _ _ _ le ticket⟩

private theorem b1_ok : RuleInv B_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  have hk := pre (.persistent (.user (Fact.LongtermKey σ.ykbs σ.B))) (by simp [B_1])
  have hi : senc(⟪pub "2", σ.ykab, σ.yA, σ.yt⟫, σ.ykbs).Publishable tr :=
    pre (.linear (.In _)) (by simp [B_1] <;> rfl)
  have key := read_ticket hk hi
  refine ⟨by simp [eventInv_mkInstance, B_1, ActInv.inv], ?_⟩
  intro tr' le _ log
  have nonce := lift3 le (fresh 0 (by decide))
  have hn : fr[0].Publishable tr' := ⟨nonce.1, by rw [nonce.2.1]; exact Label.canFlow_refl _ _⟩
  have run := actionAt_of_logged log (a := Action.RunningB σ.B σ.yA ⟪σ.ykab,fr[0]⟫) (by simp [B_1] <;> rfl)
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [B_1, List.mem_singleton] at hc
    subst hc
    exact accepted_later le key
  intro m hm
  simp only [B_1, List.mem_singleton] at hm
  subst hm
  exact send_challenge (accepted_later le key) hn run⟩

private theorem a3_ok : RuleInv A_3 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have st := pre (.linear (.user (Fact.StateA2 σ.A σ.B σ.xkab))) (by simp [A_3])
  have hi : senc(⟪pub "3", σ.xnb⟫, σ.xkab).Publishable tr := pre (.linear (.In _)) (by simp [A_3])
  obtain ⟨auth, nonce⟩ := read_challenge st hi
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A_3, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> first | exact auth | trivial
  intro tr' le _ log
  have run := actionAt_of_logged log (a := Action.RunningA σ.A σ.B ⟪σ.xkab,σ.xnb⟫) (by simp [A_3])
  refine ⟨by simp [A_3], ?_⟩
  intro m hm
  simp only [A_3, List.mem_singleton] at hm
  subst hm
  exact send_response (accepted_later le st) (Bytes.Publishable.mono_fast _ _ _ le nonce) run⟩

private theorem b2_ok : RuleInv B_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have st := pre (.linear (.user (Fact.StateB σ.B σ.A σ.ykab σ.nb))) (by simp [B_2])
  have hi : senc(⟪pub "4",app sig "h" [σ.nb]⟫,σ.ykab).Publishable tr := pre (.linear (.In _)) (by simp [B_2])
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [B_2], by simp [B_2]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [B_2, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact read_response st hi
  · trivial⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨_, init_ok⟩ | exact ⟨_, long_reveal⟩ | exact ⟨_, short_reveal⟩
                  | exact ⟨_, a1_ok⟩ | exact ⟨_, server_ok⟩ | exact ⟨_, a2_ok⟩ | exact ⟨_, b1_ok⟩
                  | exact ⟨_, a3_ok⟩ | exact ⟨_, b2_ok⟩

theorem prior {trP : ProofTrace} {A B : Bytes} {i : Nat} {a : Action}
    (h : agreement a A B (trP.prefix i).erase) :
    (∃ j, ActionAt trP.erase j (.user a) ∧ j < i) ∨ (∃ j, ActionAt trP.erase j (.user (Action.Compromise A))) ∨
      (∃ j, ActionAt trP.erase j (.user (Action.Compromise B))) := by
  rw [Trace.erase_prefix] at h
  rcases h with ⟨j,hj⟩ | ⟨j,hj⟩ | ⟨j,hj⟩
  · exact .inl ⟨j,(actionAt_prefix hj).2,(actionAt_prefix hj).1⟩
  · exact .inr (.inl ⟨j,(actionAt_prefix hj).2⟩)
  · exact .inr (.inr ⟨j,(actionAt_prefix hj).2⟩)

end DenningSaccoLoweAuth
