import Distribution.examples.features.auto_sources.spore.Nssk.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace Nssk.Authentication

#tamarin_proof_traces

def longUse (p : Bytes) : Usage := { type := "NsskLongTerm", tag := "", data := some p }
def sessionUse (a b n : Bytes) : Usage := { type := "NsskSession", tag := "", data := some (node "session" [a,b,n]) }

private theorem long_inj {a b : Bytes} (eq : longUse a = longUse b) : a = b := by simpa [longUse] using eq
private theorem session_inj {a b c d n m : Bytes} (eq : sessionUse a b n = sessionUse c d m) : a = c ∧ b = d ∧ n = m := by
  have he : node "session" [a,b,n] = node "session" [c,d,m] := by simpa [sessionUse] using eq
  simpa using (node_inj he).2

def owner (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.Reveal A))
  isCorrupt_mono _ _ le := fun ⟨i, h⟩ => ⟨i, actionAt_later le h⟩

abbrev owners (A B : Bytes) := (owner A).join (owner B)

def observed (a : Action) (tr : ExecTrace) := ∃ i, ActionAt tr i (LAction.user a)

private theorem observed_later {a : Action} {tr tr' : ExecTrace} (le : tr ≤ tr') (h : observed a tr) :
    observed a tr' := let ⟨i, hi⟩ := h; ⟨i, actionAt_later le hi⟩

def publicInfo [Bytes.WellFormed.Def] [Bytes.label.Def] (m : Bytes) (tr : ProofTrace) :=
  m.WellFormed tr ∧ (m.label tr).CanFlow Label.pub tr.erase

def sessionInfo [Bytes.WellFormed.Def] [Bytes.label.Def] [Bytes.usage.Def] (A B na k : Bytes) (tr : ProofTrace) :=
  k.WellFormed tr ∧ k.label tr = owners A B ∧ k.HasUsage (sessionUse A B na) tr

abbrev payload (n k : Bytes) := ⟪pub "A",pub "B",n,k⟫

instance authPreds : AppPreds where
  encPred _ _ _ := False
  encPredK key u m tr :=
    (∃ A B na k ct, m = ⟪pub "2",na,B,k,ct⟫ ∧ u = longUse A ∧ sessionInfo A B na k tr ∧ publicInfo ct tr) ∨
    (∃ A B na k, m = ⟪pub "3",k,A⟫ ∧ u = longUse B ∧ sessionInfo A B na k tr) ∨
    (∃ A B na nb, m = ⟪pub "4",nb⟫ ∧ u = sessionUse A B na ∧ publicInfo nb tr ∧
      observed (Action.Running_B A B (payload nb key)) tr.erase) ∨
    (∃ A B na nb, m = ⟪pub "5",app sig "dec" [nb]⟫ ∧ u = sessionUse A B na ∧
      observed (Action.Running_A A B (payload (app sig "dec" [nb]) key)) tr.erase)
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
    have sess {a b n k} (h : sessionInfo a b n k tr) : sessionInfo a b n k tr' :=
      ⟨Bytes.WellFormed.mono _ _ _ le h.1, by rw [← Bytes.label.mono k tr tr' le h.1]; exact h.2.1,
        Bytes.HasUsage.mono _ _ _ _ h.1 le h.2.2⟩
    rcases h with ⟨a,b,n,k,ct,eq,use,sk,p⟩ | ⟨a,b,n,k,eq,use,sk⟩ | ⟨a,b,n,v,eq,use,p,run⟩ | ⟨a,b,n,v,eq,use,run⟩
    · exact .inl ⟨a,b,n,k,ct,eq,use,sess sk,pubinfo p⟩
    · exact .inr (.inl ⟨a,b,n,k,eq,use,sess sk⟩)
    · exact .inr (.inr (.inl ⟨a,b,n,v,eq,use,pubinfo p,observed_later e run⟩))
    · exact .inr (.inr (.inr ⟨a,b,n,v,eq,use,observed_later e run⟩)))

#tamarin_proof_bytes

abbrev tagged (k : Bytes) (L : Label) (u : Usage) (tr : ProofTrace) :=
  k.Invariant tr ∧ k.label tr = L ∧ k.HasUsage u tr

abbrev long (A k : Bytes) := tagged k (owner A) (longUse A)
abbrev session (A B na k : Bytes) := tagged k (owners A B) (sessionUse A B na)

def acceptedFor (A B na k : Bytes) (tr : ProofTrace) :=
  session A B na k tr ∨ (k.Publishable tr ∧ (owners A B).IsCorrupt tr.erase)

def accepted (A B k : Bytes) (tr : ProofTrace) := ∃ na, acceptedFor A B na k tr

private theorem acceptedFor_later {A B na k : Bytes} {tr tr' : ProofTrace} (le : tr ≤ tr') (h : acceptedFor A B na k tr) :
    acceptedFor A B na k tr' :=
  h.imp (lift3 le) (fun ⟨p,c⟩ => ⟨Bytes.Publishable.mono_fast _ _ _ le p,
    (owners A B).isCorrupt_mono _ _ (Trace.erase.mono _ _ le) c⟩)

private theorem accepted_later {A B k : Bytes} {tr tr' : ProofTrace} (le : tr ≤ tr') (h : accepted A B k tr) :
    accepted A B k tr' := let ⟨n,hn⟩ := h; ⟨n,acceptedFor_later le hn⟩

instance authFacts : FactInv Fact where
  inv f tr := match f with
    | .LongtermKey k A => long A k tr
    | .StateA2 A B _ na k _ => acceptedFor A B na k tr
    | .StateB1 A B _ _ k => accepted A B k tr
    | _ => True
  inv_later := by intro f tr tr' le h; cases f <;> first | exact lift3 le h | exact acceptedFor_later le h | exact accepted_later le h | trivial

abbrev agreement (a : Action) (A B : Bytes) (tr : ExecTrace) := observed a tr ∨ (owners A B).IsCorrupt tr

instance authActions : ActInv Action where
  inv a _ tr := match a with
    | .Secret A B k => accepted A B k tr
    | .Commit_A A B t => agreement (Action.Running_B A B t) A B tr.erase
    | .Commit_B A B t => agreement (Action.Running_A A B t) A B tr.erase
    | _ => True

#tamarin_proof_invariant

private theorem esenc (xs : List Bytes) : app sig "senc" xs = node "senc" xs := app_free sig_known rfl (by decide)

private theorem pair_inj {a b c d : Bytes} (eq : ⟪a,b⟫ = ⟪c,d⟫) : a = c ∧ b = d := by
  simpa using tuple_inj sig_known rfl (xs := [a,b]) (ys := [c,d]) rfl eq

private theorem dec_inj {a b : Bytes} (eq : app sig "dec" [a] = app sig "dec" [b]) : a = b := by
  rw [app_free sig_known rfl (by decide),app_free sig_known rfl (by decide)] at eq
  simpa using (node_inj eq).2

private theorem tag_ne {a b : String} {x y : Bytes} (h : a ≠ b) : ⟪pub a,x⟫ ≠ ⟪pub b,y⟫ :=
  fun eq => h (pub_eq_pub.1 (pair_inj eq).1)

private theorem pub_info {m : Bytes} {tr : ProofTrace} (hp : m.Publishable tr) : publicInfo m tr :=
  ⟨Bytes.wellFormed_of_invariant _ _ hp.1, hp.2⟩

private theorem sess_info {A B na k : Bytes} {tr : ProofTrace} (h : session A B na k tr) : sessionInfo A B na k tr :=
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
  obtain ⟨i, hi⟩ := actionAt_of_logged log (a := Action.Reveal σ.A) (by simp [Reveal_Longterm_Key])
  refine ⟨by simp [Reveal_Longterm_Key], ?_⟩
  intro o ho
  simp only [Reveal_Longterm_Key, List.mem_singleton] at ho
  subst ho
  exact ⟨key.1, by rw [key.2.1]; exact fun _ le _ => ⟨i, actionAt_later le hi⟩⟩⟩

private theorem make_ticket {A B na k lk : Bytes} {tr : ProofTrace} (key : session A B na k tr)
    (peer : A.Publishable tr) (longKey : long B lk tr) : senc(⟪pub "3",k,A⟫,lk).Publishable tr := by
  have tag := pub_publishable "3" tr
  refine encrypt longKey (tuple_Invariant sig_known rfl (by simp) ?_) (tuple_canFlow sig_known rfl (by simp) ?_)
    (.inr (.inl ⟨A,B,na,k,rfl,rfl,sess_info key⟩))
  · simpa using And.intro tag.1 ⟨key.1,peer.1⟩
  · have flow : (k.label tr).CanFlow (lk.label tr) tr.erase := by
      rw [key.2.1,longKey.2.1]; exact Label.join_canFlow_right _ _ _
    simpa using And.intro (publishable_canFlow tag _) ⟨flow,publishable_canFlow peer _⟩

private theorem make_reply {A B na k ct lk : Bytes} {tr : ProofTrace} (key : session A B na k tr)
    (nonce : na.Publishable tr) (peer : B.Publishable tr) (ticket : ct.Publishable tr) (longKey : long A lk tr) :
    senc(⟪pub "2",na,B,k,ct⟫,lk).Publishable tr := by
  have tag := pub_publishable "2" tr
  refine encrypt longKey (tuple_Invariant sig_known rfl (by simp) ?_) (tuple_canFlow sig_known rfl (by simp) ?_)
    (.inl ⟨A,B,na,k,ct,rfl,rfl,sess_info key,pub_info ticket⟩)
  · simpa using And.intro tag.1 ⟨nonce.1,peer.1,key.1,ticket.1⟩
  · have flow : (k.label tr).CanFlow (lk.label tr) tr.erase := by
      rw [key.2.1,longKey.2.1]; exact Label.join_canFlow_left _ _ _
    simpa using And.intro (publishable_canFlow tag _) ⟨publishable_canFlow nonce _,publishable_canFlow peer _,flow,publishable_canFlow ticket _⟩

private theorem read_reply {A B n t ticket k : Bytes} {tr : ProofTrace}
    (hk : long A k tr) (hp : senc(⟪pub "2",t,B,n,ticket⟫,k).Publishable tr) :
    acceptedFor A B t n tr ∧ ticket.Publishable tr := by
  obtain ⟨hi, pred | ⟨hm, hc⟩⟩ := decrypt hk hp
  · rcases pred with ⟨a,b,s,v,ct,eq,tag,sk,p⟩ | ⟨_,_,_,_,eq,_⟩ | ⟨_,_,_,_,eq,_⟩ | ⟨_,_,_,_,eq,_⟩
    · obtain rfl := long_inj tag
      have hh := tuple_inj sig_known rfl (by simp) eq
      simp only [List.cons.injEq, and_true, true_and] at hh
      obtain ⟨rfl,rfl,rfl,rfl⟩ := hh
      exact ⟨.inl ⟨tuple_args_Invariant sig_known rfl hi n (by simp), sk.2⟩,
        tuple_args_Invariant sig_known rfl hi ticket (by simp), p.2⟩
    all_goals exact False.elim (tag_ne (by decide) eq)
  · exact ⟨.inr ⟨tuple_args_publishable sig_known rfl hm (by simp) n (by simp), .inl hc⟩,
      tuple_args_publishable sig_known rfl hm (by simp) ticket (by simp)⟩

private theorem read_ticket {A B n k : Bytes} {tr : ProofTrace} (hk : long B k tr)
    (hp : senc(⟪pub "3",n,A⟫,k).Publishable tr) : accepted A B n tr := by
  obtain ⟨hi, pred | ⟨hm, hc⟩⟩ := decrypt hk hp
  · rcases pred with ⟨_,_,_,_,_,eq,_⟩ | ⟨a,b,s,v,eq,tag,sk⟩ | ⟨_,_,_,_,eq,_⟩ | ⟨_,_,_,_,eq,_⟩
    · exact False.elim (tag_ne (by decide) eq)
    · obtain rfl := long_inj tag
      have hh := tuple_inj sig_known rfl (by simp) eq
      simp only [List.cons.injEq, and_true, true_and] at hh
      obtain ⟨rfl,rfl⟩ := hh
      exact ⟨s,.inl ⟨tuple_args_Invariant sig_known rfl hi n (by simp), sk.2⟩⟩
    all_goals exact False.elim (tag_ne (by decide) eq)
  · exact ⟨pub "",.inr ⟨tuple_args_publishable sig_known rfl hm (by simp) n (by simp), .inr hc⟩⟩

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
    (nonce : nb.Publishable tr) (run : observed (Action.Running_B A B (payload nb k)) tr.erase) :
    senc(⟪pub "4",nb⟫,k).Publishable tr := by
  have hp := pair_pub (pub_publishable "4" tr) nonce
  obtain ⟨na,key⟩ := key
  rcases key with auth | ⟨kp,_⟩
  · exact encrypt auth hp.1 (publishable_canFlow hp _) (.inr (.inr (.inl
      ⟨A,B,na,nb,rfl,rfl,pub_info nonce,run⟩)))
  · exact enc_public hp kp

private theorem read_challenge {A B k nb : Bytes} {tr : ProofTrace} (key : accepted A B k tr)
    (hp : senc(⟪pub "4",nb⟫,k).Publishable tr) :
    agreement (Action.Running_B A B (payload nb k)) A B tr.erase ∧ nb.Publishable tr := by
  obtain ⟨na,key⟩ := key
  rcases key with auth | ⟨kp, hc⟩
  · obtain ⟨hi, pred | ⟨hm,hc⟩⟩ := decrypt auth hp
    · rcases pred with ⟨_,_,_,_,_,eq,_⟩ | ⟨_,_,_,_,eq,_⟩ | ⟨a,b,na2,n,eq,use,p,run⟩ | ⟨_,_,_,_,eq,_⟩
      · exact False.elim (tag_ne (by decide) eq)
      · exact False.elim (tag_ne (by decide) eq)
      · obtain ⟨rfl,rfl,rfl⟩ := session_inj use
        obtain rfl := (pair_inj eq).2
        exact ⟨.inl run, tuple_args_Invariant sig_known rfl hi nb (by simp), p.2⟩
      · exact False.elim (tag_ne (by decide) eq)
    · exact ⟨.inr hc, tuple_args_publishable sig_known rfl hm (by simp) nb (by simp)⟩
  · exact ⟨.inr hc, tuple_args_publishable sig_known rfl (dec_public hp kp) (by simp) nb (by simp)⟩

private theorem send_response {A B k nb : Bytes} {tr : ProofTrace} (key : accepted A B k tr)
    (nonce : nb.Publishable tr) (run : observed (Action.Running_A A B (payload (app sig "dec" [nb]) k)) tr.erase) :
    senc(⟪pub "5",app sig "dec" [nb]⟫,k).Publishable tr := by
  have hh : (app sig "dec" [nb]).Publishable tr := app_publishable sig_known _ _ (by simpa using nonce)
  have hp := pair_pub (pub_publishable "5" tr) hh
  obtain ⟨na,key⟩ := key
  rcases key with auth | ⟨kp,_⟩
  · exact encrypt auth hp.1 (publishable_canFlow hp _) (.inr (.inr (.inr ⟨A,B,na,nb,rfl,rfl,run⟩)))
  · exact enc_public hp kp

private theorem read_response {A B k nb : Bytes} {tr : ProofTrace} (key : accepted A B k tr)
    (hp : senc(⟪pub "5",app sig "dec" [nb]⟫,k).Publishable tr) :
    agreement (Action.Running_A A B (payload (app sig "dec" [nb]) k)) A B tr.erase := by
  obtain ⟨na,key⟩ := key
  rcases key with auth | ⟨_, hc⟩
  · obtain ⟨_, pred | ⟨_,hc⟩⟩ := decrypt auth hp
    · rcases pred with ⟨_,_,_,_,_,eq,_⟩ | ⟨_,_,_,_,eq,_⟩ | ⟨_,_,_,_,eq,_⟩ | ⟨a,b,na2,n,eq,use,run⟩
      · exact False.elim (tag_ne (by decide) eq)
      · exact False.elim (tag_ne (by decide) eq)
      · exact False.elim (tag_ne (by decide) eq)
      · obtain ⟨rfl,rfl,rfl⟩ := session_inj use
        obtain rfl := dec_inj (pair_inj eq).2
        exact .inl run
    · exact .inr hc
  · exact .inr hc

private theorem start : RuleInv A_to_S (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr wf _ fresh _ _
  refine ⟨by simp [eventInv_mkInstance,A_to_S],?_⟩
  intro tr' le _ _
  have f := lift3 le (fresh 0 (by decide))
  have p : fr[0].Publishable tr' := ⟨f.1,by rw [f.2.1]; exact Label.canFlow_refl _ _⟩
  refine ⟨by simp [A_to_S,FactInv.inv],?_⟩
  intro m hm
  simp only [A_to_S,List.mem_singleton] at hm
  subst hm
  exact pair_pub (pub_publishable "1" _) (pair_pub (isPub_publishable wf.2.1 _)
    (pair_pub (isPub_publishable wf.2.2 _) p))⟩

private theorem issue : RuleInv S_to_A (fun σ _ => (fun _ => owners σ.x σ.y,sessionUse σ.x σ.y σ.na)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  have key : session σ.x σ.y σ.na fr[0] tr := fresh 0 (by decide)
  refine ⟨?_,?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [S_to_A,List.mem_singleton] at ha
    subst ha
    exact ⟨σ.na,.inl key⟩
  intro tr' le _ _
  have ka := lift3 le (pre (.persistent (.user (Fact.LongtermKey σ.kas σ.x))) (by simp [S_to_A]))
  have kb := lift3 le (pre (.persistent (.user (Fact.LongtermKey σ.kbs σ.y))) (by simp [S_to_A]))
  have hi : ⟪pub "1",σ.x,σ.y,σ.na⟫.Publishable tr' := Bytes.Publishable.mono_fast _ tr tr' le
    (pre (.linear (.In _)) (by simp [S_to_A]))
  have parts := tuple_args_publishable sig_known rfl hi (by simp)
  have ticket := make_ticket (lift3 le key) (parts σ.x (by simp)) kb
  refine ⟨by simp [S_to_A,FactInv.inv],?_⟩
  intro m hm
  simp only [S_to_A,List.mem_singleton] at hm
  subst hm
  exact make_reply (lift3 le key) (parts σ.na (by simp)) (parts σ.y (by simp)) ticket ka⟩

private theorem accept_reply : RuleInv A_to_B_1 (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have ka := pre (.persistent (.user (Fact.LongtermKey σ.kas σ.A))) (by simp [A_to_B_1])
  have hi : senc(⟪pub "2",σ.na,σ.B,σ.kab,σ.mb⟫,σ.kas).Publishable tr := pre (.linear (.In _)) (by simp [A_to_B_1])
  obtain ⟨key,ticket⟩ := read_reply ka hi
  refine ⟨?_,?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A_to_B_1,List.mem_singleton] at ha
    subst ha
    exact ⟨σ.na,key⟩
  intro tr' le _ _
  refine ⟨?_,?_⟩
  · intro c hc
    simp only [A_to_B_1,List.mem_singleton] at hc
    subst hc
    exact acceptedFor_later le key
  intro m hm
  simp only [A_to_B_1,List.mem_singleton] at hm
  subst hm
  exact Bytes.Publishable.mono_fast _ _ _ le ticket⟩

private theorem accept_ticket : RuleInv B_from_A1 (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  have kb := pre (.persistent (.user (Fact.LongtermKey σ.kbs σ.B))) (by simp [B_from_A1])
  have hi : senc(⟪pub "3",σ.kab,σ.x⟫,σ.kbs).Publishable tr := pre (.linear (.In _)) (by simp [B_from_A1])
  have key := read_ticket kb hi
  refine ⟨?_,?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [B_from_A1,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · trivial
    · exact key
  intro tr' le _ log
  have f := lift3 le (fresh 0 (by decide))
  have p : fr[0].Publishable tr' := ⟨f.1,by rw [f.2.1]; exact Label.canFlow_refl _ _⟩
  have run := actionAt_of_logged log (a := Action.Running_B σ.x σ.B (payload fr[0] σ.kab)) (by simp [B_from_A1,payload] <;> rfl)
  refine ⟨?_,?_⟩
  · intro c hc
    simp only [B_from_A1,List.mem_singleton] at hc
    subst hc
    exact accepted_later le key
  intro m hm
  simp only [B_from_A1,List.mem_singleton] at hm
  subst hm
  exact send_challenge (accepted_later le key) p run⟩

private theorem finish_A : RuleInv A_to_B_2 (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have st := pre (.linear (.user (Fact.StateA2 σ.A σ.B σ.kas σ.na σ.kab σ.mb))) (by simp [A_to_B_2])
  have key : accepted σ.A σ.B σ.kab tr := ⟨σ.na,st⟩
  have hi : senc(⟪pub "4",σ.nb⟫,σ.kab).Publishable tr := pre (.linear (.In _)) (by simp [A_to_B_2])
  obtain ⟨auth,nonce⟩ := read_challenge key hi
  refine ⟨?_,?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A_to_B_2,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact auth
    · trivial
  intro tr' le _ log
  have run := actionAt_of_logged log (a := Action.Running_A σ.A σ.B (payload (app sig "dec" [σ.nb]) σ.kab))
    (by simp [A_to_B_2,payload] <;> rfl)
  refine ⟨by simp [A_to_B_2],?_⟩
  intro m hm
  simp only [A_to_B_2,List.mem_singleton] at hm
  subst hm
  exact send_response (accepted_later le key) (Bytes.Publishable.mono_fast _ _ _ le nonce) run⟩

private theorem finish_B : RuleInv B_from_A2 (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have st := pre (.linear (.user (Fact.StateB1 σ.x σ.B σ.kbs σ.nb σ.kab))) (by simp [B_from_A2])
  have hi : senc(⟪pub "5",app sig "dec" [σ.nb]⟫,σ.kab).Publishable tr := pre (.linear (.In _)) (by simp [B_from_A2])
  refine ⟨?_,fun _ _ _ _ => ⟨by simp [B_from_A2],by simp [B_from_A2]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [B_from_A2,List.mem_singleton] at ha
  subst ha
  exact read_response st hi⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨_,init_ok⟩ | exact ⟨_,long_reveal⟩ | exact ⟨_,start⟩ | exact ⟨_,issue⟩
                  | exact ⟨_,accept_reply⟩ | exact ⟨_,accept_ticket⟩ | exact ⟨_,finish_A⟩ | exact ⟨_,finish_B⟩

theorem prior {trP : ProofTrace} {A B : Bytes} {i : Nat} {a : Action}
    (h : agreement a A B (trP.prefix i).erase) :
    (∃ j, ActionAt trP.erase j (.user a) ∧ j < i) ∨ (∃ j, ActionAt trP.erase j (.user (Action.Reveal A))) ∨
      (∃ j, ActionAt trP.erase j (.user (Action.Reveal B))) := by
  rw [Trace.erase_prefix] at h
  rcases h with ⟨j,hj⟩ | ⟨j,hj⟩ | ⟨j,hj⟩
  · exact .inl ⟨j,(actionAt_prefix hj).2,(actionAt_prefix hj).1⟩
  · exact .inr (.inl ⟨j,(actionAt_prefix hj).2⟩)
  · exact .inr (.inr ⟨j,(actionAt_prefix hj).2⟩)

end Nssk.Authentication
