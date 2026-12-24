import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.Theory
import ProofReuse.WideMouthedFrog.Invariant
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.TraceInvP

open DY Tamarin
open Tamarin.Notation

namespace WmFrogLowe.Authentication

run_cmd WideMouthedFrogShared.reuse "#tamarin_proof_traces" "-- The original model"

private abbrev challenge (A B k : Bytes) := Action.Running_B A B (payload k)

/-- The initiator accepted this challenge at the input handle of its completion event. -/
def acknowledged (A B k nb : Bytes) (tr : ExecTrace) :=
  ∃ (j v : Nat) (ri : RuleInstance Action), tr.EventLoggedAt ri j ∧
    .user (Action.Commit_A A B (payload k)) ∈ ri.actions ∧ ri.linear[1]? = some v ∧
    (tr.at? v : Option (StE Fact)) = some ⟨.In senc(⟪pub "3",nb⟫,k)⟩

private theorem slot_later {tr tr' : ExecTrace} {v : Nat} {f : LFact Fact} (le : tr ≤ tr')
    (h : (tr.at? v : Option (StE Fact)) = some ⟨f⟩) : (tr'.at? v : Option (StE Fact)) = some ⟨f⟩ := by
  have hm := Trace.at?.mono (EntryT := StE Fact) tr tr' v le
  rwa [h] at hm

private theorem acknowledged_later {A B k nb : Bytes} {tr tr' : ExecTrace} (le : tr ≤ tr')
    (h : acknowledged A B k nb tr) : acknowledged A B k nb tr' := by
  obtain ⟨j,v,ri,log,act,handle,slot⟩ := h
  exact ⟨j,v,ri,Trace.EventLoggedAt.mono _ _ _ _ le log,act,handle,slot_later le slot⟩

instance authPreds : AppPreds where
  encPred _ _ _ := False
  encPredK key u m tr :=
    (∃ A B k t, m = ⟪pub "1",t,B,k⟫ ∧ u = longUse A ∧ sessionInfo A B k tr ∧
      observed (Action.Running_A A B (payload k)) tr.erase) ∨
    (∃ A B k t, m = ⟪pub "2",t,A,k⟫ ∧ u = longUse B ∧ acceptedInfo A B k tr ∧
      agreement (Action.Running_A A B (payload k)) A B tr.erase) ∨
    (∃ A B n, m = ⟪pub "3",n⟫ ∧ u = sessionUse A B ∧ publicInfo n tr ∧ observed (challenge A B key) tr.erase) ∨
    (∃ nb, m = ⟪pub "4",app sig "succ" [nb]⟫ ∧ ∃ A B, u = sessionUse A B ∧ acknowledged A B key nb tr.erase)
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
    have accept {a b k} (h : acceptedInfo a b k tr) : acceptedInfo a b k tr' :=
      h.imp sess (fun ⟨p,c⟩ => ⟨pubinfo p, (owners a b).isCorrupt_mono _ _ e c⟩)
    rcases h with ⟨a,b,k,t,eq,use,sk,run⟩ | ⟨a,b,k,t,eq,use,sk,run⟩ | ⟨a,b,n,eq,use,p,run⟩ | ⟨v,eq,a,b,use,ack⟩
    · exact .inl ⟨a,b,k,t,eq,use,sess sk,observed_later e run⟩
    · exact .inr (.inl ⟨a,b,k,t,eq,use,accept sk,agreement_later e run⟩)
    · exact .inr (.inr (.inl ⟨a,b,n,eq,use,pubinfo p,observed_later e run⟩))
    · exact .inr (.inr (.inr ⟨v,eq,a,b,use,acknowledged_later e ack⟩)))

run_cmd WideMouthedFrogShared.reuse "#tamarin_proof_bytes" "instance authFacts"

instance authFacts : FactInv Fact where
  inv f tr := match f with
    | .Ltk k A => long A k tr ∧ A.Publishable tr
    | .StateA A B _ _ k => session A B k tr
    | .StateB A B _ k _ => accepted A B k tr ∧ agreement (Action.Running_A A B (payload k)) A B tr.erase
  inv_later := by
    intro f tr tr' le h
    cases f
    all_goals first
      | exact ⟨lift3 le h.1, Bytes.Publishable.mono_fast _ _ _ le h.2⟩
      | exact lift3 le h
      | exact ⟨accepted_later le h.1, agreement_later (Trace.erase.mono _ _ le) h.2⟩

instance authActions : ActInv Action where
  inv a _ tr := match a with
    | .Secret A B k => accepted A B k tr
    | .Commit_S A B t | .Commit_B A B t => agreement (Action.Running_A A B t) A B tr.erase
    | .Commit_A A B t => agreement (Action.Running_B A B t) A B tr.erase
    | _ => True

run_cmd WideMouthedFrogShared.reuse "#tamarin_proof_invariant" "private theorem a_ok"

private theorem a_ok : RuleInv A_to_S (fun σ i =>
    (fun _ => if i = 1 then owners σ.A σ.B else Label.pub, if i = 1 then sessionUse σ.A σ.B else Usage.nothing)) := ⟨by
  intro σ hs fr tr wf _ fresh _ pre
  have key : session σ.A σ.B fr[1] tr := fresh 1 (by decide)
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A_to_S, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact .inl key
    · trivial
  intro tr' le _ log
  have ts := lift3 le (fresh 0 (by decide))
  have time : fr[0].Publishable tr' := ⟨ts.1, by rw [ts.2.1]; exact Label.canFlow_refl _ _⟩
  have lk := pre (.persistent (.user (Fact.Ltk σ.kas σ.A))) (by simp [A_to_S])
  have run := actionAt_of_logged log (a := Action.Running_A σ.A σ.B (payload fr[1])) (by simp [A_to_S, payload] <;> rfl)
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [A_to_S, List.mem_singleton] at hc
    subst hc
    exact lift3 le key
  intro m hm
  simp only [A_to_S, List.mem_singleton] at hm
  subst hm
  exact pair_pub (isPub_publishable wf.2.1 _) (make_request (lift3 le key) time
    (isPub_publishable wf.2.2 _) (lift3 le lk.1) run)⟩

run_cmd WideMouthedFrogShared.reuse "private theorem server_ok" "private theorem b_ok"

private theorem send_challenge {A B k nb : Bytes} {tr : ProofTrace} (key : accepted A B k tr)
    (nonce : nb.Publishable tr) (run : observed (Action.Running_B A B (payload k)) tr.erase) :
    senc(⟪pub "3",nb⟫,k).Publishable tr := by
  have hp := pair_pub (pub_publishable "3" tr) nonce
  rcases key with auth | ⟨kp,_⟩
  · exact encrypt auth hp.1 (publishable_canFlow hp _) (.inr (.inr (.inl
      ⟨A,B,nb,rfl,rfl,pub_info nonce,run⟩)))
  · exact enc_public hp kp

private theorem read_challenge {A B k nb : Bytes} {tr : ProofTrace} (key : accepted A B k tr)
    (hp : senc(⟪pub "3",nb⟫,k).Publishable tr) :
    agreement (Action.Running_B A B (payload k)) A B tr.erase ∧ nb.Publishable tr := by
  rcases key with auth | ⟨kp, hc⟩
  · obtain ⟨hi, pred | ⟨hm,hc⟩⟩ := decrypt auth hp
    · rcases pred with ⟨_,_,_,_,eq,_⟩ | ⟨_,_,_,_,eq,_⟩ | ⟨a,b,n,eq,use,p,run⟩ | ⟨_,eq,_⟩
      · exact False.elim (tag_ne (by decide) eq)
      · exact False.elim (tag_ne (by decide) eq)
      · obtain ⟨rfl,rfl⟩ := session_inj use
        obtain rfl := (pair_inj eq).2
        exact ⟨.inl run, tuple_args_Invariant sig_known rfl hi nb (by simp), p.2⟩
      · exact False.elim (tag_ne (by decide) eq)
    · exact ⟨.inr hc, tuple_args_publishable sig_known rfl hm (by simp) nb (by simp)⟩
  · exact ⟨.inr hc, tuple_args_publishable sig_known rfl (dec_public hp kp) (by simp) nb (by simp)⟩

private theorem b_challenge : RuleInv B_to_A (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  have kb := pre (.persistent (.user (Fact.Ltk σ.kbs σ.B))) (by simp [B_to_A])
  have hp : senc(⟪pub "2",σ.ts,σ.a,σ.kab⟫,σ.kbs).Publishable tr := pre (.linear (.In _)) (by simp [B_to_A])
  obtain ⟨key,run⟩ := read_ticket kb.1 hp
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [B_to_A,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact key
    · trivial
  intro tr' le _ log
  have k := accepted_later le key
  have hb := actionAt_of_logged log (a := Action.Running_B σ.a σ.B (payload σ.kab)) (by simp [B_to_A,payload] <;> rfl)
  have f := lift3 le (fresh 0 (by decide))
  have p : fr[0].Publishable tr' := ⟨f.1, by rw [f.2.1]; exact Label.canFlow_refl _ _⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [B_to_A,List.mem_singleton] at hc
    subst hc
    exact ⟨k,agreement_later (Trace.erase.mono _ _ le) run⟩
  intro m hm
  simp only [B_to_A,List.mem_singleton] at hm
  subst hm
  exact send_challenge k p hb⟩

private theorem a_response : RuleInvP A_to_B (fun _ _ => (fun _ => Label.pub,fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ len pre handles
  have st := pre (.linear (.user (Fact.StateA σ.A σ.B σ.kas σ.ta σ.kab))) (by simp [A_to_B])
  have hp : senc(⟪pub "3",σ.nb⟫,σ.kab).Publishable tr := pre (.linear (.In _)) (by simp [A_to_B])
  obtain ⟨run,n⟩ := read_challenge (.inl st) hp
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A_to_B,List.mem_singleton] at ha
    subst ha
    exact run
  intro tr' le _ log
  refine ⟨by simp [A_to_B], ?_⟩
  intro m hm
  simp only [A_to_B, List.mem_singleton] at hm
  subst hm
  have key := lift3 le st
  have sn : (app sig "succ" [σ.nb]).Publishable tr' :=
    app_publishable sig_known _ _ (by simpa using Bytes.Publishable.mono_fast _ _ _ le n)
  have body := pair_pub (pub_publishable "4" tr') sn
  refine encrypt key body.1 (publishable_canFlow body _) (.inr (.inr (.inr ⟨σ.nb,rfl,σ.A,σ.B,rfl,?_⟩)))
  have count : hs.length = 3 := by simpa [A_to_B] using len
  match hs, count with
  | [u,v,w], _ =>
    have slot := handles (.linear (.In senc(⟪pub "3",σ.nb⟫,σ.kab)),w) (by simp [A_to_B])
    exact ⟨tr.length,w,_,log,by simp [mkInstance,A_to_B,payload] <;> rfl,rfl,slot_later (Trace.erase.mono _ _ le) slot⟩⟩

private theorem b_finish : RuleInv B_from_A (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have st := pre (.linear (.user (Fact.StateB σ.a σ.B σ.kbs σ.kab σ.nb))) (by simp [B_from_A])
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [B_from_A],by simp [B_from_A]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [B_from_A,List.mem_singleton] at ha
  subst ha
  exact st.2⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvP r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨_,init_ok.toP⟩ | exact ⟨_,long_reveal.toP⟩ | exact ⟨_,a_ok.toP⟩
                  | exact ⟨_,server_ok.toP⟩ | exact ⟨_,b_challenge.toP⟩ | exact ⟨_,a_response⟩ | exact ⟨_,b_finish.toP⟩

run_cmd WideMouthedFrogShared.reuse "theorem prior" "end FrogChecked"

/-- Reading the final ciphertext yields its initiator input, unless the session key is public. -/
theorem acknowledged_or_public {A B k nb : Bytes} {tr : ProofTrace} (h : accepted A B k tr)
    (hp : senc(⟪pub "4",app sig "succ" [nb]⟫,k).Publishable tr) :
    acknowledged A B k nb tr.erase ∨ k.Publishable tr := by
  rcases h with auth | ⟨known,_⟩
  · obtain ⟨_,pred | ⟨_,hc⟩⟩ := decrypt auth hp
    · rcases pred with ⟨_,_,_,_,eq,_⟩ | ⟨_,_,_,_,eq,_⟩ | ⟨_,_,_,eq,_⟩ | ⟨n,eq,a,b,use,ack⟩
      · exact False.elim (tag_ne (by decide) eq)
      · exact False.elim (tag_ne (by decide) eq)
      · exact False.elim (tag_ne (by decide) eq)
      · obtain ⟨rfl,rfl⟩ := session_inj use
        have hn := (pair_inj eq).2
        rw [app_free sig_known rfl (by decide),app_free sig_known rfl (by decide)] at hn
        have ne : nb = n := by simpa using (node_inj hn).2
        exact .inl (ne ▸ ack)
    · exact .inr ⟨auth.1,by rw [auth.2.1]; exact fun _ le _ => (owners A B).isCorrupt_mono _ _ le hc⟩
  · exact .inr known

end WmFrogLowe.Authentication
