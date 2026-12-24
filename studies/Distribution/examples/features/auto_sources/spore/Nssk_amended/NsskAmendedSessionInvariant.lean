import Distribution.examples.features.auto_sources.spore.Nssk_amended.Theory
import Shared.Lemmas.NsskAmendedShared
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace Nssk_amended.Authentication

run_cmd NsskAmendedShared.reuse "#tamarin_proof_traces" "instance authPreds : AppPreds where"

instance authPreds : AppPreds where
  encPred _ _ _ := False
  encPredK key u m tr :=
    (∃ A B na k ct, m = ⟪pub "4",na,B,k,ct⟫ ∧ u = longUse A ∧ sessionInfo A B na k tr ∧ publicInfo ct tr) ∨
    (∃ A B na k nb, m = ⟪pub "5",k,nb,A⟫ ∧ u = longUse B ∧ sessionInfo A B na k tr) ∨
    (∃ A B na nb, m = ⟪pub "6",nb⟫ ∧ u = sessionUse A B na ∧ publicInfo nb tr ∧
      observed (Action.Running_B A B (payload nb key)) tr.erase) ∨
    (∃ A B na nb, m = ⟪pub "7",app sig "dec" [nb]⟫ ∧ u = sessionUse A B na ∧
      observed (Action.Running_A A B (payload (app sig "dec" [nb]) key)) tr.erase) ∨
    (∃ x nb, m = ⟪pub "2",x,nb⟫ ∧ publicInfo nb tr)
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
    rcases h with ⟨a,b,n,k,ct,eq,use,sk,p⟩ | ⟨a,b,n,k,v,eq,use,sk⟩ | ⟨a,b,n,v,eq,use,p,run⟩ | ⟨a,b,n,v,eq,use,run⟩ | ⟨x,nb,eq,p⟩
    · exact .inl ⟨a,b,n,k,ct,eq,use,sess sk,pubinfo p⟩
    · exact .inr (.inl ⟨a,b,n,k,v,eq,use,sess sk⟩)
    · exact .inr (.inr (.inl ⟨a,b,n,v,eq,use,pubinfo p,observed_later e run⟩))
    · exact .inr (.inr (.inr (.inl ⟨a,b,n,v,eq,use,observed_later e run⟩)))
    · exact .inr (.inr (.inr (.inr ⟨x,nb,eq,pubinfo p⟩))))

run_cmd NsskAmendedShared.reuse "#tamarin_proof_bytes" "instance authFacts"

instance authFacts : FactInv Fact where
  inv f tr := match f with
    | .LongtermKey k A => long A k tr
    | .StateA3 A B _ na _ k _ => acceptedFor A B na k tr
    | .StateB1 _ _ _ nb => nb.Publishable tr
    | .StateB2 A B _ _ k => accepted A B k tr
    | _ => True
  inv_later := by intro f tr tr' le h; cases f <;> first | exact lift3 le h | exact acceptedFor_later le h | exact accepted_later le h | exact Bytes.Publishable.mono_fast _ _ _ le h | trivial

run_cmd NsskAmendedShared.reuse "abbrev agreement" "private theorem make_ticket"

private theorem make_ticket {A B na k nb lk : Bytes} {tr : ProofTrace} (key : session A B na k tr)
    (nonce : nb.Publishable tr) (peer : A.Publishable tr) (longKey : long B lk tr) : senc(⟪pub "5",k,nb,A⟫,lk).Publishable tr := by
  have tag := pub_publishable "5" tr
  refine encrypt longKey (tuple_Invariant sig_known rfl (by simp) ?_) (tuple_canFlow sig_known rfl (by simp) ?_)
    (.inr (.inl ⟨A,B,na,k,nb,rfl,rfl,sess_info key⟩))
  · simpa using And.intro tag.1 ⟨key.1,nonce.1,peer.1⟩
  · have flow : (k.label tr).CanFlow (lk.label tr) tr.erase := by
      rw [key.2.1,longKey.2.1]; exact Label.join_canFlow_right _ _ _
    simpa using And.intro (publishable_canFlow tag _) ⟨flow,publishable_canFlow nonce _,publishable_canFlow peer _⟩

run_cmd NsskAmendedShared.reuse "private theorem make_reply" "private theorem read_reply"

private theorem read_reply {A B n t ticket k : Bytes} {tr : ProofTrace}
    (hk : long A k tr) (hp : senc(⟪pub "4",t,B,n,ticket⟫,k).Publishable tr) :
    acceptedFor A B t n tr ∧ ticket.Publishable tr := by
  obtain ⟨hi, pred | ⟨hm, hc⟩⟩ := decrypt hk hp
  · rcases pred with ⟨a,b,s,v,ct,eq,tag,sk,p⟩ | ⟨_,_,_,_,_,eq,_⟩ | ⟨_,_,_,_,eq,_⟩ | ⟨_,_,_,_,eq,_⟩ | ⟨_,_,eq,_⟩
    · obtain rfl := long_inj tag
      have hh := tuple_inj sig_known rfl (by simp) eq
      simp only [List.cons.injEq, and_true, true_and] at hh
      obtain ⟨rfl,rfl,rfl,rfl⟩ := hh
      exact ⟨.inl ⟨tuple_args_Invariant sig_known rfl hi n (by simp), sk.2⟩,
        tuple_args_Invariant sig_known rfl hi ticket (by simp), p.2⟩
    all_goals exact False.elim (tag_ne (by decide) eq)
  · exact ⟨.inr ⟨tuple_args_publishable sig_known rfl hm (by simp) n (by simp), .inl hc⟩,
      tuple_args_publishable sig_known rfl hm (by simp) ticket (by simp)⟩

private theorem read_ticket {A B nb n k : Bytes} {tr : ProofTrace} (hk : long B k tr)
    (hp : senc(⟪pub "5",n,nb,A⟫,k).Publishable tr) : accepted A B n tr := by
  obtain ⟨hi, pred | ⟨hm, hc⟩⟩ := decrypt hk hp
  · rcases pred with ⟨_,_,_,_,_,eq,_⟩ | ⟨a,b,s,v,_,eq,tag,sk⟩ | ⟨_,_,_,_,eq,_⟩ | ⟨_,_,_,_,eq,_⟩ | ⟨_,_,eq,_⟩
    · exact False.elim (tag_ne (by decide) eq)
    · obtain rfl := long_inj tag
      have hh := tuple_inj sig_known rfl (by simp) eq
      simp only [List.cons.injEq, and_true, true_and] at hh
      obtain ⟨rfl,rfl,rfl⟩ := hh
      exact ⟨s,.inl ⟨tuple_args_Invariant sig_known rfl hi n (by simp), sk.2⟩⟩
    all_goals exact False.elim (tag_ne (by decide) eq)
  · exact ⟨pub "",.inr ⟨tuple_args_publishable sig_known rfl hm (by simp) n (by simp), .inr hc⟩⟩

run_cmd NsskAmendedShared.reuse "private theorem pair_pub" "private theorem read_challenge"

private theorem read_challenge {A B k nb : Bytes} {tr : ProofTrace} (key : accepted A B k tr)
    (hp : senc(⟪pub "6",nb⟫,k).Publishable tr) :
    agreement (Action.Running_B A B (payload nb k)) A B tr.erase ∧ nb.Publishable tr := by
  obtain ⟨na,key⟩ := key
  rcases key with auth | ⟨kp, hc⟩
  · obtain ⟨hi, pred | ⟨hm,hc⟩⟩ := decrypt auth hp
    · rcases pred with ⟨_,_,_,_,_,eq,_⟩ | ⟨_,_,_,_,_,eq,_⟩ | ⟨a,b,na2,n,eq,use,p,run⟩ | ⟨_,_,_,_,eq,_⟩ | ⟨_,_,eq,_⟩
      · exact False.elim (tag_ne (by decide) eq)
      · exact False.elim (tag_ne (by decide) eq)
      · obtain ⟨rfl,rfl,rfl⟩ := session_inj use
        obtain rfl := (pair_inj eq).2
        exact ⟨.inl run, tuple_args_Invariant sig_known rfl hi nb (by simp), p.2⟩
      · exact False.elim (tag_ne (by decide) eq)
      · exact False.elim (tag_ne (by decide) eq)
    · exact ⟨.inr hc, tuple_args_publishable sig_known rfl hm (by simp) nb (by simp)⟩
  · exact ⟨.inr hc, tuple_args_publishable sig_known rfl (dec_public hp kp) (by simp) nb (by simp)⟩

private theorem send_response {A B k nb : Bytes} {tr : ProofTrace} (key : accepted A B k tr)
    (nonce : nb.Publishable tr) (run : observed (Action.Running_A A B (payload (app sig "dec" [nb]) k)) tr.erase) :
    senc(⟪pub "7",app sig "dec" [nb]⟫,k).Publishable tr := by
  have hh : (app sig "dec" [nb]).Publishable tr := app_publishable sig_known _ _ (by simpa using nonce)
  have hp := pair_pub (pub_publishable "7" tr) hh
  obtain ⟨na,key⟩ := key
  rcases key with auth | ⟨kp,_⟩
  · exact encrypt auth hp.1 (publishable_canFlow hp _) (.inr (.inr (.inr (.inl ⟨A,B,na,nb,rfl,rfl,run⟩))))
  · exact enc_public hp kp

private theorem read_response {A B k nb : Bytes} {tr : ProofTrace} (key : accepted A B k tr)
    (hp : senc(⟪pub "7",app sig "dec" [nb]⟫,k).Publishable tr) :
    agreement (Action.Running_A A B (payload (app sig "dec" [nb]) k)) A B tr.erase := by
  obtain ⟨na,key⟩ := key
  rcases key with auth | ⟨_, hc⟩
  · obtain ⟨_, pred | ⟨_,hc⟩⟩ := decrypt auth hp
    · rcases pred with ⟨_,_,_,_,_,eq,_⟩ | ⟨_,_,_,_,_,eq,_⟩ | ⟨_,_,_,_,eq,_⟩ | ⟨a,b,na2,n,eq,use,run⟩ | ⟨_,_,eq,_⟩
      · exact False.elim (tag_ne (by decide) eq)
      · exact False.elim (tag_ne (by decide) eq)
      · exact False.elim (tag_ne (by decide) eq)
      · obtain ⟨rfl,rfl,rfl⟩ := session_inj use
        obtain rfl := dec_inj (pair_inj eq).2
        exact .inl run
      · exact False.elim (tag_ne (by decide) eq)
    · exact .inr hc
  · exact .inr hc

private theorem make_nonce {A x nb lk : Bytes} {tr : ProofTrace} (key : long A lk tr)
    (hx : x.Publishable tr) (hn : nb.Publishable tr) : senc(⟪pub "2",x,nb⟫,lk).Publishable tr := by
  have p := pair_pub (pub_publishable "2" tr) (pair_pub hx hn)
  exact encrypt key p.1 (publishable_canFlow p _) (.inr (.inr (.inr (.inr ⟨x,nb,rfl,pub_info hn⟩))))

private theorem read_nonce {A x nb lk : Bytes} {tr : ProofTrace} (key : long A lk tr)
    (p : senc(⟪pub "2",x,nb⟫,lk).Publishable tr) : nb.Publishable tr := by
  obtain ⟨hi,pred | ⟨plain,_⟩⟩ := decrypt key p
  · rcases pred with ⟨_,_,_,_,_,eq,_⟩ | ⟨_,_,_,_,_,eq,_⟩ | ⟨_,_,_,_,eq,_⟩ | ⟨_,_,_,_,eq,_⟩ | ⟨_,v,eq,h⟩
    all_goals try exact False.elim (tag_ne (by decide) eq)
    have hh := tuple_inj sig_known rfl (by simp) eq
    simp only [List.cons.injEq, and_true, true_and] at hh
    obtain ⟨rfl,rfl⟩ := hh
    exact ⟨tuple_args_Invariant sig_known rfl hi nb (by simp),h.2⟩
  · exact tuple_args_publishable sig_known rfl plain (by simp) nb (by simp)

private theorem start : RuleInv A_to_B1 (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr wf _ _ _ _
  refine ⟨by simp [eventInv_mkInstance,A_to_B1],?_⟩
  intro tr' le _ _
  refine ⟨by simp [A_to_B1,FactInv.inv],?_⟩
  intro m hm
  simp only [A_to_B1,List.mem_singleton] at hm
  subst hm
  exact pair_pub (pub_publishable "1" _) (isPub_publishable wf.2.1 _)⟩

private theorem nonce_request : RuleInv B_to_A1 (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  refine ⟨by simp [eventInv_mkInstance,B_to_A1],?_⟩
  intro tr' le _ _
  have f := lift3 le (fresh 0 (by decide))
  have p : fr[0].Publishable tr' := ⟨f.1,by rw [f.2.1]; exact Label.canFlow_refl _ _⟩
  have kb := lift3 le (pre (.persistent (.user (Fact.LongtermKey σ.kbs σ.B))) (by simp [B_to_A1]))
  have hi : ⟪pub "1",σ.x⟫.Publishable tr' := Bytes.Publishable.mono_fast _ tr tr' le
    (pre (.linear (.In _)) (by simp [B_to_A1]))
  refine ⟨?_,?_⟩
  · intro c hc
    simp only [B_to_A1,List.mem_singleton] at hc
    subst hc
    exact p
  intro m hm
  simp only [B_to_A1,List.mem_singleton] at hm
  subst hm
  exact make_nonce kb (tuple_args_publishable sig_known rfl hi (by simp) σ.x (by simp)) p⟩

private theorem request : RuleInv A_to_S (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr wf _ fresh _ pre
  refine ⟨by simp [eventInv_mkInstance,A_to_S],?_⟩
  intro tr' le _ _
  have f := lift3 le (fresh 0 (by decide))
  have p : fr[0].Publishable tr' := ⟨f.1,by rw [f.2.1]; exact Label.canFlow_refl _ _⟩
  have hi : σ.mb.Publishable tr' := Bytes.Publishable.mono_fast _ tr tr' le (pre (.linear (.In σ.mb)) (by simp [A_to_S]))
  refine ⟨by simp [A_to_S,FactInv.inv],?_⟩
  intro m hm
  simp only [A_to_S,List.mem_singleton] at hm
  subst hm
  exact pair_pub (pub_publishable "3" _) (pair_pub (isPub_publishable wf.1 _)
    (pair_pub (isPub_publishable wf.2.1 _) (pair_pub p hi)))⟩

private theorem issue : RuleInv S_to_A (fun σ _ => (fun _ => owners σ.a σ.b,sessionUse σ.a σ.b σ.na)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  have key : session σ.a σ.b σ.na fr[0] tr := fresh 0 (by decide)
  refine ⟨?_,?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [S_to_A,List.mem_singleton] at ha
    subst ha
    exact ⟨σ.na,.inl key⟩
  intro tr' le _ _
  have ka := lift3 le (pre (.persistent (.user (Fact.LongtermKey σ.kas σ.a))) (by simp [S_to_A]))
  have kb := lift3 le (pre (.persistent (.user (Fact.LongtermKey σ.kbs σ.b))) (by simp [S_to_A]))
  have hi : ⟪pub "3",σ.a,σ.b,σ.na,senc(⟪pub "2",σ.a,σ.nb⟫,σ.kbs)⟫.Publishable tr' := Bytes.Publishable.mono_fast _ tr tr' le
    (pre (.linear (.In _)) (by simp [S_to_A]))
  have parts := tuple_args_publishable sig_known rfl hi (by simp)
  have nonce := read_nonce (x := σ.a) (nb := σ.nb) kb (parts _ (by simp))
  have ticket := make_ticket (lift3 le key) nonce (parts σ.a (by simp)) kb
  refine ⟨by simp [S_to_A,FactInv.inv],?_⟩
  intro m hm
  simp only [S_to_A,List.mem_singleton] at hm
  subst hm
  exact make_reply (lift3 le key) (parts σ.na (by simp)) (parts σ.b (by simp)) ticket ka⟩

private theorem accept_reply : RuleInv A_to_B2 (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have ka := pre (.persistent (.user (Fact.LongtermKey σ.kas σ.A))) (by simp [A_to_B2])
  have hi : senc(⟪pub "4",σ.na,σ.B,σ.kab,σ.mb2⟫,σ.kas).Publishable tr := pre (.linear (.In _)) (by simp [A_to_B2])
  obtain ⟨key,ticket⟩ := read_reply ka hi
  refine ⟨by simp [eventInv_mkInstance,A_to_B2],?_⟩
  intro tr' le _ _
  refine ⟨?_,?_⟩
  · intro c hc
    simp only [A_to_B2,List.mem_singleton] at hc
    subst hc
    exact acceptedFor_later le key
  intro m hm
  simp only [A_to_B2,List.mem_singleton] at hm
  subst hm
  exact Bytes.Publishable.mono_fast _ _ _ le ticket⟩

private theorem accept_ticket : RuleInv B_to_A2 (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have kb := pre (.persistent (.user (Fact.LongtermKey σ.kbs σ.B))) (by simp [B_to_A2])
  have hi : senc(⟪pub "5",σ.kab,σ.nb,σ.x⟫,σ.kbs).Publishable tr := pre (.linear (.In _)) (by simp [B_to_A2])
  have key := read_ticket kb hi
  refine ⟨by simp [eventInv_mkInstance,B_to_A2,ActInv.inv],?_⟩
  intro tr' le _ log
  have p : σ.nb.Publishable tr' := Bytes.Publishable.mono_fast _ _ _ le
    (pre (.linear (.user (Fact.StateB1 σ.x σ.B σ.kbs σ.nb))) (by simp [B_to_A2]))
  have run := actionAt_of_logged log (a := Action.Running_B σ.x σ.B (payload σ.nb σ.kab)) (by simp [B_to_A2,payload] <;> rfl)
  refine ⟨?_,?_⟩
  · intro c hc
    simp only [B_to_A2,List.mem_singleton] at hc
    subst hc
    exact accepted_later le key
  intro m hm
  simp only [B_to_A2,List.mem_singleton] at hm
  subst hm
  exact send_challenge (accepted_later le key) p run⟩

private theorem finish_A : RuleInv A_to_B3 (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have st := pre (.linear (.user (Fact.StateA3 σ.A σ.B σ.kas σ.na σ.mb σ.kab σ.mb2))) (by simp [A_to_B3])
  have key : accepted σ.A σ.B σ.kab tr := ⟨σ.na,st⟩
  have hi : senc(⟪pub "6",σ.nb⟫,σ.kab).Publishable tr := pre (.linear (.In _)) (by simp [A_to_B3])
  obtain ⟨auth,nonce⟩ := read_challenge key hi
  refine ⟨?_,?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A_to_B3,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact auth
    · trivial
  intro tr' le _ log
  have run := actionAt_of_logged log (a := Action.Running_A σ.A σ.B (payload (app sig "dec" [σ.nb]) σ.kab))
    (by simp [A_to_B3,payload] <;> rfl)
  refine ⟨by simp [A_to_B3],?_⟩
  intro m hm
  simp only [A_to_B3,List.mem_singleton] at hm
  subst hm
  exact send_response (accepted_later le key) (Bytes.Publishable.mono_fast _ _ _ le nonce) run⟩

private theorem finish_B : RuleInv B_from_A (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have st := pre (.linear (.user (Fact.StateB2 σ.x σ.B σ.kbs σ.nb σ.kab))) (by simp [B_from_A])
  have hi : senc(⟪pub "7",app sig "dec" [σ.nb]⟫,σ.kab).Publishable tr := pre (.linear (.In _)) (by simp [B_from_A])
  refine ⟨?_,fun _ _ _ _ => ⟨by simp [B_from_A],by simp [B_from_A]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [B_from_A,List.mem_singleton] at ha
  subst ha
  exact read_response st hi⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨_,init_ok⟩ | exact ⟨_,long_reveal⟩ | exact ⟨_,start⟩ | exact ⟨_,nonce_request⟩
                  | exact ⟨_,request⟩ | exact ⟨_,issue⟩
                  | exact ⟨_,accept_reply⟩ | exact ⟨_,accept_ticket⟩ | exact ⟨_,finish_A⟩ | exact ⟨_,finish_B⟩

run_cmd NsskAmendedShared.reuse "theorem prior" "end Nssk.Authentication"

end Nssk_amended.Authentication
