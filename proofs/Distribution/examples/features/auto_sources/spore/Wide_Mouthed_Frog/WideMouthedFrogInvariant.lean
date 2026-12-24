import Shared.Inputs.WideMouthedFrogInputs
import Distribution.Shared.SharedProofCommands
import TamarinDyLean.ProofFixture
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.SemanticsIff

#tamarin_proof_fixture
set_option tamarin.corpusLemmas false
run_cmd do
  let [_, tail] := WideMouthedFrogInputs.theoryText.splitOn "\ntheory WmFrog"
    | throwError "expected the Wide-Mouthed Frog theory"
  let [body, _] := tail.splitOn "#end_spthy" | throwError "expected the end of the source theory"
  SharedProofCommands.check "WmFrog.lean" ("theory FrogChecked" ++ body ++ "#end_spthy")

open DY Tamarin
open Tamarin.Notation

namespace FrogChecked

#tamarin_proof_traces

def longUse (p : Bytes) : Usage := { type := "FrogLongTerm", tag := "", data := some p }
def sessionUse (a b : Bytes) : Usage := { type := "FrogSession", tag := "", data := some (node "pair" [a,b]) }

private theorem long_inj {a b : Bytes} (eq : longUse a = longUse b) : a = b := by simpa [longUse] using eq
private theorem session_inj {a b c d : Bytes} (eq : sessionUse a b = sessionUse c d) : a = c ∧ b = d := by
  have he : node "pair" [a,b] = node "pair" [c,d] := by simpa [sessionUse] using eq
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

def sessionInfo [Bytes.WellFormed.Def] [Bytes.label.Def] [Bytes.usage.Def] (A B k : Bytes) (tr : ProofTrace) :=
  k.WellFormed tr ∧ k.label tr = owners A B ∧ k.HasUsage (sessionUse A B) tr

abbrev payload (k : Bytes) := ⟪pub "A",pub "B",k⟫

abbrev agreement (a : Action) (A B : Bytes) (tr : ExecTrace) := observed a tr ∨ (owners A B).IsCorrupt tr

private theorem agreement_later {a A B} {tr tr' : ExecTrace} (le : tr ≤ tr') (h : agreement a A B tr) :
    agreement a A B tr' := h.imp (observed_later le) ((owners A B).isCorrupt_mono _ _ le)

def acceptedInfo [Bytes.WellFormed.Def] [Bytes.label.Def] [Bytes.usage.Def] (A B k : Bytes) (tr : ProofTrace) :=
  sessionInfo A B k tr ∨ (publicInfo k tr ∧ (owners A B).IsCorrupt tr.erase)

-- The original model has no responder challenge. The extended model supplies its Running_B event here.
private abbrev challenge (A B k : Bytes) := Action.Running_A A B (payload k)

instance authPreds : AppPreds where
  encPred _ _ _ := False
  encPredK key u m tr :=
    (∃ A B k t, m = ⟪pub "1",t,B,k⟫ ∧ u = longUse A ∧ sessionInfo A B k tr ∧
      observed (Action.Running_A A B (payload k)) tr.erase) ∨
    (∃ A B k t, m = ⟪pub "2",t,A,k⟫ ∧ u = longUse B ∧ acceptedInfo A B k tr ∧
      agreement (Action.Running_A A B (payload k)) A B tr.erase) ∨
    (∃ A B n, m = ⟪pub "3",n⟫ ∧ u = sessionUse A B ∧ publicInfo n tr ∧ observed (challenge A B key) tr.erase) ∨
    (∃ tail, m = ⟪pub "4",tail⟫ ∧ publicInfo tail tr)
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
    rcases h with ⟨a,b,k,t,eq,use,sk,run⟩ | ⟨a,b,k,t,eq,use,sk,run⟩ | ⟨a,b,n,eq,use,p,run⟩ | ⟨v,eq,p⟩
    · exact .inl ⟨a,b,k,t,eq,use,sess sk,observed_later e run⟩
    · exact .inr (.inl ⟨a,b,k,t,eq,use,accept sk,agreement_later e run⟩)
    · exact .inr (.inr (.inl ⟨a,b,n,eq,use,pubinfo p,observed_later e run⟩))
    · exact .inr (.inr (.inr ⟨v,eq,pubinfo p⟩)))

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
    | .Ltk k A => long A k tr ∧ A.Publishable tr
  inv_later := by
    intro f tr tr' le h
    cases f
    exact ⟨lift3 le h.1, Bytes.Publishable.mono_fast _ _ _ le h.2⟩

instance authActions : ActInv Action where
  inv a _ tr := match a with
    | .Secret A B k => accepted A B k tr
    | .Commit_S A B t | .Commit_B A B t => agreement (Action.Running_A A B t) A B tr.erase
    | _ => True

#tamarin_proof_invariant

private theorem esenc (xs : List Bytes) : app sig "senc" xs = node "senc" xs := app_free sig_known rfl (by decide)

private theorem pair_inj {a b c d : Bytes} (eq : ⟪a,b⟫ = ⟪c,d⟫) : a = c ∧ b = d := by
  simpa using tuple_inj sig_known rfl (xs := [a,b]) (ys := [c,d]) rfl eq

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

private theorem accept_info {A B k : Bytes} {tr : ProofTrace} (h : accepted A B k tr) : acceptedInfo A B k tr :=
  h.imp sess_info (fun ⟨p,c⟩ => ⟨pub_info p,c⟩)

private theorem accept_of_info {A B k : Bytes} {tr : ProofTrace} (hi : k.Invariant tr) (h : acceptedInfo A B k tr) :
    accepted A B k tr := h.imp (fun sk => ⟨hi,sk.2⟩) (fun ⟨p,c⟩ => ⟨⟨hi,p.2⟩,c⟩)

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

private theorem init_ok : RuleInv Init (fun σ _ => (fun _ => owner σ.X, longUse σ.X)) := ⟨by
  intro σ hs fr tr wf _ fresh _ _
  refine ⟨by simp [eventInv_mkInstance, Init, ActInv.inv], ?_⟩
  intro tr' le _ _
  refine ⟨?_, by simp [Init]⟩
  intro c hc
  simp only [Init, List.mem_singleton] at hc
  subst hc
  exact ⟨lift3 le (fresh 0 (by decide)), isPub_publishable wf _⟩⟩

private theorem long_reveal : RuleInv Reveal_Longterm_Key (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  refine ⟨by simp [eventInv_mkInstance, Reveal_Longterm_Key, ActInv.inv], ?_⟩
  intro tr' le _ log
  have key := lift3 le (pre (.persistent (.user (Fact.Ltk σ.sk σ.A))) (by simp [Reveal_Longterm_Key])).1
  obtain ⟨i, hi⟩ := actionAt_of_logged log (a := Action.Reveal σ.A) (by simp [Reveal_Longterm_Key])
  refine ⟨by simp [Reveal_Longterm_Key], ?_⟩
  intro o ho
  simp only [Reveal_Longterm_Key, List.mem_singleton] at ho
  subst ho
  exact ⟨key.1, by rw [key.2.1]; exact fun _ le _ => ⟨i, actionAt_later le hi⟩⟩⟩

private theorem make_request {A B k t sk : Bytes} {tr : ProofTrace} (key : session A B k tr)
    (time : t.Publishable tr) (peer : B.Publishable tr) (longKey : long A sk tr)
    (run : observed (Action.Running_A A B (payload k)) tr.erase) :
    senc(⟪pub "1",t,B,k⟫,sk).Publishable tr := by
  have tag := pub_publishable "1" tr
  refine encrypt longKey (tuple_Invariant sig_known rfl (by simp) ?_) (tuple_canFlow sig_known rfl (by simp) ?_)
    (.inl ⟨A,B,k,t,rfl,rfl,sess_info key,run⟩)
  · simpa using And.intro tag.1 ⟨time.1,peer.1,key.1⟩
  · have flow : (k.label tr).CanFlow (sk.label tr) tr.erase := by
      rw [key.2.1,longKey.2.1]; exact Label.join_canFlow_left _ _ _
    simpa using And.intro (publishable_canFlow tag _) ⟨publishable_canFlow time _,publishable_canFlow peer _,flow⟩

private theorem make_ticket {A B k t sk : Bytes} {tr : ProofTrace} (key : accepted A B k tr)
    (time : t.Publishable tr) (peer : A.Publishable tr) (longKey : long B sk tr)
    (run : agreement (Action.Running_A A B (payload k)) A B tr.erase) :
    senc(⟪pub "2",t,A,k⟫,sk).Publishable tr := by
  have tag := pub_publishable "2" tr
  have ki : k.Invariant tr := key.elim (fun h => h.1) (fun h => h.1.1)
  refine encrypt longKey (tuple_Invariant sig_known rfl (by simp) ?_) (tuple_canFlow sig_known rfl (by simp) ?_)
    (.inr (.inl ⟨A,B,k,t,rfl,rfl,accept_info key,run⟩))
  · simpa using And.intro tag.1 ⟨time.1,peer.1,ki⟩
  · have flow : (k.label tr).CanFlow (sk.label tr) tr.erase := by
      rcases key with auth | ⟨p,_⟩
      · rw [auth.2.1,longKey.2.1]; exact Label.join_canFlow_right _ _ _
      · exact publishable_canFlow p _
    simpa using And.intro (publishable_canFlow tag _) ⟨publishable_canFlow time _,publishable_canFlow peer _,flow⟩

private theorem read_request {A B k t lk : Bytes} {tr : ProofTrace} (hk : long A lk tr)
    (hp : senc(⟪pub "1",t,B,k⟫,lk).Publishable tr) :
    accepted A B k tr ∧ agreement (Action.Running_A A B (payload k)) A B tr.erase := by
  obtain ⟨hi, pred | ⟨hm,hc⟩⟩ := decrypt hk hp
  · rcases pred with ⟨a,b,v,s,eq,use,sk,run⟩ | ⟨a,b,v,s,eq,use,sk,run⟩ | ⟨_,_,_,eq,_⟩ | ⟨_,eq,_⟩
    · obtain rfl := long_inj use
      have hh := tuple_inj sig_known rfl (by simp) eq
      simp only [List.cons.injEq, and_true, true_and] at hh
      obtain ⟨rfl,rfl,rfl⟩ := hh
      have ki := tuple_args_Invariant sig_known rfl hi k (by simp)
      exact ⟨.inl ⟨ki,sk.2⟩,.inl run⟩
    all_goals exact False.elim (tag_ne (by decide) eq)
  · exact ⟨.inr ⟨tuple_args_publishable sig_known rfl hm (by simp) k (by simp),.inl hc⟩,.inr (.inl hc)⟩

private theorem read_ticket {A B k t lk : Bytes} {tr : ProofTrace} (hk : long B lk tr)
    (hp : senc(⟪pub "2",t,A,k⟫,lk).Publishable tr) :
    accepted A B k tr ∧ agreement (Action.Running_A A B (payload k)) A B tr.erase := by
  obtain ⟨hi, pred | ⟨hm,hc⟩⟩ := decrypt hk hp
  · rcases pred with ⟨a,b,v,s,eq,use,sk,run⟩ | ⟨a,b,v,s,eq,use,sk,run⟩ | ⟨_,_,_,eq,_⟩ | ⟨_,eq,_⟩
    · exact False.elim (tag_ne (by decide) eq)
    · obtain rfl := long_inj use
      have hh := tuple_inj sig_known rfl (by simp) eq
      simp only [List.cons.injEq, and_true, true_and] at hh
      obtain ⟨rfl,rfl,rfl⟩ := hh
      have ki := tuple_args_Invariant sig_known rfl hi k (by simp)
      exact ⟨accept_of_info ki sk,run⟩
    all_goals exact False.elim (tag_ne (by decide) eq)
  · exact ⟨.inr ⟨tuple_args_publishable sig_known rfl hm (by simp) k (by simp),.inr hc⟩,.inr (.inr hc)⟩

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
  refine ⟨by simp [A_to_S], ?_⟩
  intro m hm
  simp only [A_to_S, List.mem_singleton] at hm
  subst hm
  exact pair_pub (isPub_publishable wf.2.1 _) (make_request (lift3 le key) time
    (isPub_publishable wf.2.2 _) (lift3 le lk.1) run)⟩

private theorem server_ok : RuleInv S_to_B (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  have ka := pre (.persistent (.user (Fact.Ltk σ.kas σ.a))) (by simp [S_to_B])
  have kb := pre (.persistent (.user (Fact.Ltk σ.kbs σ.b))) (by simp [S_to_B])
  have hp : ⟪σ.a,senc(⟪pub "1",σ.ta,σ.b,σ.kab⟫,σ.kas)⟫.Publishable tr := pre (.linear (.In _)) (by simp [S_to_B])
  obtain ⟨key,run⟩ := read_request (t := σ.ta) (B := σ.b) (k := σ.kab) ka.1 (tuple_args_publishable sig_known rfl hp (by simp) _ (by simp))
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [S_to_B, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact key
    · trivial
    · exact run
  intro tr' le _ _
  have ts := lift3 le (fresh 0 (by decide))
  have time : fr[0].Publishable tr' := ⟨ts.1, by rw [ts.2.1]; exact Label.canFlow_refl _ _⟩
  refine ⟨by simp [S_to_B], ?_⟩
  intro m hm
  simp only [S_to_B,List.mem_singleton] at hm
  subst hm
  exact make_ticket (accepted_later le key) time (Bytes.Publishable.mono_fast _ _ _ le ka.2)
    (lift3 le kb.1) (agreement_later (Trace.erase.mono _ _ le) run)⟩

private theorem b_ok : RuleInv B_from_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have kb := pre (.persistent (.user (Fact.Ltk σ.kbs σ.B))) (by simp [B_from_S])
  have hp : senc(⟪pub "2",σ.ts,σ.a,σ.kab⟫,σ.kbs).Publishable tr := pre (.linear (.In _)) (by simp [B_from_S])
  obtain ⟨key,run⟩ := read_ticket kb.1 hp
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [B_from_S],by simp [B_from_S]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [B_from_S, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact key
  · exact run⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨_, init_ok⟩ | exact ⟨_, long_reveal⟩ | exact ⟨_, a_ok⟩
                  | exact ⟨_, server_ok⟩ | exact ⟨_, b_ok⟩

theorem prior {trP : ProofTrace} {A B : Bytes} {i : Nat} {a : Action}
    (h : agreement a A B (trP.prefix i).erase) :
    (∃ j, ActionAt trP.erase j (.user a) ∧ j < i) ∨ (∃ j, ActionAt trP.erase j (.user (Action.Reveal A))) ∨
      (∃ j, ActionAt trP.erase j (.user (Action.Reveal B))) := by
  rw [Trace.erase_prefix] at h
  rcases h with ⟨j,hj⟩ | ⟨j,hj⟩ | ⟨j,hj⟩
  · exact .inl ⟨j,(actionAt_prefix hj).2,(actionAt_prefix hj).1⟩
  · exact .inr (.inl ⟨j,(actionAt_prefix hj).2⟩)
  · exact .inr (.inr ⟨j,(actionAt_prefix hj).2⟩)

end FrogChecked
