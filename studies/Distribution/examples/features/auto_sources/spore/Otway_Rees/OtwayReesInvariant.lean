import Shared.Inputs.OtwayReesInputs
import TamarinDyLean.ProtocolProofs.TraceInvU
import Distribution.Shared.SharedProofCommands
import TamarinDyLean.ProofFixture
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.SemanticsIff

#tamarin_proof_fixture
set_option tamarin.corpusLemmas false
run_cmd do
  let [_, tail] := OtwayReesInputs.theoryText.splitOn "\ntheory Otway_Rees"
    | throwError "expected the Otway–Rees theory"
  let [body, _] := tail.splitOn "#end_spthy" | throwError "expected the end of the source theory"
  SharedProofCommands.check "Otway_Rees.lean" ("theory OtwayChecked" ++ body ++ "#end_spthy")

open DY Tamarin
open Tamarin.Notation

namespace OtwayChecked

#tamarin_proof_traces

def owner (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.Reveal A))
  isCorrupt_mono _ _ le := fun ⟨i, h⟩ => ⟨i, actionAt_later le h⟩

abbrev owners (A B : Bytes) := (owner A).join (owner B)

def observed (a : Action) (tr : ExecTrace) := ∃ i, ActionAt tr i (LAction.user a)

private theorem observed_later {a : Action} {tr tr' : ExecTrace} (le : tr ≤ tr') (h : observed a tr) :
    observed a tr' := let ⟨i, hi⟩ := h; ⟨i, actionAt_later le hi⟩

private def party (initiator : Bool) (A B : Bytes) := if initiator then A else B
private def askTag (initiator : Bool) := if initiator then "1" else "2"
private def replyTag (initiator : Bool) := if initiator then "3" else "4"
private def running (s : Bool) (A B m n : Bytes) :=
  if s then Action.Running_A A B ⟪m,n⟫ else Action.Running_B A B ⟪m,n⟫

def longUse (A : Bytes) : Usage := { type := "OtwayLongTerm", tag := "", data := some A }
def nonceUse (s : Bool) (A B m : Bytes) : Usage :=
  { type := "OtwayNonce", tag := askTag s, data := some (node "context" [A,B,m]) }
def keyUse (A B m nb : Bytes) : Usage :=
  { type := "OtwayKey", tag := "", data := some (node "session" [A,B,m,nb]) }

private theorem long_inj {a b : Bytes} (eq : longUse a = longUse b) : a = b := by simpa [longUse] using eq

private theorem nonce_inj {s : Bool} {A B m C D m' : Bytes} (h : nonceUse s A B m = nonceUse s C D m') :
    A = C ∧ B = D ∧ m = m' := by
  have eq : node "context" [A,B,m] = node "context" [C,D,m'] := by simpa [nonceUse] using h
  simpa using (node_inj eq).2

def publicInfo [Bytes.WellFormed.Def] [Bytes.label.Def] (v : Bytes) (tr : ProofTrace) :=
  v.WellFormed tr ∧ (v.label tr).CanFlow Label.pub tr.erase

def info [Bytes.WellFormed.Def] [Bytes.label.Def] [Bytes.usage.Def] (v : Bytes) (L : Label) (u : Usage) (tr : ProofTrace) :=
  v.WellFormed tr ∧ v.label tr = L ∧ v.HasUsage u tr

private abbrev nonceInfo [Bytes.WellFormed.Def] [Bytes.label.Def] [Bytes.usage.Def] (s : Bool) (A B m n : Bytes) (tr : ProofTrace) :=
  info n (owner (party s A B)) (nonceUse s A B m) tr ∨ (publicInfo n tr ∧ (owner (party s A B)).IsCorrupt tr.erase)

instance authPreds : AppPreds where
  encPred _ _ _ := False
  encPredK _ u msg tr :=
    (∃ s A B m n, msg = ⟪pub (askTag s),n,m,A,B⟫ ∧ u = longUse (party s A B) ∧
      info n (owner (party s A B)) (nonceUse s A B m) tr ∧ observed (running s A B m n) tr.erase) ∨
    (∃ s A B m n k other, msg = ⟪pub (replyTag s),n,k⟫ ∧ u = longUse (party s A B) ∧
      nonceInfo s A B m n tr ∧ info k (owners A B) (keyUse A B m (if s then other else n)) tr ∧
      observed (Action.Running_S A B ⟪m,k⟫) tr.erase)
  signPred _ _ _ := False
  hashPred _ _ := False
  commit _ := False

instance authPredsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intros; assumption
  signPred_later := by intros; assumption
  hashPred_later := by intros; assumption
  encPredK_later := .inr (by
    intro _ _ _ key u msg tr tr' _ _ le h
    have e := Trace.erase.mono _ _ le
    have pubinfo {v} (h : publicInfo v tr) : publicInfo v tr' :=
      ⟨Bytes.WellFormed.mono _ _ _ le h.1,by rw [← Bytes.label.mono v tr tr' le h.1]; exact Label.CanFlow.mono _ _ _ _ e h.2⟩
    have lift {v L u} (h : info v L u tr) : info v L u tr' :=
      ⟨Bytes.WellFormed.mono _ _ _ le h.1,by rw [← Bytes.label.mono v tr tr' le h.1]; exact h.2.1,
        Bytes.HasUsage.mono _ _ _ _ h.1 le h.2.2⟩
    rcases h with ⟨s,a,b,m,n,eq,use,hn,run⟩ | ⟨s,a,b,m,n,k,v,eq,use,hn,hk,run⟩
    · exact .inl ⟨s,a,b,m,n,eq,use,lift hn,observed_later e run⟩
    · exact .inr ⟨s,a,b,m,n,k,v,eq,use,hn.imp lift (fun ⟨p,c⟩ => ⟨pubinfo p,(owner _).isCorrupt_mono _ _ e c⟩),
        lift hk,observed_later e run⟩)

#tamarin_proof_bytes

abbrev tagged (v : Bytes) (L : Label) (u : Usage) (tr : ProofTrace) := v.Invariant tr ∧ v.label tr = L ∧ v.HasUsage u tr
private abbrev long (A k : Bytes) := tagged k (owner A) (longUse A)
abbrev nonce (s : Bool) (A B m n : Bytes) := tagged n (owner (party s A B)) (nonceUse s A B m)
abbrev session (A B m nb k : Bytes) := tagged k (owners A B) (keyUse A B m nb)

def candidate (s : Bool) (A B m n : Bytes) (tr : ProofTrace) :=
  nonce s A B m n tr ∨ (n.Publishable tr ∧ (owner (party s A B)).IsCorrupt tr.erase)

private theorem candidate_later {s A B m n} {tr tr' : ProofTrace} (le : tr ≤ tr') (h : candidate s A B m n tr) :
    candidate s A B m n tr' := h.imp (lift3 le) (fun ⟨p,c⟩ => ⟨Bytes.Publishable.mono_fast _ _ _ le p,
      (owner _).isCorrupt_mono _ _ (Trace.erase.mono _ _ le) c⟩)

instance authFacts : FactInv Fact where
  inv f tr := match f with
    | .LongtermKey k A => long A k tr
    | .StateA A B m n _ => nonce true A B m n tr
    | .StateB A B m n _ => nonce false A B m n tr
  inv_later := by intro f tr tr' le h; cases f <;> exact lift3 le h

abbrev agreement (a : Action) (A B : Bytes) (tr : ExecTrace) := observed a tr ∨ (owners A B).IsCorrupt tr
abbrev safeKey (A B k : Bytes) (tr : ProofTrace) := (k.Invariant tr ∧ k.label tr = owners A B) ∨ (owners A B).IsCorrupt tr.erase

instance authActions : ActInv Action where
  inv a _ tr := match a with
    | .Secret A B k => safeKey A B k tr
    | .Commit_S_A A B t => agreement (Action.Running_A A B t) A B tr.erase
    | .Commit_S_B A B t => agreement (Action.Running_B A B t) A B tr.erase
    | .Commit_A A B t | .Commit_B A B t => agreement (Action.Running_S A B t) A B tr.erase
    | _ => True

#tamarin_proof_invariant

private theorem esenc (xs : List Bytes) : app sig "senc" xs = node "senc" xs := app_free sig_known rfl (by decide)

private theorem pair_inj {a b c d : Bytes} (eq : ⟪a,b⟫ = ⟪c,d⟫) : a = c ∧ b = d := by
  simpa using tuple_inj sig_known rfl (xs := [a,b]) (ys := [c,d]) rfl eq

private theorem tag_ne {a b : String} {x y : Bytes} (h : a ≠ b) : ⟪pub a,x⟫ ≠ ⟪pub b,y⟫ :=
  fun eq => h (pub_eq_pub.1 (pair_inj eq).1)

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

private theorem side_corrupt {s A B tr} (h : (owner (party s A B)).IsCorrupt tr) : (owners A B).IsCorrupt tr := by
  cases s
  · exact .inr h
  · exact .inl h

private theorem make_request {s A B m n lk} {tr : ProofTrace} (key : long (party s A B) lk tr) (hn : nonce s A B m n tr)
    (pm : m.Publishable tr) (pa : A.Publishable tr) (pb : B.Publishable tr) (run : observed (running s A B m n) tr.erase) :
    senc(⟪pub (askTag s),n,m,A,B⟫,lk).Publishable tr := by
  have tag := pub_publishable (askTag s) tr
  refine encrypt key (tuple_Invariant sig_known rfl (by simp) ?_) (tuple_canFlow sig_known rfl (by simp) ?_)
    (.inl ⟨s,A,B,m,n,rfl,rfl,⟨Bytes.wellFormed_of_invariant _ _ hn.1,hn.2⟩,run⟩)
  · simpa using And.intro tag.1 ⟨hn.1,pm.1,pa.1,pb.1⟩
  · have flow : (n.label tr).CanFlow (lk.label tr) tr.erase := by rw [hn.2.1,key.2.1]; exact Label.canFlow_refl _ _
    simpa using And.intro (publishable_canFlow tag _) ⟨flow,publishable_canFlow pm _,publishable_canFlow pa _,publishable_canFlow pb _⟩

private theorem read_request {s A B m n lk} {tr : ProofTrace} (key : long (party s A B) lk tr)
    (hp : senc(⟪pub (askTag s),n,m,A,B⟫,lk).Publishable tr) :
    candidate s A B m n tr ∧ agreement (running s A B m n) A B tr.erase := by
  obtain ⟨hi,pred | ⟨plain,hc⟩⟩ := decrypt key hp
  · rcases pred with ⟨t,a,b,v,w,eq,_,h,run⟩ | ⟨t,_,_,_,_,_,_,eq,_⟩
    · have hh := tuple_inj sig_known rfl (by simp) eq
      simp only [List.cons.injEq, and_true, true_and] at hh
      obtain ⟨htag,rfl,rfl,rfl,rfl⟩ := hh
      have st : s = t := by cases s <;> cases t <;> simp_all [askTag,pub_eq_pub]
      subst t
      exact ⟨.inl ⟨tuple_args_Invariant sig_known rfl hi n (by simp),h.2⟩,.inl run⟩
    · exact False.elim (tag_ne (by cases s <;> cases t <;> decide) eq)
  · exact ⟨.inr ⟨tuple_args_publishable sig_known rfl plain (by simp) n (by simp),hc⟩,.inr (side_corrupt hc)⟩

private theorem make_reply {s A B m n k other lk} {tr : ProofTrace} (longKey : long (party s A B) lk tr)
    (key : session A B m (if s then other else n) k tr) (hn : candidate s A B m n tr)
    (run : observed (Action.Running_S A B ⟪m,k⟫) tr.erase) : senc(⟪pub (replyTag s),n,k⟫,lk).Publishable tr := by
  have tag := pub_publishable (replyTag s) tr
  have ni : n.Invariant tr := hn.elim (fun h => h.1) (fun h => h.1.1)
  have wf : nonceInfo s A B m n tr := hn.imp (fun h => ⟨Bytes.wellFormed_of_invariant _ _ h.1,h.2⟩)
    (fun ⟨p,c⟩ => ⟨⟨Bytes.wellFormed_of_invariant _ _ p.1,p.2⟩,c⟩)
  refine encrypt longKey (tuple_Invariant sig_known rfl (by simp) ?_) (tuple_canFlow sig_known rfl (by simp) ?_)
    (.inr ⟨s,A,B,m,n,k,other,rfl,rfl,wf,⟨Bytes.wellFormed_of_invariant _ _ key.1,key.2⟩,run⟩)
  · simpa using And.intro tag.1 ⟨ni,key.1⟩
  · have nf : (n.label tr).CanFlow (lk.label tr) tr.erase := by
      rcases hn with h | ⟨p,_⟩
      · rw [h.2.1,longKey.2.1]; exact Label.canFlow_refl _ _
      · exact publishable_canFlow p _
    have kf : (k.label tr).CanFlow (lk.label tr) tr.erase := by
      rw [key.2.1,longKey.2.1]
      cases s
      · exact Label.join_canFlow_right _ _ _
      · exact Label.join_canFlow_left _ _ _
    simpa using And.intro (publishable_canFlow tag _) ⟨nf,kf⟩

def accepted (s : Bool) (A B m n k : Bytes) (tr : ProofTrace) :=
  (∃ other, session A B m (if s then other else n) k tr ∧ observed (Action.Running_S A B ⟪m,k⟫) tr.erase) ∨
    (k.Publishable tr ∧ (owner (party s A B)).IsCorrupt tr.erase)

theorem read_reply {s A B m n k lk} {tr : ProofTrace} (key : long (party s A B) lk tr) (hn : nonce s A B m n tr)
    (hp : senc(⟪pub (replyTag s),n,k⟫,lk).Publishable tr) : accepted s A B m n k tr := by
  have bad (hc : (owner (party s A B)).IsCorrupt tr.erase) : accepted s A B m n k tr := by
    have known : lk.Publishable tr := ⟨key.1,by rw [key.2.1]; exact fun _ le _ => (owner _).isCorrupt_mono _ _ le hc⟩
    exact .inr ⟨tuple_args_publishable sig_known rfl (dec_public hp known) (by simp) k (by simp),hc⟩
  obtain ⟨hi,pred | ⟨_,hc⟩⟩ := decrypt key hp
  · rcases pred with ⟨t,_,_,_,_,eq,_⟩ | ⟨t,a,b,v,w,k',other,eq,use,ninfo,ki,run⟩
    · exact False.elim (tag_ne (by cases s <;> cases t <;> decide) eq)
    · have hh := tuple_inj sig_known rfl (by simp) eq
      simp only [List.cons.injEq, and_true, true_and] at hh
      obtain ⟨htag,rfl,rfl⟩ := hh
      have st : s = t := by cases s <;> cases t <;> simp_all [replyTag,pub_eq_pub]
      subst t
      have sameParty := long_inj use
      rcases ninfo with auth | ⟨_,hc⟩
      · rcases hn.2.2 with localUse | flow
        · rcases auth.2.2 with serverUse | flow
          · obtain ⟨rfl,rfl,rfl⟩ := nonce_inj (localUse.symm.trans serverUse)
            exact .inl ⟨other,⟨tuple_args_Invariant sig_known rfl hi k (by simp),ki.2⟩,run⟩
          · exact bad (hn.2.1 ▸ corrupt_of_canFlow flow)
        · exact bad (hn.2.1 ▸ corrupt_of_canFlow flow)
      · exact bad (sameParty.symm ▸ hc)
  · exact bad hc

private theorem accepted_actions {s A B m n k tr} (h : accepted s A B m n k tr) :
    safeKey A B k tr ∧ agreement (Action.Running_S A B ⟪m,k⟫) A B tr.erase := by
  rcases h with ⟨other,key,run⟩ | ⟨_,hc⟩
  · exact ⟨.inl ⟨key.1,key.2.1⟩,.inl run⟩
  · exact ⟨.inr (side_corrupt hc),.inr (side_corrupt hc)⟩

/-- The initiator creates the session identifier immediately before its nonce. -/
private def preceding (v : Bytes) : Bytes :=
  match v.view? Random.BytesPart.Functor with
  | some r => freshAt (r.timestamp - 1)
  | none => pub ""

private theorem previous_atom {v w : Bytes} {i : Nat} (hv : v = freshAt i) (hw : w = freshAt (i+1)) :
    preceding w = v := by rw [hv,hw]; simp [preceding,freshAt,BytesView.view?_pack]

private theorem initiator_nonce {n A B m : Bytes} {tr : ProofTrace}
    (h : tagged n (owner A) (nonceUse true A B (preceding n)) tr) (hm : preceding n = m) : nonce true A B m n tr := hm ▸ h

private theorem a_start : RuleInvU A_1 (fun σ i => (fun _ => if i = 1 then owner σ.A else Label.pub,
    fun v => if i = 1 then nonceUse true σ.A σ.B (preceding v) else Usage.nothing)) := ⟨by
  intro σ hs fr tr wf _ fresh pos _ pre
  refine ⟨by simp [eventInv_mkInstance,A_1,ActInv.inv],?_⟩
  intro tr' le _ log
  have pm : tagged fr[0] Label.pub Usage.nothing tr := fresh 0 (by decide)
  have f := lift3 le pm
  have hm : fr[0].Publishable tr' := ⟨f.1,by rw [f.2.1]; exact Label.canFlow_refl _ _⟩
  have raw : tagged fr[1] (owner σ.A) (nonceUse true σ.A σ.B (preceding fr[1])) tr := fresh 1 (by decide)
  have nonce : nonce true σ.A σ.B fr[0] fr[1] tr' := lift3 le (initiator_nonce raw
    (previous_atom (pos 0 (by decide)).2 (pos 1 (by decide)).2))
  have key : long σ.A σ.kas tr' := lift3 le (pre (.persistent (.user (Fact.LongtermKey σ.kas σ.A))) (by simp [A_1]))
  have run : observed (Action.Running_A σ.A σ.B ⟪fr[0],fr[1]⟫) tr'.erase :=
    ⟨tr.length, actionAt_of_loggedAt log (by simp [A_1] <;> rfl)⟩
  have pa : σ.A.Publishable tr' := isPub_publishable wf.2.1 tr'
  have pb : σ.B.Publishable tr' := isPub_publishable wf.2.2 tr'
  refine ⟨?_,?_⟩
  · intro c hc
    simp only [A_1,List.mem_singleton] at hc
    subst hc
    exact nonce
  intro msg hmsg
  simp only [A_1,List.mem_singleton] at hmsg
  subst hmsg
  exact pair_pub hm (pair_pub pa (pair_pub pb (make_request (s := true) (A := σ.A) (B := σ.B) key nonce hm pa pb run)))⟩

private theorem b_start : RuleInv B_1 (fun σ _ => (fun _ => owner σ.B,nonceUse false σ.a σ.B σ.m)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  refine ⟨by simp [eventInv_mkInstance,B_1,ActInv.inv],?_⟩
  intro tr' le _ log
  have hi : ⟪σ.m,σ.a,σ.B,σ.c⟫.Publishable tr' := Bytes.Publishable.mono_fast _ tr tr' le
    (pre (.linear (.In _)) (by simp [B_1]))
  have parts := tuple_args_publishable sig_known rfl hi (by simp)
  have key := lift3 le (pre (.persistent (.user (Fact.LongtermKey σ.kbs σ.B))) (by simp [B_1]))
  have hn : nonce false σ.a σ.B σ.m fr[0] tr' := lift3 le (fresh 0 (by decide))
  have run := actionAt_of_logged log (a := Action.Running_B σ.a σ.B ⟪σ.m,fr[0]⟫) (by simp [B_1] <;> rfl)
  have out := make_request key hn (parts σ.m (by simp)) (parts σ.a (by simp)) (parts σ.B (by simp)) run
  refine ⟨?_,?_⟩
  · intro c hc
    simp only [B_1,List.mem_singleton] at hc
    subst hc
    exact hn
  intro msg hmsg
  simp only [B_1,List.mem_singleton] at hmsg
  subst hmsg
  exact pair_pub (parts σ.m (by simp)) (pair_pub (parts σ.a (by simp)) (pair_pub (parts σ.B (by simp))
    (pair_pub (parts σ.c (by simp)) out)))⟩

private theorem server : RuleInv S (fun σ _ => (fun _ => owners σ.a σ.b,keyUse σ.a σ.b σ.m σ.nb)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  have ka := pre (.persistent (.user (Fact.LongtermKey σ.kas σ.a))) (by simp [S])
  have kb := pre (.persistent (.user (Fact.LongtermKey σ.kbs σ.b))) (by simp [S])
  have hi : ⟪σ.m,σ.a,σ.b,senc(⟪pub "1",σ.na,σ.m,σ.a,σ.b⟫,σ.kas),senc(⟪pub "2",σ.nb,σ.m,σ.a,σ.b⟫,σ.kbs)⟫.Publishable tr :=
    pre (.linear (.In _)) (by simp [S])
  have parts := tuple_args_publishable sig_known rfl hi (by simp)
  obtain ⟨na,runA⟩ := read_request (s := true) (A := σ.a) (B := σ.b) (m := σ.m) (n := σ.na) ka
    (parts _ (by simp [askTag]))
  obtain ⟨nb,runB⟩ := read_request (s := false) (A := σ.a) (B := σ.b) (m := σ.m) (n := σ.nb) kb
    (parts _ (by simp [askTag]))
  have key : session σ.a σ.b σ.m σ.nb fr[0] tr := fresh 0 (by decide)
  refine ⟨?_,?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [S,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact .inl ⟨key.1,key.2.1⟩
    · trivial
    · exact runA
    · exact runB
  intro tr' le _ log
  have run := actionAt_of_logged log (a := Action.Running_S σ.a σ.b ⟪σ.m,fr[0]⟫) (by simp [S] <;> rfl)
  have left := make_reply (s := true) (other := σ.nb) (lift3 le ka) (lift3 le key) (candidate_later le na) run
  have right := make_reply (s := false) (other := σ.na) (lift3 le kb) (lift3 le key) (candidate_later le nb) run
  refine ⟨by simp [S],?_⟩
  intro msg hmsg
  simp only [S,List.mem_singleton] at hmsg
  subst hmsg
  exact pair_pub (Bytes.Publishable.mono_fast _ _ _ le (parts σ.m (by simp))) (pair_pub left right)⟩

private theorem b_finish : RuleInv B_2 (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have key := pre (.persistent (.user (Fact.LongtermKey σ.kbs σ.B))) (by simp [B_2])
  have st := pre (.linear (.user (Fact.StateB σ.a σ.B σ.m σ.nb σ.kbs))) (by simp [B_2])
  have hi : ⟪σ.m,σ.c,senc(⟪pub "4",σ.nb,σ.kab⟫,σ.kbs)⟫.Publishable tr := pre (.linear (.In _)) (by simp [B_2])
  have parts := tuple_args_publishable sig_known rfl hi (by simp)
  obtain ⟨safe,run⟩ := accepted_actions (read_reply (s := false) (A := σ.a) (B := σ.B) (m := σ.m)
    (n := σ.nb) (k := σ.kab) key st (parts _ (by simp [replyTag])))
  refine ⟨?_,?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [B_2,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact run
    · exact safe
  intro tr' le _ _
  refine ⟨by simp [B_2],?_⟩
  intro msg hmsg
  simp only [B_2,List.mem_singleton] at hmsg
  subst hmsg
  exact Bytes.Publishable.mono_fast _ _ _ le (pair_pub (parts σ.m (by simp)) (parts σ.c (by simp)))⟩

private theorem a_finish : RuleInv A_2 (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have key := pre (.persistent (.user (Fact.LongtermKey σ.kas σ.A))) (by simp [A_2])
  have st := pre (.linear (.user (Fact.StateA σ.A σ.B σ.m σ.na σ.kas))) (by simp [A_2])
  have hi : ⟪σ.m,senc(⟪pub "3",σ.na,σ.kab⟫,σ.kas)⟫.Publishable tr := pre (.linear (.In _)) (by simp [A_2])
  have parts := tuple_args_publishable sig_known rfl hi (by simp)
  obtain ⟨safe,run⟩ := accepted_actions (read_reply (s := true) (A := σ.A) (B := σ.B) (m := σ.m)
    (n := σ.na) (k := σ.kab) key st (parts _ (by simp [replyTag])))
  refine ⟨?_,fun _ _ _ _ => ⟨by simp [A_2],by simp [A_2]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [A_2,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · exact run
  · exact safe⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvU r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨_,init_ok.toF.toU⟩ | exact ⟨_,long_reveal.toF.toU⟩ | exact ⟨_,a_start⟩
                  | exact ⟨_,b_start.toF.toU⟩ | exact ⟨_,server.toF.toU⟩ | exact ⟨_,b_finish.toF.toU⟩ | exact ⟨_,a_finish.toF.toU⟩

theorem prior {trP : ProofTrace} {A B : Bytes} {i : Nat} {a : Action}
    (h : agreement a A B (trP.prefix i).erase) :
    (∃ j, ActionAt trP.erase j (.user a) ∧ j < i) ∨ (∃ j, ActionAt trP.erase j (.user (Action.Reveal A))) ∨
      (∃ j, ActionAt trP.erase j (.user (Action.Reveal B))) := by
  rw [Trace.erase_prefix] at h
  rcases h with ⟨j,hj⟩ | ⟨j,hj⟩ | ⟨j,hj⟩
  · exact .inl ⟨j,(actionAt_prefix hj).2,(actionAt_prefix hj).1⟩
  · exact .inr (.inl ⟨j,(actionAt_prefix hj).2⟩)
  · exact .inr (.inr ⟨j,(actionAt_prefix hj).2⟩)

end OtwayChecked
