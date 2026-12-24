import Shared.Inputs.DenningSaccoProofInputs
import Distribution.Shared.SharedProofCommands
import TamarinDyLean.ProofFixture
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.SemanticsIff

#tamarin_proof_fixture
set_option tamarin.corpusLemmas false
run_cmd do
  let [_, tail] := DenningSaccoProofInputs.source.splitOn "\ntheory Denning_Sacco_SK"
    | throwError "expected the Denning–Sacco theory"
  let [body, _] := tail.splitOn "#end_spthy" | throwError "expected the end of the source theory"
  SharedProofCommands.check "Denning_Sacco_SK.lean" ("theory DenningSaccoForwarding" ++ body ++ "#end_spthy")

open DY Tamarin
open Tamarin.Notation

namespace DenningSaccoForwarding

#tamarin_proof_traces

def owner (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.Compromise A))
  isCorrupt_mono _ _ le := fun ⟨i, h⟩ => ⟨i, actionAt_later le h⟩

abbrev owners (A B : Bytes) := (owner A).join (owner B)

private abbrev payload (n t : Bytes) := ⟪n,t⟫
private abbrev body (n a t : Bytes) := ⟪pub "2",n,a,t⟫
private abbrev reply (b n t ticket : Bytes) := ⟪pub "1",b,n,t,ticket⟫

private def longUse (a : Bytes) : Usage := {type := "DenningSaccoLong", tag := "", data := some a}

private def observed (a : Action) (tr : ExecTrace) := ∃ i, ActionAt tr i (.user a)
private def matched (a b data : Bytes) (tr : ExecTrace) :=
  observed (Action.RunningA a b data) tr ∨ (owners a b).IsCorrupt tr

private theorem matched_later {a b d} {tr tr' : ExecTrace} (le : tr ≤ tr') (h : matched a b d tr) :
    matched a b d tr' :=
  h.imp (fun ⟨j,hj⟩ => ⟨j,actionAt_later le hj⟩) ((owners a b).isCorrupt_mono _ _ le)

/-- A tag-2 ticket can leave the server's envelope once the addressed initiator has
    forwarded it, or one of its two principals has been compromised. -/
private def release (msg : Bytes) (u : Usage) : Label where
  IsCorrupt tr := ∀ n a t b, msg = body n a t → u = longUse b → matched a b (payload n t) tr
  isCorrupt_mono _ _ le h := fun n a t b eq use => matched_later le (h n a t b eq use)

private def forwards [Bytes.label.Def] (a b n t ticket : Bytes) (tr : ProofTrace) :=
  ∀ e, tr.erase ≤ e → observed (Action.RunningA a b (payload n t)) e → (ticket.label tr).IsCorrupt e

instance preds : AppPreds where
  sencRelease := some release
  encPred u msg tr :=
    (∃ a b n t ticket, msg = reply b n t ticket ∧ u = longUse a ∧
      ticket.WellFormed tr ∧ forwards a b n t ticket tr) ∨ ∃ n a t, msg = body n a t
  signPred _ _ _ := False
  hashPred _ _ := False
  commit _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u msg tr tr' _ le h
    rcases h with ⟨a,b,n,t,tk,eq,use,wf,fwd⟩ | h
    · refine .inl ⟨a,b,n,t,tk,eq,use,Bytes.WellFormed.mono _ _ _ le wf,?_⟩
      intro e he run
      rw [← Bytes.label.mono tk tr tr' le wf]
      exact fwd e (Trace.le_trans _ _ _ (Trace.erase.mono _ _ le) he) run
    · exact .inr h
  signPred_later := by intros; assumption
  hashPred_later := by intros; assumption

#tamarin_proof_bytes

private abbrev long (a k : Bytes) (tr : ProofTrace) :=
  k.Invariant tr ∧ k.label tr = owner a ∧ k.HasUsage (longUse a) tr

instance facts : FactInv Fact where
  inv f tr := match f with
    | .LongtermKey k a => long a k tr
    | .ShorttermKey k _ _ => k.Publishable tr
    | _ => True
  inv_later := by
    intro f tr tr' le h
    cases f <;> first | exact lift3 le h | exact Bytes.Publishable.mono_fast _ _ _ le h | trivial

instance actions : ActInv Action where
  inv a _ tr := match a with
    | .CommitB b a data => matched a b data tr.erase
    | _ => True

#tamarin_proof_invariant

private theorem senc_eq (m k : Bytes) : senc(m,k) = node "senc" [m,k] := app_free sig_known rfl (by decide)

private theorem enc_label (m k : Bytes) (tr : ProofTrace) :
    senc(m,k).label tr = (release m (k.usage tr)).join ((m.label tr).meet (k.label tr)) := by
  rw [senc_eq,node_label,labelRule_senc_full]; rfl

private theorem enc_inv {m k : Bytes} {tr : ProofTrace} (hm : m.Invariant tr) (hk : k.Invariant tr)
    (honest : encOk tr m k ∨ (m.Publishable tr ∧ k.Publishable tr)) : senc(m,k).Invariant tr := by
  rw [senc_eq,node_Invariant]
  exact ⟨by simpa using And.intro hm hk,by rw [shape_senc_eq]; exact honest⟩

private theorem body_eq {n a t v c l : Bytes} (eq : body n a t = body v c l) : n = v ∧ a = c ∧ t = l := by
  simpa using tuple_inj sig_known rfl (xs := [pub "2",n,a,t]) (ys := [pub "2",v,c,l]) (by simp) eq

private theorem pair_inj {a b c d : Bytes} (eq : ⟪a,b⟫ = ⟪c,d⟫) : a = c ∧ b = d := by
  simpa using tuple_inj sig_known rfl (xs := [a,b]) (ys := [c,d]) rfl eq

private theorem diff_tags {b n t tk v a l : Bytes} (eq : reply b n t tk = body v a l) : False :=
  (by decide : "1" ≠ "2") (pub_eq_pub.1 (pair_inj eq).1)

private theorem release_ticket {a b n t k : Bytes} {tr : ProofTrace} (hk : long b k tr)
    (plain : (body n a t).Publishable tr) {e : ExecTrace} (le : tr.erase ≤ e) (h : matched a b (payload n t) e) :
    (senc(body n a t,k).label tr).IsCorrupt e := by
  rw [enc_label]
  rcases hk.2.2 with use | publicKey
  · left
    intro v c l peer eq other
    obtain ⟨rfl,rfl,rfl⟩ := body_eq eq
    obtain rfl : b = peer := by simpa [longUse] using use.symm.trans other
    exact h
  · exact .inr ⟨plain.2 _ le trivial,publicKey _ le trivial⟩

private theorem read_ticket {a b n t k : Bytes} {tr : ProofTrace} (hk : long b k tr)
    (ct : senc(body n a t,k).Publishable tr) : matched a b (payload n t) tr.erase := by
  have access := corrupt_of_canFlow ct.2
  rw [enc_label] at access
  rcases access with released | ⟨_,key⟩
  · rcases hk.2.2 with use | flow
    · exact released n a t b rfl use
    · exact .inr (.inr (hk.2.1 ▸ corrupt_of_canFlow flow))
  · exact .inr (.inr (hk.2.1 ▸ key))

private theorem envelope {a b n t tk k : Bytes} {tr : ProofTrace} (key : long a k tr)
    (hb : b.Publishable tr) (hn : n.Publishable tr) (ht : t.Publishable tr)
    (ti : tk.Invariant tr) (flow : (tk.label tr).CanFlow (k.label tr) tr.erase)
    (fwd : forwards a b n t tk tr) : senc(reply b n t tk,k).Publishable tr := by
  have tag := pub_publishable "1" tr
  have hi : (reply b n t tk).Invariant tr := tuple_Invariant sig_known rfl (by simp)
    (by simpa using And.intro tag.1 ⟨hb.1,hn.1,ht.1,ti⟩)
  have mf : ((reply b n t tk).label tr).CanFlow (k.label tr) tr.erase := tuple_canFlow sig_known rfl (by simp)
    (by simpa using And.intro (publishable_canFlow tag _) ⟨publishable_canFlow hb _,publishable_canFlow hn _,publishable_canFlow ht _,flow⟩)
  refine ⟨enc_inv hi key.1 ?_,?_⟩
  · rcases key.2.2 with use | publicKey
    · exact .inl ⟨mf,.inl ⟨a,b,n,t,tk,rfl,use,Bytes.wellFormed_of_invariant _ _ ti,fwd⟩⟩
    · exact .inr ⟨⟨hi,Label.canFlow_trans _ _ _ _ mf publicKey⟩,key.1,publicKey⟩
  · rw [enc_label]
    exact fun _ _ _ => .inl (fun _ _ _ _ eq _ => (diff_tags eq).elim)

private theorem read_envelope {a b n t tk k : Bytes} {tr : ProofTrace} (hk : long a k tr)
    (input : senc(reply b n t tk,k).Publishable tr) : tk.Invariant tr ∧ forwards a b n t tk tr := by
  rw [senc_eq] at input
  obtain ⟨inner,pred | ⟨plain,_⟩⟩ := senc_inv input
  · have ti := tuple_args_Invariant sig_known rfl inner tk (by simp)
    refine ⟨ti,?_⟩
    rcases hk.2.2 with use | pubKey
    · rcases pred.2 with ⟨x,y,v,l,q,eq,other,_,fwd⟩ | ⟨_,_,_,eq⟩
      · have fields := tuple_inj sig_known rfl (xs := [pub "1",b,n,t,tk]) (ys := [pub "1",y,v,l,q]) (by simp) eq
        simp only [List.cons.injEq,true_and,and_true] at fields
        obtain ⟨rfl,rfl,rfl,rfl⟩ := fields
        obtain rfl : a = x := by simpa [longUse] using use.symm.trans other
        exact fwd
      · exact (diff_tags eq).elim
    · have hp : (reply b n t tk).Publishable tr := ⟨inner,Label.canFlow_trans _ _ _ _ pred.1 pubKey⟩
      have tp := tuple_args_publishable sig_known rfl hp (by simp) tk (by simp)
      exact fun _ le _ => tp.2 _ le trivial
  · have tp := tuple_args_publishable sig_known rfl plain (by simp) tk (by simp)
    exact ⟨tp.1,fun _ le _ => tp.2 _ le trivial⟩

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
  intro tr' le _ _
  refine ⟨by simp [Reveal_Shortterm_Key], ?_⟩
  intro o ho
  simp only [Reveal_Shortterm_Key,List.mem_singleton] at ho
  subst ho
  exact Bytes.Publishable.mono_fast _ _ _ le (pre (.persistent (.user (Fact.ShorttermKey σ.kab σ.B σ.A))) (by simp [Reveal_Shortterm_Key]))⟩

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

private theorem server_ok : RuleInv S_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  refine ⟨by simp [eventInv_mkInstance, S_1], ?_⟩
  intro tr' le _ _
  have xkey := lift3 le (pre (.persistent (.user (Fact.LongtermKey σ.kas σ.x))) (by simp [S_1]))
  have ykey := lift3 le (pre (.persistent (.user (Fact.LongtermKey σ.kbs σ.y))) (by simp [S_1]))
  have hin : ⟪σ.x,σ.y⟫.Publishable tr' := Bytes.Publishable.mono_fast _ tr tr' le
    (pre (.linear (.In ⟪σ.x,σ.y⟫)) (by simp [S_1]))
  have hx := tuple_args_publishable sig_known rfl hin (by simp) σ.x (by simp)
  have hy := tuple_args_publishable sig_known rfl hin (by simp) σ.y (by simp)
  have nonce := lift3 le (fresh 0 (by decide))
  have stamp := lift3 le (fresh 1 (by decide))
  have hn : fr[0].Publishable tr' := ⟨nonce.1,by rw [nonce.2.1]; exact Label.canFlow_refl _ _⟩
  have ht : fr[1].Publishable tr' := ⟨stamp.1,by rw [stamp.2.1]; exact Label.canFlow_refl _ _⟩
  refine ⟨?_,?_⟩
  · intro c hc
    simp only [S_1,List.mem_singleton] at hc
    subst hc
    exact hn
  intro m hm
  simp only [S_1,List.mem_singleton] at hm
  subst hm
  have plain : (body fr[0] σ.x fr[1]).Publishable tr' := tuple_publishable sig_known rfl (by simp)
    (by simpa using And.intro (pub_publishable "2" tr') ⟨hn,hx,ht⟩)
  have ticket := enc_inv (k := σ.kbs) plain.1 ykey.1 (.inl ⟨publishable_canFlow plain _,.inr ⟨_,_,_,rfl⟩⟩)
  refine envelope xkey hy hn ht ticket ?_ ?_
  · intro e he corrupt
    apply release_ticket ykey plain he
    exact .inr (.inl (xkey.2.1 ▸ corrupt))
  · intro e he run
    exact release_ticket ykey plain he (.inl run)⟩

private theorem a2_ok : RuleInv A_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have hk := pre (.persistent (.user (Fact.LongtermKey σ.xkas σ.A))) (by simp [A_2])
  have hi := pre (.linear (.In senc(reply σ.B σ.xkab σ.xt σ.xmb,σ.xkas))) (by simp [A_2,reply])
  obtain ⟨ti,fwd⟩ := read_envelope hk hi
  refine ⟨by simp [eventInv_mkInstance,A_2,ActInv.inv],?_⟩
  intro tr' le _ log
  refine ⟨by simp [A_2],?_⟩
  intro m hm
  simp only [A_2,List.mem_singleton] at hm
  subst hm
  have run := actionAt_of_logged log (a := Action.RunningA σ.A σ.B (payload σ.xkab σ.xt)) (by simp [A_2,payload])
  refine ⟨Bytes.Invariant.mono_fast _ _ _ le ti,?_⟩
  rw [← Bytes.label.mono _ _ _ le (Bytes.wellFormed_of_invariant _ _ ti)]
  have released := fwd tr'.erase (Trace.erase.mono _ _ le) run
  exact fun _ later _ => (σ.xmb.label tr).isCorrupt_mono _ _ later released⟩

private theorem b1_ok : RuleInv B_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have hk := pre (.persistent (.user (Fact.LongtermKey σ.ykbs σ.B))) (by simp [B_1])
  have hi := pre (.linear (.In senc(body σ.ykab σ.yA σ.yt, σ.ykbs))) (by simp [B_1,body] <;> rfl)
  refine ⟨?_,fun _ _ _ _ => ⟨by simp [B_1],by simp [B_1]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [B_1,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · exact read_ticket hk hi
  · trivial⟩

private theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨_, init_ok⟩ | exact ⟨_, long_reveal⟩ | exact ⟨_, short_reveal⟩
                  | exact ⟨_, a1_ok⟩ | exact ⟨_, server_ok⟩ | exact ⟨_, a2_ok⟩ | exact ⟨_, b1_ok⟩

private theorem agreement : (noninjectiveagreement_B) := by
  intro tr hr _ _ A B data i hi
  obtain ⟨trP,rfl,hinv⟩ := reachable_invariant' rules rules_ok tr hr
  obtain ⟨ri,logged,mem⟩ := hi
  have matchB := Trace.eventInv_of_eventLoggedAt ri i trP hinv logged _ mem
  change matched A B data (trP.prefix i).erase at matchB
  rw [Trace.erase_prefix] at matchB
  rcases matchB with ⟨j,hj⟩ | ⟨j,hj⟩ | ⟨j,hj⟩
  · exact .inl ⟨j,(actionAt_prefix hj).2,(actionAt_prefix hj).1⟩
  · exact .inr (.inl ⟨j,(actionAt_prefix hj).2⟩)
  · exact .inr (.inr ⟨j,(actionAt_prefix hj).2⟩)

#tamarin_semantics_iff

theorem responder_agreement :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep noninjectiveagreement_B.deep :=
  noninjectiveagreement_B.semantics_iff.2 agreement

end DenningSaccoForwarding
