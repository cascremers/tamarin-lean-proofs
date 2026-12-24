import Distribution.examples.features.auto_sources.spore.SpliceAS_3.Theory
import Shared.Lemmas.SpliceASResponderShared
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace SpliceAS_3.NonceSecurity

run_cmd SpliceASResponderShared.reuse "#tamarin_proof_traces" "private abbrev boxBody"

private abbrev boxBody (c n : Bytes) := ⟪pub "4",c,n⟫
private abbrev signedBody (_c t l box : Bytes) := ⟪pub "3",t,l,box⟫
private abbrev replyBody (_s n : Bytes) := ⟪pub "5",app sig "inc" [n]⟫

run_cmd SpliceASResponderShared.reuse "def longUse" "instance preds : AppPreds"

abbrev owners (c s : Bytes) := ((owner c).join (owner s)).join (owner authority)

def challengeUse (c s : Bytes) : Usage := { type := "SpliceChallenge", tag := "", data := some (node "context" [c,s]) }

private theorem challenge_inj {a b c d : Bytes} (h : challengeUse a b = challengeUse c d) : a = c ∧ b = d := by
  have eq : node "context" [a,b] = node "context" [c,d] := by simpa [challengeUse] using h
  simpa using (node_inj eq).2

def challengeInfo [Bytes.WellFormed.Def] [Bytes.label.Def] [Bytes.usage.Def] (c s n : Bytes) (tr : ProofTrace) :=
  n.WellFormed tr ∧ n.label tr = owners c s ∧ n.HasUsage (challengeUse c s) tr

instance preds : AppPreds where
  encPred u msg tr :=
    (∃ c s n, msg = boxBody c n ∧ u = longUse s ∧ challengeInfo c s n tr) ∨
    (∃ c s n, msg = replyBody s n ∧ u = longUse c ∧ challengeInfo c s n tr ∧
      observed (Action.Running_B c s (payload n)) tr.erase)
  signPred u msg tr :=
    (∃ x n y k, msg = cert x n y pk(k) ∧ u = longUse authority ∧ keyInfo y k tr) ∨
    (∃ C S t l n p, msg = signedBody C t l (aenc(boxBody C n,p)) ∧ u = longUse C ∧ certified S p tr ∧
      observed (Action.Running_A C S (payload n)) tr.erase)
  hashPred _ _ := False
  commit _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u msg tr tr' _ le h
    have lift {c s n} (h : challengeInfo c s n tr) : challengeInfo c s n tr' :=
      ⟨Bytes.WellFormed.mono _ _ _ le h.1,by rw [← Bytes.label.mono n tr tr' le h.1]; exact h.2.1,
        Bytes.HasUsage.mono _ _ _ _ h.1 le h.2.2⟩
    rcases h with ⟨c,s,n,eq,use,hi⟩ | ⟨c,s,n,eq,use,hi,run⟩
    · exact .inl ⟨c,s,n,eq,use,lift hi⟩
    · exact .inr ⟨c,s,n,eq,use,lift hi,observed_later (Trace.erase.mono _ _ le) run⟩
  hashPred_later := by intros; assumption
  signPred_later := by
    intro _ _ _ u msg tr tr' _ le h
    have e := Trace.erase.mono _ _ le
    have lift {A k} (h : keyInfo A k tr) : keyInfo A k tr' :=
      ⟨Bytes.WellFormed.mono _ _ _ le h.1,by rw [← Bytes.label.mono k tr tr' le h.1]; exact h.2.1,
        Bytes.HasUsage.mono _ _ _ _ h.1 le h.2.2⟩
    have certLater {A p} (h : certified A p tr) : certified A p tr' :=
      h.imp (fun ⟨k,eq,hk⟩ => ⟨k,eq,lift hk⟩) ((owner authority).isCorrupt_mono _ _ e)
    rcases h with ⟨x,n,y,k,eq,use,ki⟩ | ⟨c,s,t,l,n,p,eq,use,cr,run⟩
    · exact .inl ⟨x,n,y,k,eq,use,lift ki⟩
    · exact .inr ⟨c,s,t,l,n,p,eq,use,certLater cr,observed_later e run⟩

run_cmd SpliceASResponderShared.reuse "#tamarin_proof_bytes" "instance facts"

abbrev session (c s n : Bytes) (tr : ProofTrace) := n.Invariant tr ∧ n.label tr = owners c s ∧ n.HasUsage (challengeUse c s) tr

def received (c s n : Bytes) (tr : ProofTrace) := session c s n tr ∨ n.Publishable tr

instance facts : FactInv Fact where
  inv f tr := match f with
    | .Ltk A k => long A k tr
    | .Pk A p => ∃ k, p = pk(k) ∧ long A k tr
    | .StateS c asName s _ _ _ n _ _ => asName = authority ∧ c.Publishable tr ∧ received c s n tr
    | .StateC2 c _ s _ _ n _ _ _ => session c s n tr
    | _ => True
  inv_later := by
    intro f tr tr' le h
    cases f
    all_goals first
      | exact lift3 le h
      | exact let ⟨k,eq,hk⟩ := h; ⟨k,eq,lift3 le hk⟩
      | exact ⟨h.1,Bytes.Publishable.mono_fast _ _ _ le h.2.1,h.2.2.imp (lift3 le) (Bytes.Publishable.mono_fast _ _ _ le)⟩
      | trivial

abbrev matched (a : Action) (C S : Bytes) (tr : ExecTrace) := observed a tr ∨ (owners C S).IsCorrupt tr

instance actions : ActInv Action where
  inv a acts tr := match a with
    | .Secret c s n => session c s n tr ∨ .user (Action.Commit_B c s (payload n)) ∈ acts
    | .Running_A c s t => ∃ n, t = payload n ∧ session c s n tr
    | .Commit_A c s t => matched (Action.Running_B c s t) c s tr.erase
    | _ => True

run_cmd SpliceASResponderShared.reuse "#tamarin_proof_invariant" "private theorem signed_fields"

run_cmd SpliceASResponderShared.reuse "private theorem register" "private theorem box_public"

private theorem ci {c s n tr} (h : session c s n tr) : challengeInfo c s n tr := ⟨Bytes.wellFormed_of_invariant _ _ h.1,h.2⟩

private theorem inc_eq (n : Bytes) : app sig "inc" [n] = node "inc" [n] := app_free sig_known rfl (by decide)

private theorem inc_label (n : Bytes) (tr : ProofTrace) : (app sig "inc" [n]).label tr = (n.label tr).meet Label.pub := by
  rw [inc_eq,node_label,labelRule_transp (by rfl) (by decide)]; rfl

private theorem inc_inv {n tr} (h : Bytes.Invariant n tr) : (app sig "inc" [n]).Invariant tr := by
  rw [inc_eq]
  exact node_Invariant_other (by rw [shape_of_not_reserved (by decide)]; rfl) (by simpa using h)

private theorem protected_enc {A k msg tr} (hk : long A k tr) (hm : msg.Invariant tr)
    (flow : (msg.label tr).CanFlow (k.label tr) tr.erase) (pred : AppPreds.encPred (longUse A) msg tr) :
    aenc(msg,pk(k)).Publishable tr := by
  rw [aenc_eq,pk_eq]
  refine aenc_publishable hm hk.1 (Bytes.wellFormed_of_invariant _ _ hk.1) ?_
  rcases hk.2.2 with use | publicKey
  · exact .inl ⟨flow,use ▸ pred⟩
  · exact .inr ⟨hm, Label.canFlow_trans _ _ _ _ flow publicKey⟩

private theorem opened {A k msg tr} (hk : long A k tr) (p : aenc(msg,pk(k)).Publishable tr) :
    msg.Invariant tr ∧ (AppPreds.encPred (longUse A) msg tr ∨ msg.Publishable tr) := by
  rw [aenc_eq,pk_eq] at p
  obtain ⟨hm,⟨flow,pred⟩ | plain⟩ := aenc_inv p
  · rcases hk.2.2 with use | publicKey
    · exact ⟨hm,.inl (use ▸ pred)⟩
    · exact ⟨hm,.inr ⟨hm,Label.canFlow_trans _ _ _ _ flow publicKey⟩⟩
  · exact ⟨hm,.inr plain⟩

private theorem pk_long {A k tr} (h : keyInfo A k tr) (hi : pk(k).Publishable tr) : long A k tr := by
  rw [pk_eq] at hi
  exact ⟨((node_Invariant "pk" [k] tr).1 hi.1).1 k (by simp),h.2⟩

private theorem known_after_AS {c s n tr} (key : session c s n tr) (rev : (owner authority).IsCorrupt tr.erase) :
    n.Publishable tr := ⟨key.1,by rw [key.2.1]; exact fun _ le _ => .inr ((owner authority).isCorrupt_mono _ _ le rev)⟩

private theorem send_box {c s n p tr} (key : session c s n tr) (pc : c.Publishable tr) (pp : p.Publishable tr) (certS : certified s p tr) :
    aenc(boxBody c n,p).Publishable tr := by
  rcases certS with ⟨sk,rfl,hk⟩ | asRev
  · have lk := pk_long hk pp
    have tag := pub_publishable "4" tr
    refine protected_enc lk (tuple_Invariant sig_known rfl (by simp) ?_) (tuple_canFlow sig_known rfl (by simp) ?_)
      (.inl ⟨c,s,n,rfl,rfl,ci key⟩)
    · simpa using And.intro tag.1 ⟨pc.1,key.1⟩
    · have flow : (n.label tr).CanFlow (sk.label tr) tr.erase := by
        rw [key.2.1,lk.2.1]; exact fun _ _ hc => .inl (.inr hc)
      simpa using And.intro (publishable_canFlow tag _) ⟨publishable_canFlow pc _,flow⟩
  · have body : (boxBody c n).Publishable tr := tuple_publishable sig_known rfl (by simp)
      (by simpa using And.intro (pub_publishable "4" tr) ⟨pc,known_after_AS key asRev⟩)
    exact app_publishable sig_known _ _ (by simpa using And.intro body pp)

private theorem read_box {c s n sk tr} (key : long s sk tr) (box : aenc(boxBody c n,pk(sk)).Publishable tr) :
    received c s n tr := by
  obtain ⟨hm,pred | plain⟩ := opened key box
  · rcases pred with ⟨a,b,v,eq,use,hi⟩ | ⟨_,_,_,eq,_⟩
    · obtain rfl := long_inj use
      have hh := tuple_inj sig_known rfl (xs := [pub "4",c,n]) (ys := [pub "4",a,v]) (by simp) eq
      simp only [List.cons.injEq,true_and,and_true] at hh
      obtain ⟨rfl,rfl⟩ := hh
      exact .inl ⟨tuple_args_Invariant sig_known rfl hm n (by simp),hi.2⟩
    · exact False.elim (tag_ne (by decide) eq)
  · exact .inr (tuple_args_publishable sig_known rfl plain (by simp) n (by simp))

private theorem send_public_reply {s n p tr} (pn : Bytes.Publishable n tr) (pp : Bytes.Publishable p tr) :
    aenc(replyBody s n,p).Publishable tr := by
  have inc : (app sig "inc" [n]).Publishable tr := app_publishable sig_known _ _ (by simpa using pn)
  have body : (replyBody s n).Publishable tr := pair_pub (pub_publishable "5" _) inc
  exact app_publishable sig_known _ _ (by simpa using And.intro body pp)

private theorem send_reply {c s n p tr} (h : received c s n tr) (pp : p.Publishable tr) (certC : certified c p tr)
    (run : observed (Action.Running_B c s (payload n)) tr.erase) : aenc(replyBody s n,p).Publishable tr := by
  rcases h with key | known
  · rcases certC with ⟨sk,rfl,hk⟩ | asRev
    · have lk := pk_long hk pp
      have tag := pub_publishable "5" tr
      refine protected_enc lk (tuple_Invariant sig_known rfl (by simp) ?_) (tuple_canFlow sig_known rfl (by simp) ?_)
        (.inr ⟨c,s,n,rfl,rfl,ci key,run⟩)
      · simpa using And.intro tag.1 (inc_inv key.1)
      · have flow : ((app sig "inc" [n]).label tr).CanFlow (sk.label tr) tr.erase := by
          rw [inc_label,Label.meet_canFlow,key.2.1,lk.2.1]
          exact ⟨fun _ _ hc => .inl (.inl hc),Label.pub_canFlow _ _⟩
        simpa using And.intro (publishable_canFlow tag _) flow
    · exact send_public_reply (known_after_AS key asRev) pp
  · exact send_public_reply known pp

private theorem read_reply {c s n ck tr} (key : session c s n tr) (lk : long c ck tr) (p : aenc(replyBody s n,pk(ck)).Publishable tr) :
    matched (Action.Running_B c s (payload n)) c s tr.erase := by
  obtain ⟨_,pred | plain⟩ := opened lk p
  · rcases pred with ⟨_,_,_,eq,_⟩ | ⟨a,b,v,eq,_,hi,run⟩
    · exact False.elim (tag_ne (by decide) eq)
    · have inc := (pair_inj eq).2
      rw [inc_eq,inc_eq] at inc
      have id : n = v := by simpa using (node_inj inc).2
      subst v
      rcases key.2.2 with use | flow
      · rcases hi.2.2 with other | flow
        · obtain ⟨rfl,rfl⟩ := challenge_inj (use.symm.trans other)
          exact .inl run
        · exact .inr (key.2.1 ▸ corrupt_of_canFlow flow)
      · exact .inr (key.2.1 ▸ corrupt_of_canFlow flow)
  · have pi := tuple_args_publishable sig_known rfl plain (by simp) (app sig "inc" [n]) (by simp)
    have flow := pi.2
    rw [inc_label,Label.meet_canFlow] at flow
    exact .inr (key.2.1 ▸ corrupt_of_canFlow flow.1)


private theorem sign_body_public {c t l b tr} (_pc : c.Publishable tr) (pt : t.Publishable tr) (pl : l.Publishable tr)
    (pb : b.Publishable tr) : (signedBody c t l b).Publishable tr :=
  pair_pub (pub_publishable "3" _) (pair_pub pt (pair_pub pl pb))

run_cmd SpliceASResponderShared.reuse "private theorem fresh_public" "private theorem client"


private theorem client : RuleInv C_to_S (fun σ i => (fun _ => if i = 2 then owners σ.C σ.S else Label.pub, if i = 2 then challengeUse σ.C σ.S else Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  have key : session σ.C σ.S fr[2] tr := fresh 2 (by decide)
  refine ⟨?_,?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [C_to_S,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact .inl key
    · exact ⟨_,rfl,key⟩
  intro tr' le _ log
  have hi : ⟪authority,σ.C,σ.n1,σ.S,σ.pkS,sign(cert σ.C σ.n1 σ.S σ.pkS,σ.ltkAS)⟫.Publishable tr' :=
    Bytes.Publishable.mono_fast _ tr tr' le (pre _ (List.getElem_mem (n := 0) (by simp [C_to_S])))
  have parts := tuple_args_publishable sig_known rfl hi (by simp)
  obtain ⟨k,eq,hk⟩ := pre (.persistent (.user (Fact.Pk authority pk(σ.ltkAS)))) (by simp [C_to_S,authority])
  obtain rfl := pk_inj eq
  have certS := read_cert (x := σ.C) (n := σ.n1) (y := σ.S) (p := σ.pkS) (lift3 le hk) (parts _ (by simp))
  have longC := lift3 le (pre (.persistent (.user (Fact.Ltk σ.C σ.ltkC))) (by simp [C_to_S]))
  have pt := fresh_public (lift3 le (fresh 0 (by decide)))
  have pl := fresh_public (lift3 le (fresh 1 (by decide)))
  have pc := parts σ.C (by simp)
  have box := send_box (lift3 le key) pc (parts σ.pkS (by simp)) certS
  have run := actionAt_of_logged log (a := Action.Running_A σ.C σ.S (payload fr[2])) (by simp [C_to_S,payload] <;> rfl)
  have signature := sign_ok longC (sign_body_public pc pt pl box)
    (.inr ⟨σ.C,σ.S,fr[0],fr[1],fr[2],σ.pkS,rfl,rfl,certS,run⟩)
  refine ⟨?_,?_⟩
  · intro fact h
    simp only [C_to_S,List.mem_singleton] at h
    subst h
    exact lift3 le key
  intro msg hm
  simp only [C_to_S,List.mem_singleton] at hm
  subst hm
  exact pair_pub pc (pair_pub (parts σ.S (by simp)) (pair_pub pt (pair_pub pl (pair_pub box signature))))⟩

private theorem validate : RuleInv S_to_AS (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  refine ⟨by simp [eventInv_mkInstance,S_to_AS],?_⟩
  intro tr' le _ _
  let box := aenc(boxBody σ.c σ.n2,pk(σ.ltkS))
  have hi : ⟪σ.c,σ.S,σ.t,σ.l,box,sign(signedBody σ.c σ.t σ.l box,σ.ltkC)⟫.Publishable tr' :=
    Bytes.Publishable.mono_fast _ tr tr' le (pre _ (List.getElem_mem (n := 0) (by simp [S_to_AS])))
  have parts := tuple_args_publishable sig_known rfl hi (by simp)
  have p := fresh_public (lift3 le (fresh 0 (by decide)))
  refine ⟨?_,?_⟩
  · intro c hc
    simp only [S_to_AS,List.mem_singleton] at hc
    subst hc
    have secretKey := lift3 le (pre (.persistent (.user (Fact.Ltk σ.S σ.ltkS))) (by simp [S_to_AS]))
    exact ⟨rfl,parts σ.c (by simp),read_box secretKey (parts box (by simp))⟩
  intro msg hm
  simp only [S_to_AS,List.mem_singleton] at hm
  subst hm
  exact pair_pub (pub_publishable "Req" _) (pair_pub (parts σ.S (by simp)) (pair_pub (parts σ.c (by simp)) p))⟩

private theorem finish : RuleInv S_to_C (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have state := pre (.linear (.user (Fact.StateS σ.c σ.AS σ.S σ.ltkS σ.t σ.l σ.n2 σ.ltkC σ.n3))) (by simp [S_to_C])
  have asName : σ.AS = authority := state.1
  have st := state.2
  have hi : ⟪σ.AS,σ.S,σ.n3,σ.c,pk(σ.ltkC),sign(⟪pub "Key",σ.AS,σ.S,σ.n3,σ.c,pk(σ.ltkC)⟫,σ.ltkAS)⟫.Publishable tr :=
    pre _ (List.getElem_mem (n := 0) (by simp [S_to_C]))
  rw [asName] at hi
  have parts := tuple_args_publishable sig_known rfl hi (by simp)
  have pubKey : ∃ k, pk(σ.ltkAS) = pk(k) ∧ long σ.AS k tr :=
    pre _ (List.getElem_mem (n := 2) (by simp [S_to_C]))
  rw [asName] at pubKey
  obtain ⟨k,eq,hk⟩ := pubKey
  obtain rfl := pk_inj eq
  refine ⟨?_,?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [S_to_C,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact .inr (by simp [S_to_C,payload] <;> rfl)
    · trivial
    · trivial
  intro tr' le _ log
  have cr := read_cert (x := σ.S) (n := σ.n3) (y := σ.c) (p := pk(σ.ltkC)) (lift3 le hk)
    (Bytes.Publishable.mono_fast _ _ _ le (parts _ (by simp)))
  have run := actionAt_of_logged log (a := Action.Running_B σ.c σ.S (payload σ.n2)) (by simp [S_to_C,payload] <;> rfl)
  have recv : received σ.c σ.S σ.n2 tr' := st.2.imp (lift3 le) (Bytes.Publishable.mono_fast _ _ _ le)
  have ct := send_reply recv (Bytes.Publishable.mono_fast _ _ _ le (parts (pk(σ.ltkC)) (by simp))) cr run
  refine ⟨by simp [S_to_C],?_⟩
  intro msg hm
  simp only [S_to_C,List.mem_singleton] at hm
  subst hm
  exact pair_pub (Bytes.Publishable.mono_fast _ _ _ le (parts σ.S (by simp)))
    (pair_pub (Bytes.Publishable.mono_fast _ _ _ le st.1) ct)⟩

private theorem doneC : RuleInv C_from_S (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  have key : session σ.C σ.S σ.n2 tr := pre _ (List.getElem_mem (n := 1) (by simp [C_from_S]))
  have lk : long σ.C σ.ltkC tr := pre _ (List.getElem_mem (n := 2) (by simp [C_from_S]))
  have hi : ⟪σ.S,σ.C,aenc(replyBody σ.S σ.n2,pk(σ.ltkC))⟫.Publishable tr :=
    pre _ (List.getElem_mem (n := 0) (by simp [C_from_S]))
  refine ⟨?_,fun _ _ _ _ => ⟨by simp [C_from_S],by simp [C_from_S]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [C_from_S,List.mem_singleton] at ha
  subst ha
  exact read_reply key lk (tuple_args_publishable sig_known rfl hi (by simp) _ (by simp))⟩

run_cmd SpliceASResponderShared.reuse "theorem rules_ok" "theorem confirmed"

end SpliceAS_3.NonceSecurity
