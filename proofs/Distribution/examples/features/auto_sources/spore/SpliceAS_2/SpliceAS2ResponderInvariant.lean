import Distribution.examples.features.auto_sources.spore.SpliceAS_2.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace SpliceAS_2.Authentication

#tamarin_proof_traces

abbrev authority := pub "AS"
abbrev payload (n : Bytes) := ⟪pub "C",pub "S",n⟫
abbrev cert (x n y p : Bytes) := ⟪pub "Key",authority,x,n,y,p⟫
private abbrev boxBody (_c n : Bytes) := ⟪pub "4",n⟫
private abbrev signedBody (c t l box : Bytes) := ⟪pub "3",c,t,l,box⟫
private abbrev replyBody (s n : Bytes) := ⟪pub "5",s,app sig "inc" [n]⟫

def longUse (p : Bytes) : Usage := { type := "SpliceSigning", tag := "", data := some p }
private theorem long_inj {a b : Bytes} (eq : longUse a = longUse b) : a = b := by simpa [longUse] using eq
def owner (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.Reveal A))
  isCorrupt_mono _ _ le := fun ⟨i, h⟩ => ⟨i, actionAt_later le h⟩

def observed (a : Action) (tr : ExecTrace) := ∃ i, ActionAt tr i (LAction.user a)

private theorem observed_later {a : Action} {tr tr' : ExecTrace} (le : tr ≤ tr') (h : observed a tr) :
    observed a tr' := let ⟨i, hi⟩ := h; ⟨i, actionAt_later le hi⟩

abbrev compromised (C S : Bytes) (tr : ExecTrace) :=
  (owner C).IsCorrupt tr ∨ (owner S).IsCorrupt tr ∨ (owner authority).IsCorrupt tr

def keyInfo [Bytes.WellFormed.Def] [Bytes.label.Def] [Bytes.usage.Def] (A k : Bytes) (tr : ProofTrace) :=
  k.WellFormed tr ∧ k.label tr = owner A ∧ k.HasUsage (longUse A) tr

def certified [Bytes.WellFormed.Def] [Bytes.label.Def] [Bytes.usage.Def] (A p : Bytes) (tr : ProofTrace) :=
  (∃ k, p = pk(k) ∧ keyInfo A k tr) ∨ (owner authority).IsCorrupt tr.erase

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred u msg tr :=
    (∃ x n y k, msg = cert x n y pk(k) ∧ u = longUse authority ∧ keyInfo y k tr) ∨
    (∃ C S t l n p, msg = signedBody C t l (aenc(boxBody C n,p)) ∧ u = longUse C ∧ certified S p tr ∧
      observed (Action.Running_A C S (payload n)) tr.erase)
  hashPred _ _ := False
  commit _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intros; assumption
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

#tamarin_proof_bytes

abbrev long (A k : Bytes) (tr : ProofTrace) := k.Invariant tr ∧ k.label tr = owner A ∧ k.HasUsage (longUse A) tr

instance facts : FactInv Fact where
  inv f tr := match f with
    | .Ltk A k => long A k tr
    | .Pk A p => ∃ k, p = pk(k) ∧ long A k tr
    | .StateS c asName _ sk t l n ck _ =>
        asName = authority ∧ c.Publishable tr ∧ n.Publishable tr ∧ sign(signedBody c t l (aenc(boxBody c n,pk(sk))),ck).Publishable tr
    | _ => True
  inv_later := by
    intro f tr tr' le h
    cases f
    all_goals first
      | exact lift3 le h
      | exact let ⟨k,eq,hk⟩ := h; ⟨k,eq,lift3 le hk⟩
      | exact ⟨h.1,Bytes.Publishable.mono_fast _ _ _ le h.2.1,Bytes.Publishable.mono_fast _ _ _ le h.2.2.1,
          Bytes.Publishable.mono_fast _ _ _ le h.2.2.2⟩
      | trivial

abbrev matched (a : Action) (C S : Bytes) (tr : ExecTrace) := observed a tr ∨ compromised C S tr

instance actions : ActInv Action where
  inv a _ tr := match a with
    | .Commit_B C S t => matched (Action.Running_A C S t) C S tr.erase
    | _ => True

#tamarin_proof_invariant

private theorem pk_eq (k : Bytes) : pk(k) = node "pk" [k] := app_free sig_known rfl (by decide)
private theorem sign_eq (m k : Bytes) : sign(m,k) = node "sign" [m,k] := app_free sig_known rfl (by decide)
private theorem aenc_eq (m k : Bytes) : aenc(m,k) = node "aenc" [m,k] := app_free sig_known rfl (by decide)

private theorem pk_inj {a b : Bytes} (eq : pk(a) = pk(b)) : a = b := by
  rw [pk_eq,pk_eq] at eq
  simpa using (node_inj eq).2

private theorem pair_inj {a b c d : Bytes} (eq : ⟪a,b⟫ = ⟪c,d⟫) : a = c ∧ b = d := by
  simpa using tuple_inj sig_known rfl (xs := [a,b]) (ys := [c,d]) rfl eq

private theorem tag_ne {a b : String} {x y : Bytes} (h : a ≠ b) : ⟪pub a,x⟫ ≠ ⟪pub b,y⟫ :=
  fun eq => h (pub_eq_pub.1 (pair_inj eq).1)

private theorem pair_pub {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    ⟪a,b⟫.Publishable tr := tuple_publishable sig_known rfl (by simp) (by simpa using And.intro ha hb)

private theorem info {A k tr} (h : long A k tr) : keyInfo A k tr := ⟨Bytes.wellFormed_of_invariant _ _ h.1,h.2⟩

private theorem sign_ok {A k msg tr} (h : long A k tr) (hm : msg.Publishable tr) (sigPred : AppPreds.signPred (longUse A) msg tr) :
    sign(msg,k).Publishable tr := by
  rw [sign_eq]
  refine sign_publishable hm.1 h.1 ?_
  rcases h.2.2 with use | flow
  · exact .inl (use ▸ sigPred)
  · exact .inr ⟨h.1,flow⟩

private theorem read_signature {A k msg tr} (h : keyInfo A k tr) (p : sign(msg,k).Publishable tr) :
    AppPreds.signPred (longUse A) msg tr ∨ (owner A).IsCorrupt tr.erase := by
  rw [sign_eq] at p
  rcases sign_inv p with pred | kp
  · rcases h.2.2 with use | flow
    · exact .inl (use ▸ pred)
    · exact .inr (h.2.1 ▸ corrupt_of_canFlow flow)
  · exact .inr (h.2.1 ▸ corrupt_of_canFlow kp.2)

private theorem read_cert {asK x n y p tr} (h : long authority asK tr)
    (hp : sign(cert x n y p,asK).Publishable tr) : certified y p tr := by
  rcases read_signature (info h) hp with pred | rev
  · rcases pred with ⟨a,b,c,k,eq,_,ki⟩ | ⟨_,_,_,_,_,_,eq,_⟩
    · have h := tuple_inj sig_known rfl (xs := [pub "Key",authority,x,n,y,p]) (ys := [pub "Key",authority,a,b,c,pk(k)]) (by simp) eq
      simp only [List.cons.injEq,and_true,true_and] at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      exact .inl ⟨k,rfl,ki⟩
    · exact False.elim (tag_ne (by decide) eq)
  · exact .inr rev

private theorem signed_fields {c t l n p t' l' n' p' : Bytes}
    (h : signedBody c t l (aenc(boxBody c n,p)) = signedBody c t' l' (aenc(boxBody c n',p'))) : n = n' ∧ p = p' := by
  have he := tuple_inj sig_known rfl (xs := [pub "3",c,t,l,aenc(boxBody c n,p)])
    (ys := [pub "3",c,t',l',aenc(boxBody c n',p')]) (by simp) h
  simp only [List.cons.injEq,and_true,true_and] at he
  have box := he.2.2
  rw [aenc_eq,aenc_eq] at box
  have hh := (node_inj box).2
  simp only [List.cons.injEq,and_true] at hh
  exact ⟨(pair_inj hh.1).2,hh.2⟩

private theorem confirm {c s t l n sk ck tr} (dest : long s sk tr) (sender : certified c pk(ck) tr)
    (sigmsg : sign(signedBody c t l (aenc(boxBody c n,pk(sk))),ck).Publishable tr) :
    matched (Action.Running_A c s (payload n)) c s tr.erase := by
  rcases sender with ⟨k,pkEq,ckInfo⟩ | asRev
  · obtain rfl := pk_inj pkEq
    rcases read_signature ckInfo sigmsg with pred | cRev
    · rcases pred with ⟨_,_,_,_,eq,_⟩ | ⟨C,S,_,_,n',p,eq,use,peer,run⟩
      · exact False.elim (tag_ne (by decide) eq)
      · obtain rfl := long_inj use
        obtain ⟨rfl,rfl⟩ := signed_fields eq
        rcases peer with ⟨k,peerEq,real⟩ | asRev
        · obtain rfl := pk_inj peerEq
          rcases dest.2.2 with ds | flow
          · rcases real.2.2 with rs | flow
            · obtain rfl := long_inj (ds.symm.trans rs)
              exact .inl run
            · exact .inr (.inr (.inl (dest.2.1 ▸ corrupt_of_canFlow flow)))
          · exact .inr (.inr (.inl (dest.2.1 ▸ corrupt_of_canFlow flow)))
        · exact .inr (.inr (.inr asRev))
    · exact .inr (.inl cRev)
  · exact .inr (.inr (.inr asRev))

private theorem register : RuleInv Register_pk (fun σ _ => (fun _ => owner σ.U,longUse σ.U)) := ⟨by
  intro σ hs fr tr _ _ fresh _ _
  refine ⟨by simp [eventInv_mkInstance,Register_pk,ActInv.inv],?_⟩
  intro tr' le _ _
  have key : long σ.U fr[0] tr' := lift3 le (fresh 0 (by decide))
  refine ⟨?_,by simp [Register_pk]⟩
  intro c hc
  simp only [Register_pk,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact key
  · exact ⟨_,rfl,key⟩⟩

private theorem get : RuleInv Get_pk (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  obtain ⟨k,eq,key⟩ := pre (.persistent (.user (Fact.Pk σ.U σ.pubkey))) (by simp [Get_pk])
  refine ⟨by simp [eventInv_mkInstance,Get_pk],?_⟩
  intro tr' le _ _
  refine ⟨by simp [Get_pk],?_⟩
  intro m hm
  simp only [Get_pk,List.mem_singleton] at hm
  subst hm
  rw [eq,pk_eq]
  exact pk_publishable (Bytes.Invariant.mono_fast _ _ _ le key.1)⟩

private theorem long_reveal : RuleInv Reveal_ltk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  refine ⟨by simp [eventInv_mkInstance, Reveal_ltk, ActInv.inv], ?_⟩
  intro tr' le _ log
  have key := lift3 le (pre (.persistent (.user (Fact.Ltk σ.U σ.ltk))) (by simp [Reveal_ltk]))
  obtain ⟨i, hi⟩ := actionAt_of_logged log (a := Action.Reveal σ.U) (by simp [Reveal_ltk])
  refine ⟨by simp [Reveal_ltk], ?_⟩
  intro o ho
  simp only [Reveal_ltk, List.mem_singleton] at ho
  subst ho
  exact ⟨key.1, by rw [key.2.1]; exact fun _ le _ => ⟨i, actionAt_later le hi⟩⟩⟩

private theorem box_public {c n p tr} (hc : c.Publishable tr) (hn : n.Publishable tr) (hp : p.Publishable tr) :
    aenc(boxBody c n,p).Publishable tr :=
  app_publishable sig_known _ _ (by simpa using And.intro (pair_pub (pub_publishable "4" _) hn) hp)

private theorem read_box {c n sk tr} (box : aenc(boxBody c n,pk(sk)).Publishable tr) : n.Publishable tr := by
  rw [aenc_eq,pk_eq] at box
  obtain ⟨_,⟨_,pred⟩ | plain⟩ := aenc_inv box
  · exact False.elim pred
  · exact tuple_args_publishable sig_known rfl plain (by simp [boxBody]) n (by simp [boxBody])

private theorem sign_body_public {c t l b tr} (pc : c.Publishable tr) (pt : t.Publishable tr) (pl : l.Publishable tr)
    (pb : b.Publishable tr) : (signedBody c t l b).Publishable tr :=
  pair_pub (pub_publishable "3" _) (pair_pub pc (pair_pub pt (pair_pub pl pb)))

private theorem reply_public {s n tr} (ps : s.Publishable tr) (pn : n.Publishable tr) : (replyBody s n).Publishable tr :=
  pair_pub (pub_publishable "5" _) (pair_pub ps (app_publishable sig_known _ _ (by simpa using pn)))

private theorem fresh_public {n : Bytes} {tr : ProofTrace} (h : n.Invariant tr ∧ n.label tr = Label.pub ∧ n.HasUsage Usage.nothing tr) :
    n.Publishable tr := ⟨h.1,by rw [h.2.1]; exact Label.canFlow_refl _ _⟩

private theorem request : RuleInv C_to_AS (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr wf _ fresh _ _
  refine ⟨by simp [eventInv_mkInstance,C_to_AS],?_⟩
  intro tr' le _ _
  refine ⟨by simp [C_to_AS,FactInv.inv],?_⟩
  intro msg hm
  simp only [C_to_AS,List.mem_singleton] at hm
  subst hm
  have pc : σ.C.Publishable tr' := isPub_publishable (by first | exact wf.1 | exact wf.2.1 | exact wf.2.2) _
  have ps : σ.S.Publishable tr' := isPub_publishable (by first | exact wf.1 | exact wf.2.1 | exact wf.2.2) _
  exact pair_pub (pub_publishable "Req" _) (pair_pub pc (pair_pub ps (fresh_public (lift3 le (fresh 0 (by decide))))))⟩

private theorem issue : RuleInv AS_send_key (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ pre
  refine ⟨by simp [eventInv_mkInstance,AS_send_key],?_⟩
  intro tr' le _ _
  have ka := lift3 le (pre (.persistent (.user (Fact.Ltk authority σ.ltkAS))) (by simp [AS_send_key,authority]))
  obtain ⟨k,eq,hk⟩ := pre (.persistent (.user (Fact.Pk σ.y pk(σ.ltkY)))) (by simp [AS_send_key])
  obtain rfl := pk_inj eq
  have key := lift3 le hk
  have pp : pk(σ.ltkY).Publishable tr' := by rw [pk_eq]; exact pk_publishable key.1
  have hi : ⟪pub "Req",σ.x,σ.y,σ.n⟫.Publishable tr' := Bytes.Publishable.mono_fast _ tr tr' le
    (pre (.linear (.In _)) (by simp [AS_send_key]))
  have part := tuple_args_publishable sig_known rfl hi (by simp)
  have tail := pair_pub (part σ.x (by simp)) (pair_pub (part σ.n (by simp)) (pair_pub (part σ.y (by simp)) pp))
  have message := pair_pub (pub_publishable "Key" _) (pair_pub (pub_publishable "AS" _) tail)
  have sigmsg := sign_ok ka message (.inl ⟨σ.x,σ.n,σ.y,σ.ltkY,rfl,rfl,info key⟩)
  refine ⟨by simp [AS_send_key],?_⟩
  intro msg hm
  simp only [AS_send_key,List.mem_singleton] at hm
  subst hm
  exact pair_pub (pub_publishable "AS" _) (pair_pub (part σ.x (by simp)) (pair_pub (part σ.n (by simp))
    (pair_pub (part σ.y (by simp)) (pair_pub pp sigmsg))))⟩

private theorem client : RuleInv C_to_S (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ fresh _ pre
  refine ⟨by simp [eventInv_mkInstance,C_to_S,ActInv.inv],?_⟩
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
  have pn := fresh_public (lift3 le (fresh 2 (by decide)))
  have pc := parts σ.C (by simp)
  have box := box_public pc pn (parts σ.pkS (by simp))
  have run := actionAt_of_logged log (a := Action.Running_A σ.C σ.S (payload fr[2])) (by simp [C_to_S,payload] <;> rfl)
  have signature := sign_ok longC (sign_body_public pc pt pl box)
    (.inr ⟨σ.C,σ.S,fr[0],fr[1],fr[2],σ.pkS,rfl,rfl,certS,run⟩)
  refine ⟨by simp [C_to_S,FactInv.inv],?_⟩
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
    exact ⟨rfl,parts σ.c (by simp),read_box (c := σ.c) (sk := σ.ltkS) (parts box (by simp)),parts (sign(signedBody σ.c σ.t σ.l box,σ.ltkC)) (by simp)⟩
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
  have cr := read_cert (x := σ.S) (n := σ.n3) (y := σ.c) (p := pk(σ.ltkC)) hk (parts _ (by simp))
  have service : long σ.S σ.ltkS tr := pre _ (List.getElem_mem (n := 3) (by simp [S_to_C]))
  have run := confirm (t := σ.t) (l := σ.l) (n := σ.n2) service cr st.2.2
  refine ⟨?_,?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [S_to_C,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl <;> first | exact run | trivial
  intro tr' le _ _
  have ps := parts σ.S (by simp)
  have ct : aenc(replyBody σ.S σ.n2,pk(σ.ltkC)).Publishable tr := app_publishable sig_known _ _
    (by simpa using And.intro (reply_public ps st.2.1) (parts (pk(σ.ltkC)) (by simp)))
  refine ⟨by simp [S_to_C],?_⟩
  intro msg hm
  simp only [S_to_C,List.mem_singleton] at hm
  subst hm
  exact Bytes.Publishable.mono_fast _ _ _ le (pair_pub ps (pair_pub st.1 ct))⟩

private theorem doneC : RuleInv C_from_S (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance,C_from_S,ActInv.inv],fun _ _ _ _ => ⟨by simp [C_from_S],by simp [C_from_S]⟩⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨_,register⟩ | exact ⟨_,get⟩ | exact ⟨_,long_reveal⟩ | exact ⟨_,request⟩
                  | exact ⟨_,issue⟩ | exact ⟨_,client⟩ | exact ⟨_,validate⟩ | exact ⟨_,finish⟩ | exact ⟨_,doneC⟩

theorem confirmed : (agreement_B) := by
  intro tr hr _ _ A B t i hi
  obtain ⟨trP,rfl,hinv⟩ := reachable_invariant' rules rules_ok tr hr
  obtain ⟨ri,logged,mem⟩ := hi
  have h := Trace.eventInv_of_eventLoggedAt ri i trP hinv logged _ mem
  change matched (Action.Running_A A B t) A B (trP.prefix i).erase at h
  rw [Trace.erase_prefix] at h
  rcases h with ⟨j,hj⟩ | ⟨j,hj⟩ | ⟨j,hj⟩ | ⟨j,hj⟩
  · exact .inl ⟨j,(actionAt_prefix hj).2,(actionAt_prefix hj).1⟩
  · exact .inr (.inl ⟨j,(actionAt_prefix hj).2⟩)
  · exact .inr (.inr (.inl ⟨j,(actionAt_prefix hj).2⟩))
  · exact .inr (.inr (.inr ⟨j,(actionAt_prefix hj).2⟩))

end SpliceAS_2.Authentication
