import Distribution.Shared.LAK06.StateAgreementAlgebra
import TamarinDyLean.ProtocolProofs.TraceInvP

open DY Tamarin
open Tamarin.Notation

namespace LAK06_state.TagAgreement
run_cmd StateLAK06Commands.reuse .invariant "abbrev thread" "def Origin"

def Origin (body : Bytes) (tr : ExecTrace) :=
  (∃ k r n, Session k r n ∧ body = sum (sum r (freshAt n)) k) ∨
  (∃ k r v, Hashed k ∧ XGood k ∧ Born r ∧ XGood v ∧ body = replyBody k r v ∧
    ∃ j, ActionAt tr j (.user (readerRun k r v)))

/-- An authentication hash may be released after its role has produced its
multi-component input. Repeated hashing of a chain key has a singleton input. -/
def release (b : Bytes) : Label where
  IsCorrupt tr := ¬ XAtom b ∧ Origin b tr
  isCorrupt_mono _ _ le := by
    rintro ⟨sum,tag | ⟨k,r,v,key,kg,rf,vg,eq,j,run⟩⟩
    · exact ⟨sum,.inl tag⟩
    exact ⟨sum,.inr ⟨k,r,v,key,kg,rf,vg,eq,j,actionAt_later le run⟩⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  hashLabel := release

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intros; assumption
  signPred_later := by intros; assumption
  hashPred_later := by intros; assumption

#tamarin_proof_bytes

abbrev Private (k : Bytes) (tr : ProofTrace) := k.Invariant tr ∧ k.label tr = Label.secret
abbrev Chain (k : Bytes) (tr : ProofTrace) := Private k tr ∧ Hashed k ∧ XGood k

private theorem privateLater {k : Bytes} {a b : ProofTrace} (le : a ≤ b) (h : Private k a) : Private k b :=
  ⟨Bytes.Invariant.mono_fast _ _ _ le h.1,
    (Bytes.label.mono _ _ _ le (Bytes.wellFormed_of_invariant _ _ h.1)).symm.trans h.2⟩

private theorem chainLater {k : Bytes} {a b : ProofTrace} (le : a ≤ b) (h : Chain k a) : Chain k b :=
  ⟨privateLater le h.1,h.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .ReaderK _ old newKey => Chain old tr ∧ Chain newKey tr
    | .TagK _ k => Chain k tr
    | .ReaderState1 _ r => r.Publishable tr ∧ Born r
    | .TagState1 _ k v r m => Chain k tr ∧ r.Publishable tr ∧ m.Publishable tr ∧
        ∃ n, v = freshAt n ∧ m = digest k r v ∧ Session k r n
    | _ => True
  inv_later := by
    intro f a b le h
    cases f with
    | ReaderK => exact ⟨chainLater le h.1,chainLater le h.2⟩
    | TagK => exact chainLater le h
    | ReaderState1 => exact ⟨Bytes.Publishable.mono_fast _ _ _ le h.1,h.2⟩
    | TagState1 => exact ⟨chainLater le h.1,Bytes.Publishable.mono_fast _ _ _ le h.2.1,
        Bytes.Publishable.mono_fast _ _ _ le h.2.2.1,h.2.2.2⟩
    | _ => trivial

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Running msg => ∀ k r v, msg = accepted (thread k r v) → Private k tr
    | .Commit msg => ∀ t, msg = accepted t → ∃ j, ActionAt tr.erase j (.user (Action.Running (accepted t)))
    | _ => True

#tamarin_proof_invariant
#tamarin_proof_kit
run_cmd StateLAK06Commands.reuse .invariant "theorem hashNode" "private theorem noSecret"
run_cmd StateLAK06Commands.reuse .invariant "private theorem partInvariant" "theorem setup_ok"

private theorem noSecret {k : Bytes} {tr : ProofTrace} (hk : Private k tr) : ¬ k.Publishable tr := by
  intro pub
  have c := corrupt_of_canFlow pub.2
  rw [hk.2] at c
  exact Label.not_isCorrupt_secret _ c

private theorem hashInv {x : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) : (node "h" [x]).Invariant tr :=
  (node_Invariant "h" [x] tr).2 ⟨by simpa using hx,by rw [shape_hash_eq]; intro impossible; exact impossible.elim⟩

private theorem hashCorrupt {x : Bytes} {tr : ProofTrace} {later : ExecTrace} :
    ((node "h" [x]).label tr).IsCorrupt later ↔
      (x.label tr).IsCorrupt later ∨ (¬ XAtom x ∧ Origin x later) := by
  rw [node_label]
  unfold labelRule
  simp only [show ("h" ∈ destructors ∨ "h" = "pk") = False by decide, ite_false,shape_hash_eq]
  change ((False ∨ (x.label tr).IsCorrupt later) ∨ (¬ XAtom x ∧ Origin x later)) ↔ _
  simp

private theorem next {k : Bytes} {tr : ProofTrace} (hk : Private k tr) (one : XAtom k) (kg : XGood k) :
    Chain (node "h" [k]) tr := by
  refine ⟨⟨hashInv hk.1,Label.ext _ _ ?_⟩,⟨k,rfl⟩,XGood.app _ _ (by decide) (by decide) ?_⟩
  · intro l
    apply propext
    rw [hashCorrupt,hk.2]
    simp [one]
  · simpa using kg

private theorem releaseHash {b : Bytes} {tr : ProofTrace} (bi : b.Invariant tr)
    (multi : ¬ XAtom b) (auth : Origin b tr.erase) : (node "h" [b]).Publishable tr := by
  refine ⟨hashInv bi,?_⟩
  rw [←Label.isCorrupt_eq_canFlow_pub,hashCorrupt]
  exact .inr ⟨multi,auth⟩

theorem setup_ok : RuleInvF setup (fun _ _ => (fun _ => Label.secret, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr pos _ _
  refine ⟨by simp [eventInv_mkInstance,setup,ActInv.inv],fun tr' le _ _ => ⟨?_,by simp [setup]⟩⟩
  have base := lift3 le (hfr 0 (by decide))
  have raw : Born (setup.k fr) := (pos 0 (by decide)).1
  have first := next (k := setup.k fr) ⟨base.1,base.2.1⟩ (xorArgs_of_none (view_none_of_fresh bytes_disjoint raw)) (freshGood raw)
  have last := next first.1 (hashAtom first.2.1) first.2.2
  intro c hc
  simp only [setup,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · change Chain (h(setup.k fr)) tr' ∧ Chain (h(h(setup.k fr))) tr'
    simpa only [hashNode] using And.intro first last
  · change Chain (h(h(setup.k fr))) tr'
    simpa only [hashNode] using last⟩

theorem reader_ok : RuleInvF initiatereader (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr pos _ _
  refine ⟨by simp [eventInv_mkInstance,initiatereader],fun tr' le _ _ => ⟨?_,?_⟩⟩
  all_goals
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    have random := lift3 le (hfr 0 (by decide))
    have pub := pubLabel random.1 random.2.1
  · exact ⟨pub,(pos 0 (by decide)).1⟩
  · exact pub⟩

theorem tag_ok : RuleInvP tag1 (fun _ _ => (fun _ => Label.pub,fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr normal hinv hfr pos len pre stored
  have len3 : hs.length = 3 := len
  match hs,len3 with
  | [_,u,v],_ =>
    have keyHit := stored (_,u) (.tail _ (.head _))
    have inHit := stored (_,v) (.tail _ (.tail _ (.head _)))
    have oldK : Chain σ.k (tr.prefix u) := stored_inv hinv keyHit
    have oldR : σ.r0.Publishable (tr.prefix v) := stored_inv hinv inHit
    have key := chainLater (Trace.prefix_le tr u) oldK
    have input := Bytes.Publishable.mono_fast _ _ _ (Trace.prefix_le tr v) oldR
    let n := tr.length - 1
    have fresh : tag1.r1 fr = freshAt n := (pos 0 (by decide)).2
    have rg : XGood σ.r0 := good (by first | exact normal.1 | exact normal.2.1 | exact normal.2.2)
    have session : Session σ.k σ.r0 n := ⟨key.2.1,key.2.2,rg,before (position keyHit) oldK.1.1,
      before (position inHit) oldR.1⟩
    refine ⟨?_,fun tr' le _ _ => ?_⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [tag1,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl
      · intro k r v eq
        exact (rolesDistinct eq).elim
      all_goals trivial
    · have kr := chainLater le key
      have inp := Bytes.Publishable.mono_fast _ _ _ le input
      have random := lift3 le (hfr 0 (by decide))
      have hidden : σ.k ∉ xorArgs σ.r0 := fun mem => noSecret kr.1 (xorArgs_publishable inp _ mem)
      have dh : (digest σ.k σ.r0 (tag1.r1 fr)).Publishable tr' := by
        apply releaseHash (b := sum (sum σ.r0 (tag1.r1 fr)) σ.k) (sumInv (sumInv inp.1 random.1) kr.1.1)
        · rw [fresh]; exact tagBodySum session hidden
        · exact .inl ⟨σ.k,σ.r0,n,session,by rw [←fresh]⟩
      constructor
      · intro c hc
        simp only [tag1,List.mem_cons,List.not_mem_nil,or_false] at hc
        rcases hc with rfl | rfl
        · have eq : h(xor(xor(σ.r0,tag1.r1 fr),σ.k)) = digest σ.k σ.r0 (tag1.r1 fr) := by simp [hashNode,xorNode,digest]
          exact ⟨kr,inp,eq.symm ▸ dh,n,fresh,eq,session⟩
        · exact kr
      · intro o ho
        obtain rfl := List.mem_singleton.mp ho
        apply tuple_pub (by simp)
        simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
        exact ⟨pubLabel random.1 random.2.1,by simpa only [hashNode,xorNode,digest] using dh⟩⟩


private theorem loggedReader {k r v : Bytes} {acts : List (LAction Action)} {tr : ProofTrace}
    (hk : Chain k tr) : ActInv.inv (readerRun k r v) acts tr := by
  intro k' r' v' eq
  have keys := (tripleEq (tripleEq eq).2.2).1
  exact keys ▸ hk.1

private theorem readerOutput {k r v : Bytes} {tr : ProofTrace}
    (key : Chain k tr) (pub : r.Publishable tr) (fresh : Born r) (goodV : XGood v)
    (hashPub : (digest k r v).Publishable tr)
    (event : ∃ j, ActionAt tr.erase j (.user (readerRun k r v))) :
    (node "h" [replyBody k r v]).Publishable tr := by
  have ne : digest k r v ≠ k := fun eq => noSecret key.1 (eq ▸ hashPub)
  exact releaseHash (sumInv (sumInv hashPub.1 key.1.1) pub.1)
    (readerBodySum key.2.1 key.2.2 fresh goodV ne)
    (.inr ⟨k,r,v,key.2.1,key.2.2,fresh,goodV,rfl,event⟩)

theorem acceptreaderNew_ok : RuleInvF acceptreaderNew (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr normal _ _ _ _ pre
  have reader : σ.r0.Publishable tr ∧ Born σ.r0 := pre _ (.head _)
  have input : (⟪σ.r1,acceptreaderNew.x σ fr⟫).Publishable tr := pre _ (.tail _ (.head _))
  have keys : Chain σ.k0 tr ∧ Chain σ.k tr := pre _ (.tail _ (.tail _ (.head _)))
  have hp := tuple_args_publishable sig_known rfl input (by simp) (acceptreaderNew.x σ fr) (by simp)
  have hashPub : (digest σ.k σ.r0 σ.r1).Publishable tr := by
    simpa only [acceptreaderNew.x,hashNode,xorNode,digest] using hp
  have gv : XGood σ.r1 := good (by first | exact normal.1 | exact normal.2.1 | exact normal.2.2.1 | exact normal.2.2.2.1 | exact normal.2.2.2.2)
  refine ⟨?_,fun tr' le _ log => ⟨?_,?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [acceptreaderNew,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro t eq
      exact (rolesDistinct eq).elim
    · exact loggedReader keys.2
    all_goals trivial
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    have updated := chainLater le keys.2
    change Chain σ.k tr' ∧ Chain (h(σ.k)) tr'
    rw [hashNode]
    exact ⟨updated,next updated.1 (hashAtom updated.2.1) updated.2.2⟩
  · intro o ho
    obtain rfl := List.mem_singleton.mp ho
    have sent := readerOutput (chainLater le keys.2) (Bytes.Publishable.mono_fast _ _ _ le reader.1)
      reader.2 gv (Bytes.Publishable.mono_fast _ _ _ le hashPub)
      ⟨_,actionAt_of_loggedAt log (by simp [acceptreaderNew,readerRun,accepted,thread])⟩
    simpa only [acceptreaderNew,acceptreaderNew.x,hashNode,xorNode,digest,replyBody] using sent⟩

theorem acceptreaderOld_ok : RuleInvF acceptreaderOld (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr normal _ _ _ _ pre
  have reader : σ.r0.Publishable tr ∧ Born σ.r0 := pre _ (.head _)
  have input : (⟪σ.r1,acceptreaderOld.x σ fr⟫).Publishable tr := pre _ (.tail _ (.head _))
  have keys : Chain σ.k0 tr ∧ Chain σ.k tr := pre _ (.tail _ (.tail _ (.head _)))
  have hp := tuple_args_publishable sig_known rfl input (by simp) (acceptreaderOld.x σ fr) (by simp)
  have hashPub : (digest σ.k0 σ.r0 σ.r1).Publishable tr := by
    simpa only [acceptreaderOld.x,hashNode,xorNode,digest] using hp
  have gv : XGood σ.r1 := good (by first | exact normal.1 | exact normal.2.1 | exact normal.2.2.1 | exact normal.2.2.2.1 | exact normal.2.2.2.2)
  refine ⟨?_,fun tr' le _ log => ⟨?_,?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [acceptreaderOld,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · intro t eq
      exact (rolesDistinct eq).elim
    · exact loggedReader keys.1
    all_goals trivial
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨chainLater le keys.1,chainLater le keys.2⟩
  · intro o ho
    obtain rfl := List.mem_singleton.mp ho
    have sent := readerOutput (chainLater le keys.1) (Bytes.Publishable.mono_fast _ _ _ le reader.1)
      reader.2 gv (Bytes.Publishable.mono_fast _ _ _ le hashPub)
      ⟨_,actionAt_of_loggedAt log (by simp [acceptreaderOld,readerRun,accepted,thread])⟩
    simpa only [acceptreaderOld,acceptreaderOld.x,hashNode,xorNode,digest,replyBody] using sent⟩

private theorem authenticated {tr : ProofTrace} (inv : tr.Invariant) {k r : Bytes} {n : Nat}
    (key : Chain k tr) (challenge : r.Publishable tr) (session : Session k r n)
    (tagHash : (digest k r (freshAt n)).Publishable tr)
    (received : (node "h" [replyBody k r (freshAt n)]).Publishable tr) :
    ∃ j, ActionAt tr.erase j (.user (readerRun k r (freshAt n))) := by
  have hidden : k ∉ xorArgs r := fun mem => noSecret key.1 (xorArgs_publishable challenge k mem)
  rcases hashCorrupt.mp (corrupt_of_canFlow received.2) with visible | ⟨_,tag | reader⟩
  · have bodyInv := ((node_Invariant _ _ _).mp received.1).1 _ (.head _)
    have pub := (Label.isCorrupt_eq_canFlow_pub _ _).mp visible
    exact (noSecret key.1 (pub_of_count ⟨bodyInv,pub⟩ (privateBody session hidden))).elim
  · obtain ⟨q,a,m,other,eq⟩ := tag
    exact (differentTag session other eq).elim
  · obtain ⟨q,a,v,hq,qg,af,vg,eq,j,run⟩ := reader
    obtain ⟨_,_,_,fields⟩ := act_inv inv run
    have secret := privateLater (Trace.prefix_le tr j) (fields q a v rfl)
    have diff : q ≠ digest k r (freshAt n) := fun e => noSecret secret (e ▸ tagHash)
    obtain ⟨rfl,rfl,sv⟩ := matchReader session hq qg af vg hidden diff eq
    exact ⟨j,sv ▸ run⟩

theorem accepttag_ok : RuleInvF accepttag (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ inv _ _ _ pre
  have state := pre _ (.head _)
  obtain ⟨key,challenge,hashPub,n,nonce,eq,session⟩ := state
  have msg : (h(xor(xor(σ.m,σ.k),σ.r0))).Publishable tr := pre _ (.tail _ (.head _))
  change σ.m = digest σ.k σ.r0 σ.r1 at eq
  change σ.r1 = freshAt n at nonce
  change σ.m.Publishable tr at hashPub
  rw [eq,nonce] at hashPub
  simp only [hashNode,xorNode,eq,nonce] at msg
  obtain ⟨j,run⟩ := authenticated inv key challenge session hashPub msg
  refine ⟨?_,fun tr' le _ _ => ⟨?_,by simp [accepttag]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [accepttag,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · intro t e
      have same := (tripleEq e).2.2
      rw [←same,nonce]
      exact ⟨j,run⟩
    all_goals trivial
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    change Chain (h(σ.k)) tr'
    have current := chainLater le key
    rw [hashNode]
    exact next current.1 (hashAtom current.2.1) current.2.2⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L, RuleInvP r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,setup_ok.toP⟩
  · exact ⟨_,reader_ok.toP⟩
  · exact ⟨_,tag_ok⟩
  · exact ⟨_,acceptreaderNew_ok.toP⟩
  · exact ⟨_,acceptreaderOld_ok.toP⟩
  · exact ⟨_,accepttag_ok.toP⟩

end LAK06_state.TagAgreement
