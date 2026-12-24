import Distribution.Shared.LAK06.FeatureAgreementAlgebra
import TamarinDyLean.ProtocolProofs.TraceInvP

open DY Tamarin
open Tamarin.Notation

namespace LAK06.TagAgreement

abbrev thread (k r v : Bytes) := ⟪k,r,v⟫
abbrev accepted (t : Bytes) := ⟪pub "T",pub "R",t⟫
abbrev readerRun (k r v : Bytes) := Action.Running (accepted (thread k r v))

def Origin (body : Bytes) (tr : ExecTrace) :=
  (∃ k r n, Session k r n ∧ body = sum (sum r (freshAt n)) k) ∨
  (∃ k r v, Born k ∧ Born r ∧ XGood v ∧ body = replyBody k r v ∧
    ∃ j, ActionAt tr j (.user (readerRun k r v)))

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := True
  hashPred b tr := Origin b tr.erase

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intros; assumption
  signPred_later := by intros; assumption
  hashPred_later := by
    intro _ _ _ _ a b _ le h
    rcases h with tag | ⟨k,r,v,hk,hr,hv,eq,j,run⟩
    · exact .inl tag
    exact .inr ⟨k,r,v,hk,hr,hv,eq,j,actionAt_later (Trace.erase.mono _ _ le) run⟩

#tamarin_proof_bytes

abbrev Secret (k : Bytes) (tr : ProofTrace) :=
  k.Invariant tr ∧ k.label tr = Label.secret ∧ Born k

private theorem secretLater {k : Bytes} {a b : ProofTrace} (le : a ≤ b) (h : Secret k a) : Secret k b :=
  ⟨Bytes.Invariant.mono_fast _ _ _ le h.1,
    (Bytes.label.mono _ _ _ le (Bytes.wellFormed_of_invariant _ _ h.1)).symm.trans h.2.1,h.2.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Reader k | .Tag k => Secret k tr
    | .ReaderState1 k r => Secret k tr ∧ r.Publishable tr ∧ Born r
    | .TagState1 k v r => Secret k tr ∧ r.Publishable tr ∧ ∃ n, v = freshAt n ∧ Session k r n
  inv_later := by
    intro f a b le h
    cases f with
    | Reader k | Tag k => exact secretLater le h
    | ReaderState1 k r | TagState1 k _ r =>
      exact ⟨secretLater le h.1,Bytes.Publishable.mono_fast _ _ _ le h.2.1,h.2.2⟩

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Running msg => ∀ k r v, msg = accepted (thread k r v) → r.Publishable tr
    | .Commit msg => ∀ t, msg = accepted t → ∃ j, ActionAt tr.erase j (.user (Action.Running (accepted t)))
    | _ => True

#tamarin_proof_invariant
#tamarin_proof_kit

theorem hashNode (x : Bytes) : h(x) = node "h" [x] := app_free sig_known rfl (by decide)
theorem xorNode (a b : Bytes) : xor(a,b) = sum a b := app_xor sig_xor [a,b]
theorem pubLabel {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr := ⟨hi,by rw [hl]; exact fun _ _ c => c⟩

private theorem unitArity : ∀ n, sig.hasSym "zero" n = true → n = 0 := by
  intro n h
  have hall : (sig.funs.all fun s => s.name != "zero" || s.arity == 0) = true := by decide
  obtain ⟨s,hs,eq⟩ := List.any_eq_true.mp h
  have c := List.all_eq_true.mp hall s hs
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  simp only [Bool.or_eq_true,bne_iff_ne,ne_eq,beq_iff_eq] at c
  rcases c with ne | e
  · exact (ne eq.1).elim
  · omega

theorem good {x} (normal : IsNormal sig x) : XGood x :=
  isNormal_xgood bytes_disjoint sig_multiset sig_dh sig_xor unitArity (by decide) normal

theorem sumInv {a b : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (sum a b).Invariant tr := by
  apply mkXor_Invariant
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl | rfl) <;> assumption

private theorem tripleEq {a b c d e f : Bytes} (eq : ⟪a,b,c⟫ = ⟪d,e,f⟫) :
    a = d ∧ b = e ∧ c = f := by
  simpa using tuple_inj sig_known rfl (by simp) eq

private theorem rolesDistinct {t u : Bytes} : ⟪pub "R",pub "T",t⟫ ≠ accepted u :=
  fun eq => pub_ne (by decide : "R" ≠ "T") (tripleEq eq).1

private theorem noSecret {k : Bytes} {tr : ProofTrace} (hk : Secret k tr) : ¬ k.Publishable tr := by
  intro pub
  have c := corrupt_of_canFlow pub.2
  rw [hk.2.1] at c
  exact Label.not_isCorrupt_secret _ c

private theorem partInvariant {x a : Bytes} {tr : ProofTrace} (p : Inside x a) (h : a.Invariant tr) : x.Invariant tr := by
  induction p with
  | self => exact h
  | component mem _ ih => exact ih (xorArgs_Invariant' h _ mem)
  | hashed _ ih => exact ih (((node_Invariant _ _ _).mp h).1 _ (.head _))

/-- The state handle precedes the fresh nonce, so even nested hash arguments
in the stored input predate the tag's nonce. -/
private theorem before {x : Bytes} {i : Nat} {tr : ProofTrace} (pos : i < tr.length)
    (h : x.Invariant (tr.prefix i)) : Older x (tr.length - 1) := by
  intro t mem
  have ht := freshAt_wellFormed (Bytes.wellFormed_of_invariant _ _ (partInvariant mem h))
  rw [Trace.length_prefix] at ht
  omega

private theorem position {i : Nat} {tr : ProofTrace} {f : LFact Fact}
    (hit : (tr.erase.at? i : Option (StE Fact)) = some ⟨f⟩) : i < tr.length := by
  rw [Trace.at?_eq_some_iff] at hit
  simpa using hit.1

theorem setup_ok : RuleInvF setup (fun _ _ => (fun _ => Label.secret, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr pos _ _
  refine ⟨by simp [eventInv_mkInstance,setup,ActInv.inv],fun tr' le _ _ => ⟨?_,by simp [setup]⟩⟩
  have h := lift3 le (hfr 0 (by decide))
  intro c hc
  simp only [setup,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨h.1,h.2.1,(pos 0 (by decide)).1⟩⟩

theorem reader_ok : RuleInvF initiatereader (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr pos _ pre
  have key := pre (.persistent (.user (.Reader σ.k))) (by simp [initiatereader])
  refine ⟨by simp [eventInv_mkInstance,initiatereader,ActInv.inv],fun tr' le _ _ => ⟨?_,?_⟩⟩
  all_goals
    intro x hx
    simp only [initiatereader,List.mem_singleton] at hx
    subst x
    have random := lift3 le (hfr 0 (by decide))
    have pub := pubLabel random.1 random.2.1
  · exact ⟨secretLater le key,pub,(pos 0 (by decide)).1⟩
  · exact pub⟩

theorem tag_ok : RuleInvP tag1 (fun _ _ => (fun _ => Label.pub,fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr normal hinv hfr pos len pre stored
  have len2 : hs.length = 2 := len
  match hs,len2 with
  | [u,v],_ =>
    have keyHit := stored (_,u) (.head _)
    have inHit := stored (_,v) (.tail _ (.head _))
    have oldK : Secret σ.k (tr.prefix u) := stored_inv hinv keyHit
    have oldR : σ.r0.Publishable (tr.prefix v) := stored_inv hinv inHit
    have key : Secret σ.k tr := secretLater (Trace.prefix_le _ _) oldK
    have input := Bytes.Publishable.mono_fast _ _ _ (Trace.prefix_le tr v) oldR
    let n := tr.length - 1
    have fresh : tag1.r1 fr = freshAt n := (pos 0 (by decide)).2
    have session : Session σ.k σ.r0 n :=
      ⟨key.2.2,good (by first | exact normal.1 | exact normal.2 | exact normal),before (position keyHit) oldK.1,
        before (position inHit) oldR.1⟩
    refine ⟨?_,fun tr' le _ _ => ⟨?_,?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      intro k r v eq
      exact (rolesDistinct eq).elim
    · intro c hc
      obtain rfl := List.mem_singleton.mp hc
      exact ⟨secretLater le key,Bytes.Publishable.mono_fast _ _ _ le input,n,fresh,session⟩
    · intro o ho
      obtain rfl := List.mem_singleton.mp ho
      have kr := secretLater le key
      have inp := Bytes.Publishable.mono_fast _ _ _ le input
      have random := lift3 le (hfr 0 (by decide))
      apply tuple_pub (by simp)
      simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      refine ⟨pubLabel random.1 random.2.1,?_⟩
      rw [hashNode,xorNode,xorNode]
      apply hash_publishable (sumInv (sumInv inp.1 random.1) kr.1) trivial
      exact .inl ⟨σ.k,σ.r0,n,session,by rw [←fresh]; rfl⟩⟩

theorem acceptreader_ok : RuleInvF acceptreader (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr normal _ _ _ _ pre
  have state : Secret σ.k tr ∧ σ.r0.Publishable tr ∧ Born σ.r0 :=
    pre (.linear (.user (.ReaderState1 σ.k σ.r0))) (by simp [acceptreader])
  have msg : (⟪σ.r1,h(xor(xor(σ.r0,σ.r1),σ.k))⟫).Publishable tr :=
    pre (.linear (.In _)) (by simp [acceptreader])
  refine ⟨?_,fun tr' le _ log => ⟨by simp [acceptreader],?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [acceptreader,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · intro t eq
      exact (rolesDistinct eq).elim
    · intro k r v eq
      have args := tripleEq (tripleEq eq).2.2
      exact args.2.1 ▸ state.2.1
  · intro o ho
    obtain rfl := List.mem_singleton.mp ho
    have hashPub := tuple_args_publishable sig_known rfl msg (by simp)
      (h(xor(xor(σ.r0,σ.r1),σ.k))) (by simp)
    rw [hashNode,xorNode,xorNode] at hashPub
    have di : (digest σ.k σ.r0 σ.r1).Invariant tr' := Bytes.Invariant.mono_fast _ _ _ le hashPub.1
    have key := secretLater le state.1
    have challenge := Bytes.Publishable.mono_fast _ _ _ le state.2.1
    change (h(xor(xor(h(xor(xor(σ.r0,σ.r1),σ.k)),σ.k),σ.r0))).Publishable tr'
    simp only [hashNode,xorNode]
    apply hash_publishable (sumInv (sumInv di key.1) challenge.1) trivial
    exact .inr ⟨σ.k,σ.r0,σ.r1,key.2.2,state.2.2,good (by first | exact normal.1 | exact normal.2.1 | exact normal.2.2 | exact normal),rfl,_,actionAt_of_loggedAt log (by simp [acceptreader,readerRun,accepted,thread])⟩⟩

private theorem authenticated {tr : ProofTrace} (inv : tr.Invariant) {k r : Bytes} {n : Nat}
    (key : Secret k tr) (challenge : r.Publishable tr) (session : Session k r n)
    (received : (node "h" [replyBody k r (freshAt n)]).Publishable tr) :
    ∃ j, ActionAt tr.erase j (.user (readerRun k r (freshAt n))) := by
  have hidden : k ∉ xorArgs r := fun mem => noSecret key (xorArgs_publishable challenge k mem)
  have hi := received.1
  rw [node_Invariant,shape_hash_eq] at hi
  rcases hi.2 trivial with pubInput | tag | reader
  · exact (noSecret key (pub_of_count pubInput (privateBody session hidden))).elim
  · obtain ⟨q,a,m,other,eq⟩ := tag
    exact (differentTag session other eq).elim
  · obtain ⟨q,a,v,qf,af,vg,eq,j,run⟩ := reader
    obtain ⟨_,_,_,fields⟩ := act_inv inv run
    have ap : a.Publishable tr := Bytes.Publishable.mono_fast _ _ _ (Trace.prefix_le tr j) (fields q a v rfl)
    have diff : k ≠ a := fun e => noSecret key (e ▸ ap)
    obtain ⟨rfl,rfl,sv⟩ := matchReader session qf af vg hidden diff eq
    exact ⟨j,sv ▸ run⟩

theorem accepttag_ok : RuleInvF accepttag (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ inv _ _ _ pre
  have state : Secret σ.k tr ∧ σ.r0.Publishable tr ∧ ∃ n, σ.r1 = freshAt n ∧ Session σ.k σ.r0 n :=
    pre (.linear (.user (.TagState1 σ.k σ.r1 σ.r0))) (by simp [accepttag])
  have msg : (h(xor(xor(h(xor(xor(σ.r0,σ.r1),σ.k)),σ.k),σ.r0))).Publishable tr :=
    pre (.linear (.In _)) (by simp [accepttag])
  obtain ⟨key,pub,n,nonce,session⟩ := state
  simp only [hashNode,xorNode,nonce] at msg
  obtain ⟨j,run⟩ := authenticated inv key pub session msg
  refine ⟨?_,fun _ _ _ _ => ⟨by simp [accepttag],by simp [accepttag]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [accepttag,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · intro t eq
    have same := (tripleEq eq).2.2
    rw [←same,nonce]
    exact ⟨j,run⟩
  · trivial⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L, RuleInvP r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,setup_ok.toP⟩
  · exact ⟨_,reader_ok.toP⟩
  · exact ⟨_,tag_ok⟩
  · exact ⟨_,acceptreader_ok.toP⟩
  · exact ⟨_,accepttag_ok.toP⟩

end LAK06.TagAgreement
