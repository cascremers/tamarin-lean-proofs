import External.imessage_pq3.model.RegisteredKeys
import External.imessage_pq3.model.RatchetKeys

namespace iMessagePQ3.ChainOwners
open Tamarin.Semantics GroundExecution SessionIndex SignatureViews RegisteredKeys
open RatchetKeys (Material V Linked)
open SessionEvents (T R Q)
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

private noncomputable abbrev sender (m : Material) := TupleTags.field (SignedPackets.path 0) (cls m.context.term)
private noncomputable abbrev receiver (m : Material) := TupleTags.field (SignedPackets.path 2) (cls m.context.term)

inductive Ordered (a b : Q) : Q → Q → Prop where
  | start (m : Material) (paired : ∃ x y : M, m.context.term = pair x y) (fromCtx : sender m = a) (toCtx : receiver m = b) :
    Ordered a b (cls (RatchetKeys.left m.seed).term) (cls (RatchetKeys.right m.seed).term)
  | advance {root} (ck : V) (prior : Ordered a b root (cls ck.term)) :
    Ordered a b root (cls (RatchetKeys.derive ck RatchetKeys.chainTag).term)

private theorem Ordered.history {a b root chain} (h : Ordered a b root chain) :
    ∃ m : Material, Linked root (cls m.dh.term) chain ∧ root = cls (RatchetKeys.left m.seed).term ∧ sender m = a ∧ receiver m = b := by
  induction h with
  | start m _ a b => exact ⟨m,.initial m,rfl,a,b⟩
  | advance ck _ ih =>
    obtain ⟨m,linked,root,fromCtx,toCtx⟩ := ih
    exact ⟨m,.advance ck linked,root,fromCtx,toCtx⟩

private theorem Ordered.sharesEndpoints {a b c d r s k k'} (x : Ordered a b r k) (y : Ordered c d s k') (eq : k = k') :
    a = c ∧ b = d := by
  obtain ⟨m,one,rfl,ha,hb⟩ := x.history
  obtain ⟨n,two,rfl,hc,hd⟩ := y.history
  have ctx := Material.sameContext (one.sameRoot two eq)
  exact ⟨ha.symm.trans ((congrArg (TupleTags.field (SignedPackets.path 0)) ctx).trans hc),
    hb.symm.trans ((congrArg (TupleTags.field (SignedPackets.path 2)) ctx).trans hd)⟩

def Bound (a b root chain : Q) := Ordered a b root chain ∨ Ordered b a root chain

theorem Bound.agree {a b c d r s k k'} (x : Bound a b r k) (y : Bound c d s k') (eq : k = k') : a = c ∨ a = d := by
  rcases x with f | f <;> rcases y with g | g
  · exact Or.inl (f.sharesEndpoints g eq).1
  · exact Or.inr (f.sharesEndpoints g eq).1
  · exact Or.inr (f.sharesEndpoints g eq).2
  · exact Or.inl (f.sharesEndpoints g eq).2

private theorem Bound.advance {a b root} (ck : V) (bound : Bound a b root (cls ck.term)) :
    Bound a b root (cls (RatchetKeys.derive ck RatchetKeys.chainTag).term) :=
  bound.elim (fun h => Or.inl (.advance ck h)) (fun h => Or.inr (.advance ck h))

private def get (f : GFact FV PV E) (i : Nat) := f.args[i]?.getD (cls SessionIndex.one)
private def state (f : GFact FV PV E) := Bound (get f 3) (get f 6) (get f 13) (get f 14)

private def contextTerm (sending : Bool) : TheoryTerm :=
  let me := Term.var ⟨"Me",.pub⟩
  let them := Term.var ⟨"Them",.pub⟩
  let mine := Term.app "pk" [.var ⟨"idKey",.fresh⟩]
  let theirs := Term.var ⟨"theirIdPk",.msg⟩
  if sending then .app "pair" [me,.app "pair" [mine,.app "pair" [them,theirs]]]
    else .app "pair" [them,.app "pair" [theirs,.app "pair" [me,mine]]]
private def inputChain {tr : Trace FV PV E} {t r σ} (fire : FiringAt T tr t r σ) : V :=
  ⟨msg σ "chainKey",fire.sorted ⟨"chainKey",.msg⟩⟩

private theorem boundAt (m : Material) (σ : GSubst FV PV) (sending : Bool)
    (shape : m.context.term = (contextTerm sending).inst σ) :
    Bound (cls (pub σ "Me")) (cls (pub σ "Them")) (cls (RatchetKeys.left m.seed).term)
      (cls (RatchetKeys.right m.seed).term) := by
  cases sending
  · apply Or.inr
    apply Ordered.start
    · exact ⟨_,_,shape⟩
    · unfold sender; rw [shape]
      exact TupleTags.field_sound (E := E) (by decide +kernel) (by decide +kernel) σ _ _ (.var ⟨"Them",.pub⟩) rfl
    · unfold receiver; rw [shape]
      exact TupleTags.field_sound (E := E) (by decide +kernel) (by decide +kernel) σ _ _ (.var ⟨"Me",.pub⟩) rfl
  · apply Or.inl
    apply Ordered.start
    · exact ⟨_,_,shape⟩
    · unfold sender; rw [shape]
      exact TupleTags.field_sound (E := E) (by decide +kernel) (by decide +kernel) σ _ _ (.var ⟨"Me",.pub⟩) rfl
    · unfold receiver; rw [shape]
      exact TupleTags.field_sound (E := E) (by decide +kernel) (by decide +kernel) σ _ _ (.var ⟨"Them",.pub⟩) rfl

private theorem prior {tr : Trace FV PV E} {t r σ} (fire : FiringAt T tr t r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (isSession : p.name = "Session") : state (p.inst E σ) := by
  suffices ready : ∃ u, u < t ∧ state (p.inst E σ) from ready.choose_spec.2
  apply fire.tracked_premise ["Session"] (fun _ f => state f) _ p mem (by simp [isSession])
  intro name hn ep he t τ current ih
  obtain rfl := List.mem_singleton.mp hn
  change ep ∈ [(R[12],R[12].conclusions[1]),(R[13],R[13].conclusions[1]),(R[14],R[14].conclusions[0]),(R[15],R[15].conclusions[0]),(R[18],R[18].conclusions[1]),(R[19],R[19].conclusions[1]),(R[20],R[20].conclusions[0]),(R[21],R[21].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bound.advance (RatchetKeys.right (RatchetKeys.material12 current).seed) (boundAt (RatchetKeys.material12 current) τ true rfl)
  · obtain ⟨_,_,h⟩ := ih R[13].premises[2] (List.getElem_mem ..) (by decide +kernel)
    exact Bound.advance (inputChain current) h
  · exact Bound.advance (RatchetKeys.right (RatchetKeys.material14 current).seed) (boundAt (RatchetKeys.material14 current) τ false rfl)
  · obtain ⟨_,_,h⟩ := ih R[15].premises[1] (List.getElem_mem ..) (by decide +kernel)
    exact Bound.advance (inputChain current) h
  · exact Bound.advance (RatchetKeys.right (RatchetKeys.material18 current).seed) (boundAt (RatchetKeys.material18 current) τ true rfl)
  · exact Bound.advance (RatchetKeys.right (RatchetKeys.material19 current).seed) (boundAt (RatchetKeys.material19 current) τ true rfl)
  · exact Bound.advance (RatchetKeys.right (RatchetKeys.material20 current).seed) (boundAt (RatchetKeys.material20 current) τ false rfl)
  · exact Bound.advance (RatchetKeys.right (RatchetKeys.material21 current).seed) (boundAt (RatchetKeys.material21 current) τ false rfl)

theorem participants {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (k : Step) (fire : Execution.Fired T ex i k.rule σ) :
    Bound (cls (pub σ "Me")) (cls (pub σ "Them")) (cls (k.root.inst σ)) (cls (k.chain.inst σ)) := by
  have f := fire.firingAt valid
  cases k with
  | send s =>
    cases s with
    | start => exact boundAt (RatchetKeys.material12 f) σ true rfl
    | symmetric => exact prior f R[13].premises[2] (List.getElem_mem ..) rfl
    | withKem => exact boundAt (RatchetKeys.material18 f) σ true rfl
    | withoutKem => exact boundAt (RatchetKeys.material19 f) σ true rfl
  | receive r =>
    cases r with
    | start => exact boundAt (RatchetKeys.material14 f) σ false rfl
    | symmetric => exact prior f R[15].premises[1] (List.getElem_mem ..) rfl
    | withoutKem => exact boundAt (RatchetKeys.material20 f) σ false rfl
    | withKem => exact boundAt (RatchetKeys.material21 f) σ false rfl


private theorem Ordered.rootEndpoints {a b c d r s k k'} (x : Ordered a b r k) (y : Ordered c d s k') (eq : r = s) :
    a = c ∧ b = d := by
  obtain ⟨m,_,rfl,ha,hb⟩ := x.history
  obtain ⟨n,_,rfl,hc,hd⟩ := y.history
  have ctx := Material.sameContext eq
  exact ⟨ha.symm.trans ((congrArg (TupleTags.field (SignedPackets.path 0)) ctx).trans hc),
    hb.symm.trans ((congrArg (TupleTags.field (SignedPackets.path 2)) ctx).trans hd)⟩

theorem Bound.rootOwner {a b c d r s k l} (x : Bound a b r k) (y : Bound c d s l) (eq : r = s) :
    a = c ∨ a = d := by
  rcases x with f | f <;> rcases y with g | g
  · exact Or.inl (f.rootEndpoints g eq).1
  · exact Or.inr (f.rootEndpoints g eq).1
  · exact Or.inr (f.rootEndpoints g eq).2
  · exact Or.inl (f.rootEndpoints g eq).2

theorem Bound.rootOfHalf {a b r k} (x : Bound a b r k) (m : Material) (eq : k = cls (RatchetKeys.right m.seed).term) :
    r = cls (RatchetKeys.left m.seed).term := by
  rcases x with f | f <;> obtain ⟨_,linked,_⟩ := f.history <;> exact linked.sameRoot (.initial m) eq


theorem sessionRoot {tr : Trace FV PV E} {t r σ} (fire : FiringAt T tr t r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (isSession : p.name = "Session") :
    ∃ m : Material, (p.inst E σ).args[13]?.getD (cls SessionIndex.one) = cls (RatchetKeys.left m.seed).term := by
  rcases prior fire p mem isSession with h | h <;> obtain ⟨m,_,root,_⟩ := h.history <;> exact ⟨m,root⟩

end iMessagePQ3.ChainOwners
