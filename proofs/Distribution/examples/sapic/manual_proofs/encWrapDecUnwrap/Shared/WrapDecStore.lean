import Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.Shared.WrapDecInvariant

namespace EncWrapDecUnwrap.Store
open Tamarin.Semantics GroundExecution IndexedBudget

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

structure Context (ex : Exe) where
  valid : Valid ex
  adm : deep.Admits ex.trace
  θ : Valuation FV PV
  sorted : θ.RespectsSorts deep.sig

variable {ex : Exe}

theorem indexed {t g} (seen : ex.trace.actionOccursAt g t) : ∃ n, t = τ n := by
  obtain ⟨k,rfl,⟨pos,_⟩,_⟩ := seen
  exact ⟨k-1,congrArg (fun n : Nat => (n : Rat)) (by omega : k = k-1+1)⟩

theorem lt {i j} : τ i < τ j ↔ i < j := by
  unfold τ
  rw [Rat.natCast_lt_natCast]
  omega

theorem pred (ctx : Context ex) {i} (x y : V)
    (test : Seen ex "Pred_eq" [cls x.term,cls y.term] i) : cls x.term = cls y.term :=
  Msg.cls_eq_iff.mpr (ctx.adm predicate_eq.deep (by simp [deep]) ctx.θ ctx.sorted
    (τ i) x.term x.built y.term y.built test)

def latest (ex : Exe) (h : M) (u j : Nat) :=
  ∀ t (v : V), Seen ex "Insert" [h,cls v.term] t → t ≤ u ∨ j < t

theorem readAt (ctx : Context ex) {j} (h v : V)
    (read : Seen ex "IsIn" [cls h.term,cls v.term] j) :
    ∃ u < j, Seen ex "Insert" [cls h.term,cls v.term] u ∧ latest ex (cls h.term) u j := by
  obtain ⟨t,⟨⟨seen,prior⟩,_⟩,last⟩ :=
    ctx.adm set_in.deep (by simp [deep]) ctx.θ ctx.sorted h.term h.built v.term v.built (τ j) read
  obtain ⟨u,rfl⟩ := indexed seen
  refine ⟨u,lt.mp prior,seen,?_⟩
  intro t w hit
  rcases last (τ t) w.term w.built hit with (before | same) | later
  · exact .inl (Nat.le_of_lt (lt.mp before))
  · exact .inl (Nat.le_of_eq (Nat.succ.inj (Rat.natCast_inj.mp same)))
  · exact .inr (lt.mp later)

def device (_ : V) : V := .pub "device"

theorem between (ctx : Context ex) (l l' x : V) {a b}
    (one : Seen ex "Lock" [cls l.term,cls x.term] a)
    (two : Seen ex "Lock" [cls l'.term,cls x.term] b) (ab : a < b) :
    ∃ j < b, Seen ex "Unlock" [cls l.term,cls x.term] j := by
  rcases ctx.adm locking.deep (by simp [deep]) ctx.θ ctx.sorted
      l.term l.built x.term x.built l'.term l'.built (τ a) (τ b) ⟨one,two⟩ with
      (⟨_,u,⟨⟨⟨⟨seen,_⟩,prior⟩,_⟩,_⟩,_⟩ | rev) | same
  · obtain ⟨j,rfl⟩ := indexed seen
    exact ⟨j,lt.mp prior,seen⟩
  · exact False.elim ((Nat.not_lt_of_ge (Nat.le_of_lt ab)) (lt.mp rev))
  · exact False.elim (Nat.ne_of_lt ab (Nat.succ.inj (Rat.natCast_inj.mp same)))

def initial (ex : Exe) (h x : M) (u : Nat) :=
  issued ex initOut x u ∧
  ∃ hu : u < ex.seq.length, ∃ v, ex.seq[u].1.actions = [⟨"Insert",false,[h,v]⟩]

def holding (ex : Exe) (kind : String) (h l : M) (a : Nat) :=
  acquired ex l a kind ∧
  ∃ ha : a < ex.seq.length, ∃ p, ex.seq[a].1.conclusions = [p] ∧ p.name = kind ∧
  ∃ (L H : V), cls L.term = l ∧ cls H.term = h ∧ Seen ex "Lock" [l,cls (device H).term] a

/-- A setter observed the initial row inside its own critical section,
    then wrote a new row under the same token. -/
def assigned (ex : Exe) (kind : String) (x : M) :=
  ∃ h l a u j i, ∃ w : V, initial ex h x u ∧ holding ex kind h l a ∧
    latest ex h u j ∧ a < j ∧ u < j ∧ j < i ∧ issued ex lockOut l i ∧
    Seen ex "Insert" [h,cls w.term] i

theorem exclusive (ctx : Context ex) {x k k'} (ne : k ≠ k')
    (left : assigned ex k x) (right : assigned ex k' x) : False := by
  obtain ⟨h,l,a,u,j,i,w,⟨init,hu,v,row⟩,⟨held,ha,p,out,name,L,H,rfl,rfl,lock⟩,last,aj,uj,ji,write,ins⟩ := left
  obtain ⟨h',l',a',u',j',i',w',⟨init',hu',v',row'⟩,⟨held',ha',p',out',name',L',H',rfl,rfl,lock'⟩,last',aj',uj',ji',write',ins'⟩ := right
  obtain rfl := issued_unique ctx.valid initLive initCheck init init'
  have hh : cls H.term = cls H'.term := (List.cons.inj (Fact.mk.inj (List.cons.inj (row.symm.trans row')).1).2.2).1
  have unit : cls (device H).term = cls (device H').term := rfl
  rw [← unit] at lock'
  rcases Nat.lt_trichotomy a a' with before | same | after
  · obtain ⟨t,lt',seen⟩ := between ctx L L' (device H) lock lock' before
    have le := unlock_after ctx.valid held write seen
    rw [hh] at ins
    have := last' i w ins
    omega
  · subst a'
    have eq := (List.cons.inj (out.symm.trans out')).1
    exact ne (name.symm.trans ((congrArg Fact.name eq).trans name'))
  · obtain ⟨t,lt',seen⟩ := between ctx L' L (device H) lock' lock after
    have le := unlock_after ctx.valid held' write' seen
    rw [← hh] at ins'
    have := last i' w' ins'
    omega

end EncWrapDecUnwrap.Store
