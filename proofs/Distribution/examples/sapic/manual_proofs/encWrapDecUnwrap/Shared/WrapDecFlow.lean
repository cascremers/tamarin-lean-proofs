import Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.Shared.WrapDecAlgebra

namespace EncWrapDecUnwrap.Store
open Tamarin.Semantics GroundExecution IndexedBudget
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {ex : Exe}

abbrev lit (s : String) := Tag.literal s.toUTF8
def InitRow (ex : Exe) (u : Nat) (h : M) (y : Tag) :=
  ∃ x, initial ex h x u ∧ key y = role ex x

def row (ex : Exe) (u : Nat) (h : M) (y : Tag) :=
  (att y = lit "init" → InitRow ex u h y) ∧
  (att y = lit "dec" → key y = .dec) ∧
  (att y = lit "wrap" → key y = .wrap)

theorem initial_row {u h k} (a : initial ex h k u) (b : new ex k) :
    row ex u h (.pair (view ex k) (lit "init")) := by
  exact ⟨fun _ => ⟨k,a,b⟩,fun e => False.elim ((by decide +kernel : "init".toUTF8 ≠ "dec".toUTF8) (Tag.literal.inj e)),
    fun e => False.elim ((by decide +kernel : "init".toUTF8 ≠ "wrap".toUTF8) (Tag.literal.inj e))⟩

theorem dec_row {u h x} (b : x = Tag.dec) : row ex u h (.pair x (lit "dec")) :=
  ⟨fun e => False.elim ((by decide +kernel : "dec".toUTF8 ≠ "init".toUTF8) (Tag.literal.inj e)),
   fun _ => b,fun e => False.elim ((by decide +kernel : "dec".toUTF8 ≠ "wrap".toUTF8) (Tag.literal.inj e))⟩

theorem wrap_row {u h x} (b : x = Tag.wrap) : row ex u h (.pair x (lit "wrap")) :=
  ⟨fun e => False.elim ((by decide +kernel : "wrap".toUTF8 ≠ "init".toUTF8) (Tag.literal.inj e)),
   fun e => False.elim ((by decide +kernel : "wrap".toUTF8 ≠ "dec".toUTF8) (Tag.literal.inj e)),fun _ => b⟩

def setter (ex : Exe) (kind : String) (i : Nat) (l h : M) (y : Tag) :=
  ∃ a u j, holding ex kind h l a ∧ latest ex h u j ∧ a < j ∧ u < j ∧ j ≤ i ∧
    (att y = lit "init" → InitRow ex u h y)

def ready (ex : Exe) (kind : String) (i : Nat) (l h : M) (y : Tag) :=
  ∃ a u j, holding ex kind h l a ∧ latest ex h u j ∧ a < j ∧ u < j ∧ j ≤ i ∧ InitRow ex u h y

theorem advance {kind i j l h y} (s : setter ex kind i l h y) (lt : i < j)
    (test : att y = lit "init") : ready ex kind j l h y := by
  obtain ⟨a,u,r,hold,last,ar,ur,ri,get⟩ := s
  exact ⟨a,u,r,hold,last,ar,ur,by omega,get test⟩

theorem forward {kind i j l h y} (s : ready ex kind i l h y) (lt : i < j) : ready ex kind j l h y := by
  obtain ⟨a,u,r,hold,last,ar,ur,ri,get⟩ := s
  exact ⟨a,u,r,hold,last,ar,ur,by omega,get⟩

theorem assign {kind i j l h y} (s : ready ex kind i l h y) (lt : i < j)
    (out : issued ex lockOut l j) (w : V) (seen : Seen ex "Insert" [h,cls w.term] j) :
    ∃ x, assigned ex kind x ∧ key y = role ex x := by
  obtain ⟨a,u,r,hold,last,ar,ur,ri,x,ini,eq⟩ := s
  exact ⟨x,⟨h,l,a,u,r,j,w,ini,hold,last,ar,ur,by omega,out,seen⟩,eq⟩

theorem asWrap (ctx : Context ex) {y x} (set : assigned ex (state 17) x)
    (eq : y = role ex x) : y = .wrap := by
  rw [eq,role,ite_eq_right (exclusive ctx (by decide +kernel : state 17 ≠ state 28) set)]

theorem asDec {y x} (set : assigned ex (state 28) x)
    (eq : y = role ex x) : y = .dec := by rw [eq,role,ite_eq_left set]

theorem plain_of_dec {m k : Tag} (h : (encrypt m k).Public) (eq : k = .dec) : m.Public := by
  subst k; exact h

theorem wrap_of_wrap {m k : Tag} (h : (encrypt m k).Public) (eq : k = .wrap) : m = .wrap := by
  subst k; exact h

def word (σ : GSubst FV PV) (sort : σ.RespectsSorts deep.sig) (x : String) : V :=
  ⟨msg σ x,sort ⟨x,.msg⟩⟩

def nonce (σ : GSubst FV PV) (sort : σ.RespectsSorts deep.sig) (x : String) : V :=
  ⟨σ ⟨x,.fresh⟩,InDomain.built (sort ⟨x,.fresh⟩) (by intro h; contradiction)⟩

def pair (x y : V) : V := .app "pair" [x,y] rfl
def keyOf (x : V) : V := .app "key" [x] rfl
def attOf (x : V) : V := .app "att" [x] rfl

theorem testAtt (ctx : Context ex) {i} (x : V) (s : String)
    (test : Seen ex "Pred_eq" [cls (attOf x).term,cls (.pub s.toUTF8)] i) :
    att (view ex (cls x.term)) = lit s :=
  congrArg (view ex) (pred ctx (attOf x) (.pub s) test)

theorem testKey (ctx : Context ex) {i} (x y : V)
    (test : Seen ex "Pred_eq" [cls (keyOf x).term,cls y.term] i) :
    key (view ex (cls x.term)) = view ex (cls y.term) :=
  congrArg (view ex) (pred ctx (keyOf x) y test)

end EncWrapDecUnwrap.Store
