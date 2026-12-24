import Distribution.examples.sapic.manual_proofs.Yubikey.Shared.YubiOwner

namespace Yubikey.Counter
open Tamarin.Semantics CausalPredecessor
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

open scoped Classical
noncomputable section

/-- Fix the key and counter at the server. A mark denotes an allocated
device key or a ciphertext carrying the selected counter under that key.
The extra path component stores the plaintext for the decryption equation. -/
structure Target where
  ex : X
  k : C
  t : C

abbrev Stream := List (Option Bool) → Bool
abbrev cipher (a k : M) : M := .app "senc" [a,k]
abbrev packet (σ : S) := pair (v σ "L_pid") (pair (v σ "nonce")
  (cipher (record (v σ "secretid") (v σ "tc") (v σ "npr")) (v σ "k")))

namespace Target
variable (d : Target)

def protectedKey (x : C) := decide (Owned d.ex x)
def marked (a k : C) : Prop :=
  k = d.k ∧ ∃ x y z : M, a = cls (record x y z) ∧ cls y = d.t

def cover (a k : C) (m : Stream) : Stream
  | none::p => m p
  | _ => decide (d.marked a k)

abbrev View := C × Stream
def project (f : FunctionSymbolName) (xs : List View) : Stream :=
  match f.text,xs with
  | "pair",[a,b] => fun | some false::p => a.2 p | some true::p => b.2 p | _ => false
  | "fst",[a] => fun p => a.2 (some false::p)
  | "snd",[a] => fun p => a.2 (some true::p)
  | "union",[a,b] => fun p => a.2 p || b.2 p
  | "senc",[a,k] => if d.protectedKey k.1 then d.cover a.1 k.1 a.2 else a.2
  | "sdec",[a,k] => if d.protectedKey k.1 then fun p => a.2 (none::p) else a.2
  | _,a::_ => a.2
  | _,_ => fun _ => false

def model : EquationModel FV PV View where
  fresh n := (cls (.fresh n),fun _ => d.protectedKey (cls (.fresh n)))
  pub p := (cls (.pub p),fun _ => false)
  app f xs := (MsgE.applySym f (xs.map Prod.fst),d.project f xs)

theorem message (x : M) : (d.model.eval x).1 = cls x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    unfold cls at *
    rw [Msg.cls_app]
    change MsgE.applySym f ((d.model.evalList xs).map Prod.fst) = _
    rw [EquationModel.evalList_eq_map,List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

theorem roundtrip (a k : C) (m : Stream) :
    (if d.protectedKey k then fun p =>
      (if d.protectedKey k then d.cover a k m else m) (none::p)
     else if d.protectedKey k then d.cover a k m else m) = m := by
  cases d.protectedKey k <;> rfl

theorem respects : d.model.Respects E := by
  intro e he σ
  refine Prod.ext ?_ ?_
  · rw [message,message]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try rfl
  · exact d.roundtrip (d.model.eval (σ 0)).1 (d.model.eval (σ 1)).1 (d.model.eval (σ 0)).2
  · funext p
    exact (Bool.or_assoc ((d.model.eval (σ 0)).2 p) ((d.model.eval (σ 1)).2 p)
      ((d.model.eval (σ 2)).2 p)).symm
  · funext p
    exact Bool.or_comm ((d.model.eval (σ 0)).2 p) ((d.model.eval (σ 1)).2 p)

def Clear (x : C) := ∀ p : List Bool, (d.model.onClass d.respects x).2 (p.map some) = false

theorem fresh {x : C} (h : ∃ n, x = cls (.fresh n) ∧ ¬ Owned d.ex (cls (.fresh n))) : d.Clear x := by
  obtain ⟨n,rfl,no⟩ := h
  exact fun _ => decide_eq_false no

theorem secret {k : M} (h : d.Clear (cls k)) : d.protectedKey (d.model.eval k).1 = false := by
  rw [message]
  apply decide_eq_false
  intro owned
  obtain ⟨n,eq,_⟩ := id owned
  rw [eq] at h owned
  exact (of_decide_eq_false (show d.protectedKey (cls (.fresh n)) = false from h [])) owned

theorem make_pair {x y : M} (hx : d.Clear (cls x)) (hy : d.Clear (cls y)) :
    d.Clear (cls (pair x y)) := by
  intro p
  cases p with
  | nil => rfl
  | cons b p => cases b <;> first | exact hx p | exact hy p

theorem join {x y : M} (hx : d.Clear (cls x)) (hy : d.Clear (cls y)) :
    d.Clear (cls (plus x y)) := by
  intro p
  exact Bool.or_eq_false_iff.mpr ⟨hx p,hy p⟩

theorem split_join {x y : M} (h : d.Clear (cls (plus x y))) : d.Clear (cls x) := by
  intro p
  have off : ((d.model.eval x).2 (p.map some) || (d.model.eval y).2 (p.map some)) = false := h p
  exact (Bool.or_eq_false_iff.mp off).1

theorem encrypt {x k : M} (h : d.Clear (cls x)) (hk : d.Clear (cls k)) :
    d.Clear (cls (cipher x k)) := by
  intro p
  let a := d.model.eval x
  let b := d.model.eval k
  change (if d.protectedKey b.1 then d.cover a.1 b.1 a.2 else a.2) (p.map some) = false
  rw [d.secret hk]
  exact h p

theorem decrypt {x k : M} (h : d.Clear (cls x)) (hk : d.Clear (cls k)) :
    d.Clear (cls (.app "sdec" [x,k])) := by
  intro p
  let a := d.model.eval x
  change (if d.protectedKey (d.model.eval k).1 then fun p => a.2 (none::p) else a.2) (p.map some) = false
  rw [d.secret hk]
  exact h p

theorem covered {a k : M} (owned : Owned d.ex (cls k)) (off : ¬ d.marked (cls a) (cls k)) :
    d.Clear (cls (cipher a k)) := by
  intro p
  let x := d.model.eval a
  change (if d.protectedKey (d.model.eval k).1 then
    d.cover (d.model.eval a).1 (d.model.eval k).1 x.2 else x.2) (p.map some) = false
  rw [message,message,show d.protectedKey (cls k) = true from decide_eq_true owned]
  cases p <;> exact decide_eq_false off

theorem detected (σ : S) (owned : Owned d.ex (key σ)) (hk : key σ = d.k) (ht : tc σ = d.t)
    (h : d.Clear (cls (packet σ))) : False := by
  let a := record (v σ "secretid") (v σ "tc") (v σ "npr")
  let k := v σ "k"
  have off := h [true,true]
  change (if d.protectedKey (d.model.eval k).1 then
    d.cover (d.model.eval a).1 (d.model.eval k).1 (d.model.eval a).2 else (d.model.eval a).2) [] = false at off
  rw [message,message,show d.protectedKey (cls k) = true from decide_eq_true owned] at off
  have no : ¬ d.marked (cls a) (cls k) := of_decide_eq_false off
  exact no ⟨hk,_,_,_,rfl,ht⟩

end Target
end

end Yubikey.Counter
