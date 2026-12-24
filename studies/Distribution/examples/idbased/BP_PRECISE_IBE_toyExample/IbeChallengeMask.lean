import Distribution.examples.idbased.BP_PRECISE_IBE_toyExample.IbeBilinearDegrees

namespace PreciseIBE
open Tamarin.Semantics
open BP_IBS_4.Signature.Exponent (View Coordinate zero shift pairing)
noncomputable section
open Classical
set_option maxHeartbeats 6000000

theorem shiftBase (d w : Int) : shift w (base d) = base (d+w) := by
  funext p
  refine Coordinate.ext ?_ ?_ <;> first | rfl | skip
  funext j
  apply decide_eq_decide.mpr
  omega

theorem pairingBase (a b : Int) : pairing (base a) (base b) = base (a+b) := by
  classical
  funext p; refine Coordinate.ext ?_ ?_ <;> first | rfl | skip; funext j
  apply decide_eq_decide.mpr
  simp [base,eq_comm]

theorem pairingEmpty (b : View) : pairing zero b = zero := by
  classical
  funext p; refine Coordinate.ext ?_ ?_ <;> first | rfl | skip; funext j
  apply decide_eq_false
  rintro ⟨i,k,h,_,_⟩
  contradiction

theorem shiftEmpty (n : Int) : shift n zero = zero := rfl
theorem hashView (t : C) (s : FV → Bool) (x : M) : observed t s (Q (h1 x)) = if Q x = t then base 10 else zero := by
  classical
  change (if ((keyModel t s).eval x).1 = t then _ else _) = _
  rw [original]

theorem publicApplication (t : C) (s : FV → Bool) (f : FunctionSymbolName) (xs : List M)
    (ok : ∀ x ∈ xs, Public (observed t s (Q x))) : Public (observed t s (Q (.app f xs))) := by
  change Public (keyOperation t f ((keyModel t s).evalList xs))
  apply keyPublic
  rw [EquationModel.evalList_eq_map]
  rintro _ mem
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
  exact ok v hv

def ones : Exposure.Bits := fun _ => true
def requestBits := Exposure.branch Exposure.clear (Exposure.branch Exposure.clear ones)
def replyBits := Exposure.branch ones Exposure.clear
def pad (a b : Bool) : Exposure.Bits := if a then requestBits else if b then replyBits else Exposure.clear
def combine (a b : Exposure.Bits) : Exposure.Bits := fun p => a p ^^ b p

/-- A request mask cancels exactly the challenge in the nested request tuple.
A reply mask cancels the challenge in the left field of the response. -/
structure Masks where
  request : C → Bool
  reply : C → Bool
  challenge : FV → Bool

def Masks.op (m : Masks) (f : FunctionSymbolName) (xs : List (C × Exposure.Bits)) : Exposure.Bits :=
  match f.text,xs with
  | "h2",[a] => pad (m.request a.1) (m.reply a.1)
  | "xor",[a,b] | "mult",[a,b] => combine a.2 b.2
  | "inv",[a] | "pmult",[_,a] | "exp",[a,_] => a.2
  | "pair",[a,b] => Exposure.branch a.2 b.2
  | "fst",[a] => fun p => a.2 (false::p)
  | "snd",[a] => fun p => a.2 (true::p)
  | _,_ => Exposure.clear

def Masks.model (m : Masks) : EquationModel FV PV (C × Exposure.Bits) :=
  ⟨fun n => (Q (.fresh n),fun _ => m.challenge n),fun x => (Q (.pub x),Exposure.clear),
   fun f xs => (MsgE.applySym f (xs.map Prod.fst),m.op f xs)⟩

theorem Masks.original (m : Masks) (x : M) : (m.model.eval x).1 = Q x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    change _ = Msg.cls E (.app f xs)
    rw [Msg.cls_app]
    change MsgE.applySym f ((m.model.evalList xs).map Prod.fst) = _
    rw [EquationModel.evalList_eq_map,List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

theorem Masks.sound (m : Masks) : m.model.Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [m.original,m.original]; exact Msg.cls_eq_iff.mpr (.inst he σ)
  · repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
    all_goals first | rfl | funext p; exact (Bool.xor_assoc ..).symm | funext p; exact Bool.xor_comm .. |
      funext p; exact Bool.xor_false .. | funext p; exact Bool.xor_self ..

abbrev Masks.bits (m : Masks) (q : C) := (m.model.onClass m.sound q).2
theorem Masks.hashBits (m : Masks) (x : M) : m.bits (Q (h2 x)) = pad (m.request (Q x)) (m.reply (Q x)) := by
  change pad (m.request (m.model.eval x).1) (m.reply (m.model.eval x).1) = _
  rw [m.original]

theorem Masks.publicApp (m : Masks) (f : FunctionSymbolName) (xs : List M)
    (ok : ∀ x ∈ xs, m.bits (Q x) = Exposure.clear ∧ m.request (Q x) = false ∧ m.reply (Q x) = false) :
    m.bits (Q (.app f xs)) = Exposure.clear := by
  change m.op f (m.model.evalList xs) = _
  have args : ∀ x ∈ m.model.evalList xs, x.2 = Exposure.clear ∧ m.request x.1 = false ∧ m.reply x.1 = false := by
    rw [EquationModel.evalList_eq_map]
    rintro _ hx; obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hx
    rw [m.original]; exact ok x mem
  generalize m.model.evalList xs = vs at args ⊢
  unfold Masks.op
  split
  · rename_i a _
    rw [(args a (by simp)).2.1,(args a (by simp)).2.2]; rfl
  · rename_i a b _
    rw [(args a (by simp)).1,(args b (by simp)).1]; rfl
  · rename_i a b _
    rw [(args a (by simp)).1,(args b (by simp)).1]; rfl
  · exact (args _ (by simp)).1
  · exact (args _ (by simp)).1
  · exact (args _ (by simp)).1
  · rename_i a b _
    rw [(args a (by simp)).1,(args b (by simp)).1]; exact Exposure.branch_clear
  · rename_i a _; rw [(args a (by simp)).1]; rfl
  · rename_i a _; rw [(args a (by simp)).1]; rfl
  · rfl

theorem selfMask (a : Exposure.Bits) : combine a a = Exposure.clear := funext (fun p => Bool.xor_self (a p))
end
end PreciseIBE
