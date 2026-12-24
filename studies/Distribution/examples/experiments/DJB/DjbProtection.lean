import Distribution.examples.experiments.DJB.Theory
import TamarinDyLean.ProtocolProofs.ConstructorFields
import TamarinDyLean.ProtocolProofs.DHObservation
import TamarinDyLean.ProtocolProofs.AllocationSlots
import TamarinDyLean.ProtocolProofs.LinearStages

namespace DJB.Protection
open Tamarin.Semantics DHObservation ConstructorOccurrence
open Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
abbrev E := deep.sig.equations
abbrev C := MsgE FV PV E
abbrev M := Msg FV PV
abbrev Q := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev GS := GSubst FV PV
abbrev F (σ : GS) (s : String) := σ ⟨s,.fresh⟩
abbrev V (σ : GS) (s : String) := σ ⟨s,.msg⟩
abbrev P (σ : GS) (s : String) := σ ⟨s,.pub⟩
abbrev lit (x : String) : M := .pub x.toUTF8
abbrev hash (x : M) : M := .app "h" [x]
abbrev enc (x k : M) : M := .app "senc" [x,k]
abbrev tup (x y : M) : M := .app "pair" [x,y]
abbrev pow (x y : M) : M := .app "exp" [x,y]
abbrev share (s : M) := pow (lit "g") s
abbrev R := deep.protocolAndDeductionRules
abbrev Exe := Execution FV PV E
abbrev Fire (ex : Exe) := Execution.Fired deep ex
abbrev Valid (ex : Exe) := ex.Valid deep.sig R
abbrev tick (i : Nat) := ((i+1 : Nat) : Rat)
abbrev row (s : String) (xs : List C) : GFact FV PV E := ⟨s,false,xs⟩
abbrev field (i : Nat) (f : GFact FV PV E) := f.args[i]?.getD (Q (lit "missing"))

def op (f : FunctionSymbolName) (xs : List View) :=
  match f.text,xs with
  | "senc",[a,_] | "sdec",[a,_] | "h",[a] => a
  | _,_ => DHObservation.operation f xs

def algebra (sel : FV → Bool) : EquationModel FV PV View :=
  ⟨fun n => atom (sel n),fun _ => publicName,op⟩

theorem sound (sel : FV → Bool) : (algebra sel).Respects E := by
  intro e he σ
  repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
  all_goals first | rfl | apply mulAssoc | apply mulComm | apply mulZero | apply mulInv | apply powerPower | apply powerZero

abbrev view (sel : FV → Bool) := (algebra sel).onClass (sound sel)

abbrev cipher : Pattern := { name := "senc", retained := some (.arg 0), views := fun f => if f.text == "sdec" then some (.project true (.arg 0)) else none }
theorem fieldsOK (g : Guard E) : (model cipher g).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [payload,payload]; exact Msg.cls_eq_iff.mpr (.inst he σ)
  · repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
    all_goals first | rfl | exact funext (fun p => (Bool.xor_assoc ..).symm) | exact funext (fun p => Bool.xor_comm ..) |
      exact funext (fun p => Bool.xor_self ..) | exact funext (fun p => Bool.xor_false ..)

structure Policy where
  sel : FV → Bool
  allow : C → Prop

namespace Policy
variable (p : Policy)
def bad : Guard E
  | [m,k] => decide (¬ (Public (view p.sel k) ∨ p.allow m))
  | _ => false
abbrev bits (x : C) := ((model cipher p.bad).onClass (fieldsOK p.bad) x).2
def Safe (x : C) := Public (view p.sel x) ∧ p.bits x = Exposure.clear

theorem pairSafe (x y : M) : p.Safe (Q (tup x y)) ↔ p.Safe (Q x) ∧ p.Safe (Q y) := by
  change Public (pair (view p.sel (Q x)) (view p.sel (Q y))) ∧ Exposure.branch (p.bits (Q x)) (p.bits (Q y)) = Exposure.clear ↔ _
  constructor
  · rintro ⟨h,e⟩
    exact ⟨⟨fun i => h (false :: i),funext fun i => congrFun e (false :: i)⟩,
      ⟨fun i => h (true :: i),funext fun i => congrFun e (true :: i)⟩⟩
  · rintro ⟨⟨hx,ex⟩,⟨hy,ey⟩⟩
    refine ⟨pairPublic hx hy,?_⟩
    rw [ex,ey]; funext i; cases i with | nil => rfl | cons b i => cases b <;> rfl

theorem encSafe (x k : M) : p.Safe (Q (enc x k)) ↔
    p.Safe (Q x) ∧ (Public (view p.sel (Q k)) ∨ p.allow (Q x)) := by
  change Public (view p.sel (Q x)) ∧ Exposure.branch
    (fun _ => p.bad [((model cipher p.bad).eval x).1,((model cipher p.bad).eval k).1])
    (p.bits (Q x)) = Exposure.clear ↔ _
  rw [payload,payload]
  constructor
  · rintro ⟨hx,eq⟩
    refine ⟨⟨hx,funext fun i => congrFun eq (true :: i)⟩,?_⟩
    have h : p.bad [Q x,Q k] = false := congrFun eq [false]
    simp [bad] at h; exact or_iff_not_imp_left.mpr h
  · rintro ⟨⟨hx,ex⟩,h⟩
    refine ⟨hx,?_⟩
    have he : p.bad [Q x,Q k] = false := by simp [bad,h]
    rw [ex,he]; funext i; cases i with | nil => rfl | cons b i => cases b <;> rfl

theorem name (v : PV) : p.Safe (Q (.pub v)) := ⟨namePublic,rfl⟩
theorem pubSafe {σ : GS} (s : σ.RespectsSorts deep.sig) (v : String) : p.Safe (Q (P σ v)) := by
  obtain ⟨n,h⟩ := s ⟨v,.pub⟩
  unfold P; rw [h]; exact p.name n

theorem scalar {σ : GS} (s : σ.RespectsSorts deep.sig) (v : String) :
    ∃ b, view p.sel (Q (F σ v)) = atom b ∧ p.bits (Q (F σ v)) = Exposure.clear := by
  obtain ⟨n,h⟩ := s ⟨v,.fresh⟩
  unfold F; rw [h]; exact ⟨p.sel n,rfl,rfl⟩

theorem shareSafe {σ : GS} (s : σ.RespectsSorts deep.sig) (v : String) :
    p.Safe (Q (share (F σ v))) := by
  obtain ⟨b,h,_⟩ := p.scalar s v
  refine ⟨?_,rfl⟩
  change Public (power publicName (view p.sel (Q (F σ v))))
  rw [h]; exact sharePublic b

theorem powSafe {x y : M} (h : p.Safe (Q x)) (e : view p.sel (Q y) = atom false) :
    p.Safe (Q (pow x y)) := by
  refine ⟨?_,h.2⟩
  change Public (power (view p.sel (Q x)) (view p.sel (Q y)))
  rw [e]; exact h.1

theorem hashSafe {x : M} (h : p.Safe (Q x)) : p.Safe (Q (hash x)) := ⟨h.1,rfl⟩

theorem ctor (f : FunctionSymbolName) (xs : List M) (h : ∀ x ∈ xs, p.Safe (Q x))
    (eq : op f ((algebra p.sel).evalList xs) = DHObservation.operation f ((algebra p.sel).evalList xs))
    (bit : p.bits (Q (.app f xs)) = Exposure.clear) : p.Safe (Q (.app f xs)) := by
  refine ⟨?_,bit⟩
  change Public (op f ((algebra p.sel).evalList xs))
  rw [eq,EquationModel.evalList_eq_map]
  apply publicOperation
  rintro _ mem
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
  exact (h y hy).1

theorem unary {x : M} (h : p.Safe (Q x)) :
    p.Safe (Q (.app "fst" [x])) ∧ p.Safe (Q (.app "snd" [x])) ∧ p.Safe (Q (.app "inv" [x])) :=
  ⟨⟨fun i => h.1 (false :: i),funext fun i => congrFun h.2 (false :: i)⟩,
   ⟨fun i => h.1 (true :: i),funext fun i => congrFun h.2 (true :: i)⟩,
   p.ctor _ _ (by simpa) rfl h.2⟩

theorem binary {x y : M} (h : p.Safe (Q x)) (k : p.Safe (Q y)) :
    p.Safe (Q (.app "exp" [x,y])) ∧ p.Safe (Q (.app "mult" [x,y])) ∧ p.Safe (Q (.app "sdec" [x,y])) := by
  have all : ∀ z ∈ [x,y], p.Safe (Q z) := by simp [h,k]
  refine ⟨p.ctor _ _ all rfl h.2,p.ctor _ _ all rfl ?_,⟨h.1,funext fun i => congrFun h.2 (true :: i)⟩⟩
  funext i
  change Bool.xor (p.bits (Q x) i) (p.bits (Q y) i) = false
  rw [h.2,k.2]; rfl

end Policy
end
end DJB.Protection
