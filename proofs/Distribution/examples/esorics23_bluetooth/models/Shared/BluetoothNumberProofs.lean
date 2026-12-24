import TamarinDyLean.ProtocolProofs.EquationModel
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothConfirmProofs

/-!
A small algebra distinguishes a fresh display from a numeric comparison.
A pair stores the two bit streams on disjoint branches. Multiplication and
exclusive-or use the same group of exponent two. The comparison functions
return the zero stream, while fresh values return the constant one stream.
Each use checks all equations of the selected pairing theory.
-/

namespace Bluetooth.Functionality
open Tamarin.Semantics

abbrev Bits := List Bool → Bool
def combine (x y : Bits) : Bits := fun i => x i ^^ y i

def numberModel : EquationModel FV PV Bits where
  fresh _ _ := true
  pub _ _ := false
  app f args := match f.text, args with
    | "pair", [x,y] => fun
      | false::i => x i
      | true::i => y i
      | [] => false
    | "fst", [x] => fun i => x (false::i)
    | "snd", [x] => fun i => x (true::i)
    | "xor", [x,y] | "mult", [x,y] => combine x y
    | "e", [_,_,x] | "c1", _::x::_ => x
    | "senc", x::_ | "sdec", x::_ | "split1", x::_ | "recover", x::_
    | "get_nonce", x::_ | "extract_e", x::_ | "exp", x::_ | "inv", x::_ => x
    | _, _ => fun _ => false

theorem combine_comm (x y : Bits) : combine x y = combine y x :=
  funext fun _ => Bool.xor_comm _ _
theorem combine_assoc (x y z : Bits) : combine x (combine y z) = combine (combine x y) z :=
  funext fun _ => (Bool.xor_assoc _ _ _).symm
theorem combine_zero (x : Bits) : combine x (fun _ => false) = x :=
  funext fun _ => Bool.xor_false _
theorem combine_self (x : Bits) : combine x x = (fun _ => false) :=
  funext fun _ => Bool.xor_self _

/-- Check each generating equation in the actual signature. -/
macro "bluetooth_number_equations" : tactic => `(tactic| (
  intro e mem θ
  cases mem
  all_goals repeat' first
    | rfl
    | apply combine_comm
    | apply combine_assoc
    | apply combine_zero
    | apply combine_self
    | (rename_i next; cases next)))

def numberTerm (term : TheoryTerm) : Bool :=
  match term with
  | .app f _ => f.text == "g" || f.text == "g2"
  | _ => false

private theorem fresh_ne_number {T : Theory} {x : Var} {b : TheoryTerm}
    (model : numberModel.Respects T.sig.equations) (sort : x.sort = .fresh)
    (num : numberTerm b = true) {σ τ : GSubst FV PV} (sorted : σ.RespectsSorts T.sig) :
    ((Term.var x : TheoryTerm).inst σ).cls T.sig.equations ≠ (b.inst τ).cls T.sig.equations := by
  intro eq
  have hx := sorted x
  rw [sort, InDomain] at hx
  obtain ⟨n,hs⟩ := hx
  have same := numberModel.sound model (Msg.cls_eq_iff.mp eq)
  change numberModel.eval (σ x) = _ at same
  rw [hs] at same
  cases b with
  | app f args =>
    change (f == "g" || f == "g2") = true at num
    simp only [Bool.or_eq_true, beq_iff_eq] at num
    rcases num with rfl | rfl <;> exact Bool.noConfusion (show true = false from congrFun same [])
  | _ => contradiction

theorem freshNumberApart {T : Theory} {ri rr : Rule} {x : Var} {b : TheoryTerm}
    (model : numberModel.Respects T.sig.equations) (sort : x.sort = .fresh)
    (num : numberTerm b = true) : Apart T ri rr (.var x) b := by
  intro ex _ i j σ τ fi _
  exact fresh_ne_number model sort num fi.sorted

theorem numberFreshApart {T : Theory} {ri rr : Rule} {x : Var} {a : TheoryTerm}
    (model : numberModel.Respects T.sig.equations) (num : numberTerm a = true)
    (sort : x.sort = .fresh) : Apart T ri rr a (.var x) := by
  intro ex _ i j σ τ _ fr eq
  exact fresh_ne_number model sort num fr.sorted eq.symm

end Bluetooth.Functionality
