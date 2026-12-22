import TamarinDyLean.ProtocolProofs.ExecutionInvariant
import TamarinDyLean.ProtocolProofs.EquationModel
import Tamarin.DSL.Values

/-! A finite observation of the BLE and BR/EDR message equations.

As in DHObservation, a fresh scalar has weight one. A public generator
becomes distinguished after two shifts. Use weights modulo four here
so that the same carrier also supports the BR/EDR xor equations.
-/

namespace Bluetooth.DH
open Tamarin.Semantics

abbrev Sample := Fin 4 × (Fin 4 → Bool)
abbrev View := List Bool → Sample
def zero : View := fun _ => (0, fun _ => false)
def literal : View := fun _ => (0, fun d => decide (d = 2))
def scalar (selected : Bool) : View := fun _ => (if selected then 1 else 0, fun _ => false)
def branch (a b : View) : View
  | [] => zero []
  | false :: p => a p
  | true :: p => b p
def left (a : View) : View := fun p => a (false :: p)
def right (a : View) : View := fun p => a (true :: p)
def mul (a b : View) : View := fun p => ((a p).1 + (b p).1, fun d => xor ((a p).2 d) ((b p).2 d))
def inv (a : View) : View := fun p => (-(a p).1, (a p).2)
def add (a b : View) : View := fun p => ((a p).1 ^^^ (b p).1, fun d => xor ((a p).2 d) ((b p).2 d))
def power (a b : View) : View := fun p => ((a p).1, fun d => (a p).2 (d + (b []).1))

/-- The last field in the five-element f2 payload is a public identifier.
In the six-element f3 payload this same position still contains a pair.
The second branch retains the first field for f1 and f4 commitments. -/
def mac (k m : View) : View :=
  branch (if (m [true,true,true,true]).2 2 then k else zero) (left m)

def op (f : FunctionSymbolName) (xs : List View) : View :=
  match f.text,xs with
  | "pair",[a,b] => branch a b
  | "fst",[a] => left a
  | "snd",[a] => right a
  | "mult",[a,b] => mul a b
  | "inv",[a] => inv a
  | "xor",[a,b] => add a b
  | "exp",[a,b] => power a b
  | "senc",[a,_] | "sdec",[a,_] | "split1",[a] | "recover",[a,_]
  | "extract_e",[a] | "reduce_key",[a,_] | "get_nonce",a::_ => a
  | "e",[_,_,a] | "c1",_::a::_ => a
  | "f5_ltk",[k,_,_,_,_,_] => branch k zero
  | "hmac_sha256",[k,m] | "aes_cmac",[k,m] => mac k m
  | "f1",[a,b,k,d] | "f4",[a,b,k,d] | "g2",[a,b,k,d] => mac k (branch a (branch b d))
  | "f2",[k,a,b,c,d,e] => mac k (branch a (branch b (branch c (branch d e))))
  | "f3",[k,a,b,c,d,e,g] | "f6",[k,a,b,c,d,e,g] =>
    mac k (branch a (branch b (branch c (branch d (branch e g)))))
  | _,_ => zero

def model (sel : FV → Bool) : EquationModel FV PV View :=
  ⟨fun n => scalar (sel n),fun _ => literal,op⟩

private theorem wAssoc : ∀ a b c : Fin 4, a + (b + c) = (a + b) + c := by decide
private theorem wComm : ∀ a b : Fin 4, a + b = b + a := by decide
private theorem wZero : ∀ a : Fin 4, a + 0 = a := by decide

theorem mulAssoc (a b c : View) : mul a (mul b c) = mul (mul a b) c :=
  funext fun _ => Prod.ext (wAssoc ..) (funext fun _ => (Bool.xor_assoc ..).symm)
theorem mulComm (a b : View) : mul a b = mul b a :=
  funext fun _ => Prod.ext (wComm ..) (funext fun _ => Bool.xor_comm ..)
theorem mulZero (a : View) : mul a zero = a :=
  funext fun p => Prod.ext (wZero _) (funext fun d => Bool.xor_false ((a p).2 d))
theorem mulInv (a : View) : mul a (inv a) = zero :=
  funext fun p => Prod.ext ((show ∀ x : Fin 4, x + -x = 0 by decide) (a p).1)
    (funext fun d => Bool.xor_self ((a p).2 d))
theorem powerPower (x a b : View) : power (power x a) b = power x (mul a b) := by
  funext p
  refine Prod.ext rfl (funext fun d => ?_)
  change (x p).2 ((d + (b []).1) + (a []).1) = (x p).2 (d + ((a []).1 + (b []).1))
  rw [← wAssoc,wComm (b []).1 (a []).1]
theorem powerZero (a : View) : power a zero = a :=
  funext fun p => Prod.ext rfl (funext fun d => congrArg (a p).2 (wZero d))

theorem addAssoc (a b c : View) : add a (add b c) = add (add a b) c :=
  funext fun p => Prod.ext ((show ∀ x y z : Fin 4, x ^^^ (y ^^^ z) = (x ^^^ y) ^^^ z by decide)
    (a p).1 (b p).1 (c p).1) (funext fun _ => (Bool.xor_assoc ..).symm)
theorem addComm (a b : View) : add a b = add b a :=
  funext fun p => Prod.ext ((show ∀ x y : Fin 4, x ^^^ y = y ^^^ x by decide) (a p).1 (b p).1)
    (funext fun _ => Bool.xor_comm ..)
theorem addZero (a : View) : add a zero = a :=
  funext fun p => Prod.ext ((show ∀ x : Fin 4, x ^^^ 0 = x by decide) (a p).1)
    (funext fun d => Bool.xor_false ((a p).2 d))
theorem addSelf (a : View) : add a a = zero :=
  funext fun p => Prod.ext ((show ∀ x : Fin 4, x ^^^ x = 0 by decide) (a p).1)
    (funext fun d => Bool.xor_self ((a p).2 d))

def Public (v : View) : Prop := ∀ p, (v p).1 = 0 ∧ (v p).2 0 = false
def Share (v : View) : Prop := (v []).2 1 = true
def Secret (v : View) : Prop := (v []).2 0 = true

theorem publicZero : Public zero := fun _ => ⟨rfl,rfl⟩
theorem publicLiteral : Public literal := fun _ => ⟨rfl,rfl⟩
theorem publicScalar : Public (scalar false) := fun _ => ⟨rfl,rfl⟩
theorem publicShare : Public (power literal (scalar true)) := fun _ => ⟨rfl,rfl⟩
theorem publicPair {x y : View} (hx : Public x) (hy : Public y) : Public (branch x y) := by
  rintro (_ | ⟨b,p⟩)
  · exact publicZero []
  · cases b <;> first | exact hx p | exact hy p

theorem publicMac {k m : View} (hk : Public k) (hm : Public m) : Public (mac k m) := by
  refine publicPair ?_ (fun p => hm (false::p))
  split <;> first | exact hk | exact publicZero

theorem publicOp (f : FunctionSymbolName) (xs : List View) (h : ∀ x ∈ xs, Public x) :
    Public (op f xs) := by
  unfold op
  split
  · exact publicPair (h _ (by simp)) (h _ (by simp))
  · exact fun p => h _ (by simp) (false :: p)
  · exact fun p => h _ (by simp) (true :: p)
  · rename_i a b _
    intro p
    simp [mul,(h a (by simp) p).1,(h b (by simp) p).1,(h a (by simp) p).2,(h b (by simp) p).2]
  · rename_i a _
    intro p
    simp [inv,(h a (by simp) p).1,(h a (by simp) p).2]
    decide
  · rename_i a b _
    intro p
    simp [add,(h a (by simp) p).1,(h b (by simp) p).1,(h a (by simp) p).2,(h b (by simp) p).2]
  · rename_i a b _
    intro p
    refine ⟨(h a (by simp) p).1,?_⟩
    change (a p).2 (0 + (b []).1) = false
    rw [(h b (by simp) []).1]
    exact (h a (by simp) p).2
  all_goals repeat' first | exact publicZero | apply publicMac | apply publicPair | exact h _ (by simp)

end Bluetooth.DH
