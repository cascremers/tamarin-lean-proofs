import External.tls13_draft21.Shared.Secrecy.Inheritance
import TamarinDyLean.ProtocolProofs.DHProjection
import TamarinDyLean.ProtocolProofs.AllocationAction

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Weights
open Tamarin.Semantics Marks Credentials OpaqueFlow DHProjection
open DHObservation hiding pair model operation

def shape (f : FunctionSymbolName) : Option Shape :=
  match f.text with
  | "exp" | "inv" | "mult" | "mask" | "unmask" => none
  | "pair" => some (.fork (.arg 0) (.arg 1))
  | "fst" => some (.proj false (.arg 0))
  | "snd" => some (.proj true (.arg 0))
  | "senc" | "sdec" => some (.arg 0)
  | _ => some .blank
def fields : Views := fun f => (shape f).map Shape.syntax
def columns : Exposure.Columns := Knowledge.selected ++ [("SecretPSK",[1]),("Ltk",[1])]

def group (f : FunctionSymbolName) (xs : List View) :=
  match f.text,xs with
  | "exp",[a,b] => power a b
  | "mult",[a,b] | "mask",[a,b] => mul a b
  | "unmask",[a,b] => mul a (inv b)
  | "inv",[a] => inv a
  | _,_ => zero

def op (f : FunctionSymbolName) (xs : List View) :=
  match shape f with
  | some view => view.run xs
  | none => group f xs

def algebra (sel : FV → Bool) : EquationModel FV PV View :=
  ⟨fun n => atom (sel n),fun _ => publicName,op⟩

private theorem removeRight (x y : View) : mul (mul x y) (inv y) = x := by
  rw [← mulAssoc,mulInv,mulZero]
private theorem removeLeft (x y : View) : mul (mul x y) (inv x) = y := by
  rw [mulComm x y,removeRight]

theorem respects (sel : FV → Bool) : (algebra sel).Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12],E[13],E[14]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | exact removeLeft ..
    | exact removeRight ..
    | exact mulAssoc ..
    | exact (mulAssoc ..).symm
    | exact mulComm ..
    | exact powerPower ..
    | exact powerZero ..
    | exact mulZero ..
    | exact mulInv ..

noncomputable def view (sel : FV → Bool) := (algebra sel).onClass (respects sel)

theorem application (sel : FV → Bool) (f : FunctionSymbolName) (xs : List M) :
    view sel (cls (.app f xs)) = op f (xs.map fun x => view sel (cls x)) := by
  change (algebra sel).eval (.app f xs) = _
  rw [EquationModel.eval,EquationModel.evalList_eq_map]
  rfl

noncomputable def observer (sel : FV → Bool) : Observer E fields where
  view x := visible (view sel x)
  literal _ := rfl
  ordinary f xs o h := by
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [application,op,hv]
    simp only [Shape.sound,List.map_map]
    rfl

theorem publicGroup (f : FunctionSymbolName) (xs : List View) (all : ∀ x ∈ xs, Public x) :
    Public (group f xs) := by
  have product {a b : View} (ha : Public a) (hb : Public b) : Public (mul a b) := by
    intro p
    obtain ⟨w,h⟩ := ha p
    obtain ⟨w',h'⟩ := hb p
    simp [mul,w,w',h,h']
  have inverse {a : View} (ha : Public a) : Public (inv a) := by
    intro p
    obtain ⟨w,h⟩ := ha p
    simp [inv,w,h]
    decide
  unfold group
  split
  · rename_i a b _
    intro p
    have right := (all b (by simp) []).1
    exact ⟨(all a (by simp) p).1,by
      change (a p).2 (0 + (b []).1) = false
      rw [right]
      exact (all a (by simp) p).2⟩
  all_goals first
    | exact product (all _ (by simp)) (inverse (all _ (by simp)))
    | exact product (all _ (by simp)) (all _ (by simp))
    | exact inverse (all _ (by simp))
    | exact zeroPublic

noncomputable abbrev pow (a x : Q) := Fields.app "exp" [a,x]
theorem weight (sel : FV → Bool) (a x : Q) :
    view sel (pow a x) = power (view sel a) (view sel x) := by
  obtain ⟨b,rfl⟩ := Quotient.exists_rep a
  obtain ⟨y,rfl⟩ := Quotient.exists_rep x
  have h : cls (.app "exp" [b,y]) = pow (cls b) (cls y) := Fields.applied "exp" [b,y]
  rw [← h,application]
  rfl

theorem privateProduct (sel : FV → Bool) {x y : FV} (hx : sel x = true) (hy : sel y = true)
    (base : PV) : ¬ Public (view sel (pow (pow (cls (.pub base)) (cls (.fresh x))) (cls (.fresh y)))) := by
  rw [weight,weight]
  change ¬ Public (power (power publicName (atom (sel x))) (atom (sel y)))
  rw [hx,hy]
  intro good
  exact Bool.noConfusion (show true = false from (good []).2)

#tamarin_check_axioms privateProduct
#tamarin_check_axioms observer
end TLS13Draft21.Weights
