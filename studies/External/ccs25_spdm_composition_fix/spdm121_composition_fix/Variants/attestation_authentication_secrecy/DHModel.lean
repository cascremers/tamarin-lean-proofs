import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.Options
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.DHProjection
import TamarinDyLean.ProtocolProofs.AllocationActions

namespace composition_spdm_fix.DHKeys
open Tamarin.Semantics GroundExecution Options DHProjection
open DHObservation (View Public zero atom publicName power marked)
open Exposure (Bits ArgumentView)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

abbrev Exe := Execution FV PV E
abbrev Q := MsgE FV PV E
abbrev fr (s : String) : Var := ⟨s,.fresh⟩
abbrev lit (s : String) : Message := .pub s.toUTF8
abbrev rules := T.protocolAndDeductionRules ++ [freshRule]

def shape (f : FunctionSymbolName) : Shape := match f.text with
  | "pair" => .fork (.arg 0) (.arg 1)
  | "fst" => .proj false (.arg 0)
  | "snd" => .proj true (.arg 0)
  | "senc" | "sdec" | "hmac" => .arg 0
  | "hkdf" => .arg 1
  | _ => .blank

def unionView (x y : View) : View := fun p =>
  (max (x p).1 (y p).1,fun k => (x p).2 k || (y p).2 k)

def operation (f : FunctionSymbolName) (xs : List View) : View :=
  match f.text,xs with
  | "union",[a,b] => unionView a b
  | "exp",[a,b] => power a b
  | "mult",[a,b] => DHObservation.mul a b
  | "inv",[a] => DHObservation.inv a
  | _,_ => (shape f).run xs

def algebra (chosen : Nat → Bool) : EquationModel FV PV View :=
  ⟨fun n => atom (chosen n),fun _ => publicName,operation⟩

private theorem comm (x y : View) : unionView x y = unionView y x := by
  funext p
  exact Prod.ext ((by decide : ∀ a b : Fin 3, max a b = max b a) _ _) (funext fun k => Bool.or_comm ..)
private theorem assoc (x y z : View) : unionView x (unionView y z) = unionView (unionView x y) z := by
  funext p
  exact Prod.ext ((by decide : ∀ a b c : Fin 3, max a (max b c) = max (max a b) c) _ _ _)
    (funext fun k => (Bool.or_assoc ..).symm)

theorem laws (chosen : Nat → Bool) : (algebra chosen).Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | exact assoc ..
    | exact comm ..
    | exact DHObservation.mulAssoc ..
    | exact DHObservation.mulComm ..
    | exact DHObservation.powerPower ..
    | exact DHObservation.powerZero ..
    | exact DHObservation.mulZero ..
    | exact DHObservation.mulInv ..
    | exact DHObservation.invInv ..
    | exact DHObservation.invZero
    | exact DHObservation.mulInvInv ..
    | exact DHObservation.invMulCancel ..
    | exact DHObservation.invMulInv ..
    | exact DHObservation.mulCancel ..
    | exact DHObservation.mulInvAssoc ..
    | exact DHObservation.mulCancelMiddle ..

def ops (f : FunctionSymbolName) : Option ArgumentView :=
  if f.text ∈ ["exp","mult","inv"] then none else
    if f.text == "union" then some (.primitive .join) else some (shape f).syntax

noncomputable abbrev view (chosen : Nat → Bool) := (algebra chosen).onClass (laws chosen)
private theorem visibleUnion (x y : View) :
    visible (unionView x y) = (fun p => visible x p || visible y p) := by
  funext p
  exact (by decide : ∀ (a b : Fin 3) (c d : Bool),
    (!(max a b == 0) || (c || d)) = ((! (a == 0) || c) || (! (b == 0) || d))) _ _ _ _

noncomputable def observer (chosen : Nat → Bool) : OpaqueFlow.Observer E ops where
  view x := visible (view chosen x)
  literal _ := rfl
  ordinary f xs o h := by
    unfold ops at h
    split at h
    · contradiction
    · rename_i ordinary
      split at h
      · rename_i isUnion
        obtain rfl := Option.some.inj h
        have sym : f = "union" := beq_iff_eq.mp isUnion
        subst f
        cases xs with
        | nil => rfl
        | cons a xs =>
          cases xs with
          | nil => rfl
          | cons b xs =>
            cases xs with
            | nil => exact visibleUnion _ _
            | cons c cs => rfl
      · rename_i nonUnion
        obtain rfl := Option.some.inj h
        have fallback (ys : List View) : operation f ys = (shape f).run ys := by
          unfold operation
          split <;> first | rfl | simp_all
        change visible (operation f ((algebra chosen).evalList xs)) = _
        rw [fallback,Shape.sound,EquationModel.evalList_eq_map,List.map_map]
        rfl

end composition_spdm_fix.DHKeys
