import External.imessage_pq3.model.SignatureViews
import TamarinDyLean.ProtocolProofs.DHProjection

namespace iMessagePQ3.RatchetDH
open Tamarin.Semantics GroundExecution Exposure SessionIndex SignatureViews DHProjection
open DHObservation (View Public zero atom publicName)
open SessionEvents (T R Q)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def shape (f : FunctionSymbolName) : Shape := match f.text with
  | "pair" => .fork (.arg 0) (.arg 1)
  | "fst" => .proj false (.arg 0)
  | "snd" => .proj true (.arg 0)
  | "senc" | "sdec" | "concat" | "prefix" | "suffix" | "encap" | "decap" | "Just" | "unjust" => .arg 0
  | _ => .blank

noncomputable def op (f : FunctionSymbolName) (xs : List (Q × View)) : View := by
  classical
  exact match f.text,xs with
    | "exp",[a,b] => DHObservation.power a.2 b.2
    | "mult",[a,b] => DHObservation.mul a.2 b.2
    | "inv",[a] => DHObservation.inv a.2
    | "default",[a,b] => if a.1 = SessionEvents.noneKey then b.2 else a.2
    | _,_ => (shape f).run (xs.map Prod.snd)

noncomputable def model (chosen : Nat → Bool) : EquationModel FV PV (Q × View) where
  fresh n := (cls (.fresh n),atom (chosen n))
  pub s := (cls (.pub s),publicName)
  app f xs := (MsgE.applySym f (xs.map Prod.fst),op f xs)

theorem payload (chosen : Nat → Bool) (x : M) : ((model chosen).eval x).1 = cls x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    change _ = Msg.cls E (.app f xs)
    rw [Msg.cls_app]
    change MsgE.applySym f (((model chosen).evalList xs).map Prod.fst) = _
    rw [EquationModel.evalList_eq_map,List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

private theorem defaultJust (chosen : Nat → Bool) (x y : M) :
    ((model chosen).eval (.app "default" [.app "Just" [x],y])).2 = ((model chosen).eval x).2 := by
  classical
  have ne := Ne.symm (SessionEvents.none_ne_just x)
  change (if ((model chosen).eval (.app "Just" [x])).1 = SessionEvents.noneKey then _ else _) = _
  rw [payload,ite_eq_right ne]
  rfl

private theorem defaultNone (chosen : Nat → Bool) (y : M) :
    ((model chosen).eval (.app "default" [.app "None" [],y])).2 = ((model chosen).eval y).2 := by
  classical
  change (if ((model chosen).eval (.app "None" [])).1 = SessionEvents.noneKey then _ else _) = _
  rw [payload,ite_eq_left rfl]

theorem laws (chosen : Nat → Bool) : (model chosen).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [payload,payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12],E[13],E[14],E[15],E[16],E[17]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | exact defaultJust chosen _ _
      | exact defaultNone chosen _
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
      | exact DHObservation.mulAssoc ..
      | exact DHObservation.mulComm ..

def operations (f : FunctionSymbolName) : Option ArgumentView :=
  if f.text ∈ ["default","exp","mult","inv"] then none else some (shape f).syntax

noncomputable abbrev view (chosen : Nat → Bool) (x : Q) := ((model chosen).onClass (laws chosen) x).2
noncomputable def observer (chosen : Nat → Bool) : OpaqueFlow.Observer E operations where
  view x := visible (view chosen x)
  literal _ := rfl
  ordinary f xs o h := by
    unfold operations at h
    split at h
    · contradiction
    · rename_i ordinary
      obtain rfl := Option.some.inj h
      have fallback (ys : List (Q × View)) : op f ys = (shape f).run (ys.map Prod.snd) := by
        classical
        unfold op
        split <;> first | rfl | simp_all
      change visible (op f ((model chosen).evalList xs)) = _
      rw [fallback,Shape.sound,EquationModel.evalList_eq_map,List.map_map,List.map_map]
      rfl

abbrev dh (x y : M) : M := .app "exp" [x,y]
abbrev power (x : M) := dh (lit "g") x

theorem powerView (chosen : Nat → Bool) (base exponent : M) :
    view chosen (cls (dh base exponent)) = DHObservation.power (view chosen (cls base)) (view chosen (cls exponent)) := rfl

theorem share {chosen : Nat → Bool} {x : M} {b : Bool} (one : view chosen (cls x) = atom b) :
    visible (view chosen (cls (power x))) = clear := by
  apply (clear_iff _).mpr
  change Public (DHObservation.power publicName (view chosen (cls x)))
  rw [one]
  exact DHObservation.sharePublic b

theorem publicPower {chosen : Nat → Bool} {x y : M} (base : visible (view chosen (cls x)) = clear)
    (exponent : visible (view chosen (cls y)) = clear) : visible (view chosen (cls (dh x y))) = clear := by
  apply (clear_iff _).mpr
  apply DHObservation.publicOperation "exp" [view chosen (cls x),view chosen (cls y)]
  simpa using And.intro ((clear_iff _).mp base) ((clear_iff _).mp exponent)

theorem publicMul {chosen : Nat → Bool} {x y : M} (a : visible (view chosen (cls x)) = clear)
    (b : visible (view chosen (cls y)) = clear) : visible (view chosen (cls (.app "mult" [x,y]))) = clear := by
  apply (clear_iff _).mpr
  apply DHObservation.publicOperation "mult" [view chosen (cls x),view chosen (cls y)]
  simpa using And.intro ((clear_iff _).mp a) ((clear_iff _).mp b)

theorem publicInv {chosen : Nat → Bool} {x : M} (a : visible (view chosen (cls x)) = clear) :
    visible (view chosen (cls (.app "inv" [x]))) = clear := by
  apply (clear_iff _).mpr
  apply DHObservation.publicOperation "inv" [view chosen (cls x)]
  simpa using (clear_iff _).mp a

theorem defaultClear {chosen : Nat → Bool} {x y : M} (a : visible (view chosen (cls x)) = clear)
    (b : visible (view chosen (cls y)) = clear) : visible (view chosen (cls (.app "default" [x,y]))) = clear := by
  classical
  change visible (if ((model chosen).eval x).1 = SessionEvents.noneKey then _ else _) = clear
  split <;> assumption

end iMessagePQ3.RatchetDH
