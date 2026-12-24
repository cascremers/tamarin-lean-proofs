import External.tls13_draft21.Shared.ModelChecks.Marks

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Fields
open Tamarin.Semantics Exposure Marks
def tagged (s : String) := ["pk","h","Expand","Extract","hmac","sign","mac"].contains s
abbrev Guard := String → List Q → Bool

/-- Observe an application by its arguments modulo all the equations of the model.
Pair projections transport observations. Cancellation is modeled bit by bit. -/
noncomputable def view (g : Guard) : EquationModel FV PV (Q × Bits) where
  fresh n := (cls (.fresh n),clear)
  pub s := (cls (.pub s),clear)
  app f xs := (MsgE.applySym f (xs.map Prod.fst),
    if tagged f.text then fun _ => g f.text (xs.map Prod.fst)
    else (operation f).run (xs.map Prod.snd))

theorem fst (g : Guard) (x : M) : ((view g).eval x).1 = cls x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    unfold cls
    rw [Msg.cls_app]
    change MsgE.applySym f (((view g).evalList xs).map Prod.fst) = _
    rw [EquationModel.evalList_eq_map,List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

private theorem cancelA (x y : Bool) : ((x ^^ y) ^^ x) = y := by revert x y; decide
theorem respects (g : Guard) : (view g).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [fst,fst]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12],E[13],E[14]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact bitCancelRight ..
    | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact cancelA ..
    | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact bitCancelMiddle ..
    | funext p; exact (Bool.xor_assoc ..).symm
    | funext p; exact Bool.xor_comm ..
    | funext p; exact Bool.xor_false ..
    | funext p; exact Bool.xor_self ..

noncomputable def app (f : String) (xs : List Q) : Q := MsgE.applySym f xs
theorem applied (f : String) (xs : List M) :
    cls (.app f xs) = app f (xs.map cls) := Msg.cls_app ..

noncomputable def test (g : Guard) (q : Q) := ((view g).onClass (respects g) q).2 []
theorem observe (g : Guard) {f : String} (ok : tagged f = true) (args : List Q) :
    test g (app f args) = g f args := by
  let xs := args.map (fun x => (Quotient.exists_rep x).choose)
  change (if tagged f then fun _ => g f (((view g).evalList xs).map Prod.fst)
      else (operation f).run (((view g).evalList xs).map Prod.snd)) [] = _
  simp only [ok,ite_true,EquationModel.evalList_eq_map,List.map_map]
  apply congrArg (g f)
  simp only [Function.comp_def,fst,xs,List.map_map,cls,Exists.choose_spec (Quotient.exists_rep _)]
  exact List.map_id args

theorem args {f : String} {xs ys : List Q} (ok : tagged f = true) (eq : app f xs = app f ys) :
    xs = ys := by
  classical
  have t := congrArg (test fun _ zs => decide (zs = ys)) eq
  simpa only [observe _ ok,eq_self,decide_true,decide_eq_true_eq] using t

theorem pub_ne {f : String} {xs : List Q} (ok : tagged f = true) (p : String) :
    app f xs ≠ lit p := by
  intro h
  have t := congrArg (test fun _ _ => true) h
  rw [observe _ ok] at t
  exact Bool.noConfusion (show true = false from t)

theorem fresh_ne {f : String} {xs : List Q} (ok : tagged f = true) (n : Nat) :
    app f xs ≠ cls (.fresh n) := by
  intro h
  have t := congrArg (test fun _ _ => true) h
  rw [observe _ ok] at t
  exact Bool.noConfusion (show true = false from t)

#tamarin_check_axioms args
end TLS13Draft21.Fields
