import Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.MonitorLog
import TamarinDyLean.ProtocolProofs.QuotientApplication
import TamarinDyLean.ProtocolProofs.StateInvariant

namespace CentralizedMonitor.Authorization
open Tamarin.Semantics MonitorLog
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
abbrev E := deep.sig.equations
abbrev C := MsgE FV PV E

-- Observe the identity behind a key, the request fields of a pair and
-- the message exposed by extract. The first coordinate retains the exact
-- equivalence class even when a message has no interesting structure.
inductive View where
  | atom
  | pair (x y : C) (a b : View)
  | key (x : C)
  | publicKey (x : Option C)
  | signed (owner : Option C) (message : View)
  | test (passed : Prop)

def owner : View → Option C
  | .key x => some x
  | _ => none

def checked (s m : View) : View → Prop
  | .publicKey x => s = .signed x m
  | _ => False

def observe (f : FunctionSymbolName) (xs : List (C × View)) : View :=
  match f.text, xs with
  | "pair", [(x,a),(y,b)] => .pair x y a b
  | "fst", [(_, .pair _ _ a _)] => a
  | "snd", [(_, .pair _ _ _ b)] => b
  | "sk", [(x,_)] => .key x
  | "pk", [(_,k)] => .publicKey (owner k)
  | "sig", [(_,m),(_,k)] => .signed (owner k) m
  | "extract", [(_, .signed _ m)] => m
  | "true", [] => .test True
  | "verify_u", [(_,s),(_,m),(_,k)] => .test (checked s m k)
  | _, _ => .atom

noncomputable def model : EquationModel FV PV (C × View) where
  fresh n := (Q (.fresh n), .atom)
  pub s := (Q (.pub s), .atom)
  app f xs := (MsgE.applySym f (xs.map Prod.fst), observe f xs)

theorem payload (m : M) : (model.eval m).1 = Q m := by
  induction m using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    unfold Q
    rw [Msg.cls_app]
    change MsgE.applySym f ((model.evalList xs).map Prod.fst) = _
    rw [EquationModel.evalList_eq_map,List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

theorem respects : model.Respects E := by
  intro e mem σ
  apply Prod.ext
  · rw [payload,payload]
    exact Msg.cls_eq_iff.mpr (.inst mem σ)
  · repeat first
      | obtain rfl | mem := List.mem_cons.mp mem
      | exact (List.not_mem_nil mem).elim
      | rfl
    · exact congrArg View.test (propext (iff_true_intro rfl))
    · exact (List.not_mem_nil mem).elim

noncomputable def view (q : C) := (model.onClass respects q).2
theorem pairView (a b : M) :
    view (Q (.app "pair" [a,b])) = .pair (Q a) (Q b) (view (Q a)) (view (Q b)) := by
  change View.pair (model.eval a).1 (model.eval b).1 _ _ = _
  rw [payload,payload]
  rfl

def Valid (q : C) := q = Q (.app "SpecialReq" []) ∨ q = Q (.app "NormalReq" [])

def authorized : View → Prop
  | .pair _ _ (.pair _ q _ _) _ => Valid q
  | .pair _ q _ _ => Valid q
  | _ => False

def Safe (who : C) : View → Prop
  | .atom | .test _ | .publicKey _ => True
  | .key k => k ≠ who
  | .pair _ _ x y => Safe who x ∧ Safe who y
  | .signed k m => Safe who m ∧ (k = some who → authorized m)

theorem verify {s m who : M} {p : C} (safe : Safe p (view (Q s)))
    (eq : EqE E (.app "verify_u" [s,m,.app "pk" [.app "sk" [who]]]) (.app "true" []))
    (h : Q who = p) : authorized (view (Q m)) := by
  have hit := congrArg Prod.snd (model.sound respects eq)
  change View.test (view (Q s) = .signed (some (model.eval who).1) (view (Q m))) =
    View.test True at hit
  rw [payload,h] at hit
  rw [of_eq_true (View.test.inj hit)] at safe
  exact safe.2 rfl

theorem signed {p : C} {a k : M} (ha : Safe p (view (Q a))) (hk : Safe p (view (Q k))) :
    Safe p (view (Q (.app "sig" [a,k]))) := by
  refine ⟨ha, ?_⟩
  change owner (view (Q k)) = some p → _
  cases h : view (Q k) <;> rw [h] at hk <;> simp only [owner]
  all_goals first | intro he; contradiction | exact fun he => (hk (Option.some.inj he)).elim

theorem project {p : C} {a : M} (h : Safe p (view (Q a))) :
    Safe p (view (Q (.app "fst" [a]))) ∧ Safe p (view (Q (.app "snd" [a]))) ∧
    Safe p (view (Q (.app "extract" [a]))) := by
  generalize hv : view (Q a) = v at h
  change Safe p (observe "fst" [((model.eval a).1,view (Q a))]) ∧
    Safe p (observe "snd" [((model.eval a).1,view (Q a))]) ∧
    Safe p (observe "extract" [((model.eval a).1,view (Q a))])
  rw [hv]
  cases v <;> simp only [observe, Safe] at h ⊢
  all_goals first | exact ⟨h.1,h.2,trivial⟩ | exact ⟨trivial,trivial,h.1⟩ | exact ⟨trivial,trivial,trivial⟩

end CentralizedMonitor.Authorization
