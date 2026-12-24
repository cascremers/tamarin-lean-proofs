import Distribution.examples.idbased.Shared.IdBasedIBS4Notation
import Distribution.examples.idbased.BP_IBS_4.Theory
import TamarinDyLean.ProtocolProofs.ExposureAlgebra
import TamarinDyLean.ProtocolProofs.QuotientApplication

namespace BP_IBS_4.Signature
open Tamarin.Semantics Exposure

abbrev E := deep.sig.equations
abbrev M := Msg FV PV
abbrev C := MsgE FV PV E
abbrev cls (x : M) := Msg.cls E x

/-- Track one identity and one signed message across an execution. The first
observation marks the protected key and its signature. The second observes
the public verification key and the result of verification. -/
structure Target where
  identity : C
  message : C
  master : Nat → Bool

abbrev Observation := Bits × Bits
abbrev Value := C × Observation
def flag (b : Bool) : Bits := fun _ => b

noncomputable def observe (w : Target) (f : FunctionSymbolName) (xs : List Value) : Observation := by
  classical
  exact match f.text, xs with
    | "idsign", [m,k] => (flag (decide (m.1 = w.message) && k.2.1 []), clear)
    | "IBPriv", [a,k] => (flag (decide (a.1 = w.identity) && k.2.1 []), clear)
    | "GetIBMasterPublicKey", [k] => (clear, flag (k.2.1 []))
    | "IBPub", [a,k] => (clear, flag (decide (a.1 = w.identity) && k.2.2 []))
    | "idverify", [s,m,k] => (clear, flag (!(decide (m.1 = w.message) && k.2.2 []) || s.2.1 []))
    | "true", [] => (clear, flag true)
    | "pmult", [_,p] => p.2
    | _, _ => ((operation f).run (xs.map (·.2.1)), (operation f).run (xs.map (·.2.2)))

noncomputable def model (w : Target) : EquationModel FV PV Value where
  fresh n := (cls (.fresh n), flag (w.master n), clear)
  pub s := (cls (.pub s), clear, flag (s == "Responder".toUTF8 || s == "SIGN".toUTF8 || s == "P".toUTF8 || s == "KEY".toUTF8))
  app f xs := (MsgE.applySym f (xs.map Prod.fst), observe w f xs)

theorem payload (w : Target) (m : M) : ((model w).eval m).1 = cls m := by
  induction m using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    unfold cls
    rw [Msg.cls_app]
    change MsgE.applySym f (((model w).evalList xs).map Prod.fst) = _
    rw [EquationModel.evalList_eq_map,List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

private theorem checked (a b : Bool) : (!(a && b) || (a && b)) = true := by decide +revert

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem respects (w : Target) : (model w).Respects E := by
  intro e mem σ
  apply Prod.ext
  · rw [payload,payload]
    exact Msg.cls_eq_iff.mpr (.inst mem σ)
  · repeat' first
      | exact (List.not_mem_nil mem).elim
      | obtain rfl | mem := List.mem_cons.mp mem
    all_goals first | rfl | apply Prod.ext
    all_goals first | rfl | funext p
    all_goals first
      | rfl
      | apply Bool.xor_comm
      | apply Eq.symm; apply Bool.xor_assoc
      | apply Bool.xor_self
      | apply Bool.xor_false
      | apply bitCancelRight
      | apply bitCancelLeft
      | apply bitCancelMiddle
      | apply checked

abbrev lit (s : String) : M := .pub s.toUTF8
abbrev pair (x y : M) : M := .app "pair" [x,y]

noncomputable def bits (w : Target) (x : C) := ((model w).onClass (respects w) x).2
def Safe (w : Target) (x : C) := (bits w x).1 = clear
noncomputable abbrev danger (w : Target) (x : C) := (bits w x).1 []
noncomputable abbrev hint (w : Target) (x : C) := (bits w x).2 []

theorem normalPair (w : Target) (a b : M) :
    Safe w (cls (pair a b)) ↔ Safe w (cls a) ∧ Safe w (cls b) := by
  constructor
  · exact branch_fields
  · rintro ⟨ha,hb⟩
    change branch (bits w (cls a)).1 (bits w (cls b)).1 = clear
    rw [show (bits w (cls a)).1 = clear from ha,show (bits w (cls b)).1 = clear from hb]
    exact branch_clear

theorem flagSafe (b : Bool) : flag b = clear ↔ b = false := by
  exact ⟨fun h => congrFun h [],fun h => h ▸ rfl⟩

theorem verify {w : Target} {s m a pk : M} (hs : Safe w (cls s))
    (ha : cls a = w.identity) (hm : cls m = w.message) (hp : hint w (cls pk) = true)
    (ok : EqE E (.app "true" []) (.app "idverify" [s,m,.app "IBPub" [a,pk]])) : False := by
  classical
  have eq := congrArg (fun z : Value => z.2.2 []) ((model w).sound (respects w) ok)
  change true = (!(_ && _) || (bits w (cls s)).1 []) at eq
  have ds := congrFun hs []
  change (bits w (cls s)).1 [] = false at ds
  change true = (!(decide (((model w).eval m).1 = w.message) &&
    (decide (((model w).eval a).1 = w.identity) && hint w (cls pk))) || (bits w (cls s)).1 []) at eq
  simp [payload,ha,hm,hp,ds] at eq

end BP_IBS_4.Signature
