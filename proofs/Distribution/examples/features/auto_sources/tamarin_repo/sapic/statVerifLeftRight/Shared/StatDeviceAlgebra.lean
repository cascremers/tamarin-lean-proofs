import Distribution.examples.features.auto_sources.tamarin_repo.sapic.statVerifLeftRight.Shared.StatDeviceBase

namespace StatVerif_Security_Device.Device
open Tamarin.Semantics CausalPredecessor
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

open SealedExposure (Step Stream visible unlock)
open scoped Classical
noncomputable section

/-- The selected device key and the component that its status never releases. -/
structure Target where
  key : FV
  payload : FV
  hidden : Bool

namespace Target
variable (d : Target)

def marked (n : FV) := decide (n = d.key ∨ n = d.payload)
def matchesKey (k : C) := decide (k = cls (.fresh d.key))

/-- The sealed path retains the entire plaintext for the decryption equation.
Only projections starting with the other component remain public. -/
def cover (a : Stream) : Stream
  | .sealed :: p => a p
  | .field b :: p => if b = d.hidden then false else a (.field b :: p)
  | [] => false

abbrev View := C × Exposure.Bits × Stream
def emptyView (x : C) (a : Bool) : View := (x,Exposure.clear,fun _ => a)
def appView (f : FunctionSymbolName) (xs : List View) : Exposure.Bits × Stream :=
  match f.text,xs with
  | "pk",[x] => (fun _ => d.matchesKey x.1,SealedExposure.blank)
  | "pair",[x,y] => (Exposure.branch x.2.1 y.2.1,SealedExposure.run .pair [x.2.2,y.2.2])
  | "fst",[x] => (fun p => x.2.1 (false :: p),fun p => x.2.2 (.field false :: p))
  | "snd",[x] => (fun p => x.2.1 (true :: p),fun p => x.2.2 (.field true :: p))
  | "aenc",[x,k] => (x.2.1,if k.2.1 [] then d.cover x.2.2 else x.2.2)
  | "adec",[x,k] => (x.2.1,if d.matchesKey k.1 then unlock x.2.2 else x.2.2)
  | _,x::_ => x.2
  | _,_ => (Exposure.clear,SealedExposure.blank)

/-- Retain the actual message class, a public-key test under projections,
and a separate stream recording the two selected fresh names. -/
def model : EquationModel FV PV View where
  fresh n := emptyView (cls (.fresh n)) (d.marked n)
  pub p := emptyView (cls (.pub p)) false
  app f xs := (MsgE.applySym f (xs.map Prod.fst),d.appView f xs)

theorem message (x : M) : (d.model.eval x).1 = cls x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    unfold cls at *
    rw [Msg.cls_app]
    change MsgE.applySym f ((d.model.evalList xs).map Prod.fst) = _
    rw [EquationModel.evalList_eq_map,List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

theorem respects : d.model.Respects E := by
  intro e he σ
  refine Prod.ext ?_ ?_
  · rw [message,message]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  change e ∈ [E[0],E[1],E[2],E[3],E[4]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> try rfl
  let a := (d.model.eval (σ 0)).2.2
  let b := d.matchesKey (d.model.eval (σ 1)).1
  refine Prod.ext rfl ?_
  change (if b then unlock (if b then d.cover a else a) else (if b then d.cover a else a)) = a
  cases b <;> rfl

def Clear (x : C) := ∀ p : List Bool, visible (d.model.onClass d.respects x).2.2 p = false

theorem clear_fresh {n} (hk : n ≠ d.key) (hx : n ≠ d.payload) : d.Clear (cls (.fresh n)) :=
  fun _ => decide_eq_false (not_or_intro hk hx)

theorem not_key {k : M} (h : d.Clear (cls k)) : d.matchesKey (d.model.eval k).1 = false := by
  rw [message]
  apply decide_eq_false
  intro eq
  rw [eq] at h
  have bad : d.marked d.key = false := h []
  simp [marked] at bad

theorem not_payload : ¬ d.Clear (cls (.fresh d.payload)) := by
  intro h
  have bad : d.marked d.payload = false := h []
  simp [marked] at bad

theorem pair {x y : M} (hx : d.Clear (cls x)) (hy : d.Clear (cls y)) :
    d.Clear (cls (.app "pair" [x,y])) := by
  intro p
  cases p with
  | nil => rfl
  | cons b p => cases b <;> first | exact hx p | exact hy p

theorem encrypt {x : M} (k : M) (h : d.Clear (cls x)) :
    d.Clear (cls (.app "aenc" [x,k])) := by
  intro p
  let a := (d.model.eval x).2.2
  change visible (if (d.model.eval k).2.1 [] then d.cover a else a) p = false
  split
  · cases p with
    | nil => rfl
    | cons b p =>
      change (if b = d.hidden then false else visible a (b::p)) = false
      split <;> first | rfl | exact h (b::p)
  · exact h p

theorem decrypt {x k : M} (h : d.Clear (cls x)) (hk : d.Clear (cls k)) :
    d.Clear (cls (.app "adec" [x,k])) := by
  intro p
  let a := (d.model.eval x).2.2
  change visible (if d.matchesKey (d.model.eval k).1 then unlock a else a) p = false
  rw [d.not_key hk]
  exact h p

def packet (x y k : M) : M := .app "aenc" [.app "pair" [x,y],.app "pk" [k]]
def component (b : Bool) (x y : M) := if b then y else x

theorem send {x y k : M} (safe : ∀ b, (b = d.hidden ∧ cls k = cls (.fresh d.key)) ∨
    d.Clear (cls (component b x y))) : d.Clear (cls (packet x y k)) := by
  intro p
  let a := (d.model.eval (.app "pair" [x,y])).2.2
  change visible (if d.matchesKey (d.model.eval k).1 then d.cover a else a) p = false
  rw [message]
  cases p with
  | nil => split <;> rfl
  | cons b p =>
    have read : visible a (b::p) = visible (d.model.eval (component b x y)).2.2 p := by cases b <;> rfl
    rcases safe b with ⟨rfl,hk⟩ | h
    · rw [hk, show d.matchesKey (cls (.fresh d.key)) = true from decide_eq_true rfl]
      change (if d.hidden = d.hidden then false else _) = false
      rw [ite_eq_left rfl]
    · have off : visible a (b::p) = false := read.trans (h p)
      split
      · change (if b = d.hidden then false else visible a (b::p)) = false
        split <;> first | rfl | exact off
      · exact off

theorem receive {x y k : M} (b : Bool) (h : d.Clear (cls (packet x y k)))
    (safe : b = d.hidden → cls k ≠ cls (.fresh d.key)) : d.Clear (cls (component b x y)) := by
  intro p
  let a := (d.model.eval (.app "pair" [x,y])).2.2
  have read : visible a (b::p) = visible (d.model.eval (component b x y)).2.2 p := by cases b <;> rfl
  refine read.symm.trans ?_
  have h' := h (b::p)
  change visible (if d.matchesKey (d.model.eval k).1 then d.cover a else a) (b::p) = false at h'
  rw [message] at h'
  split at h'
  · rename_i eq
    change (if b = d.hidden then false else visible a (b::p)) = false at h'
    exact (ite_eq_right (fun hb => safe hb (of_decide_eq_true eq))).symm.trans h'
  · exact h'

end Target
end

end StatVerif_Security_Device.Device
