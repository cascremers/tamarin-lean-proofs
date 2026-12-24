import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_a3b3.ReplayModel
import TamarinDyLean.ProtocolProofs.EquationModel
import TamarinDyLean.ProtocolProofs.LinearStages
import TamarinDyLean.ProtocolProofs.AllocationSlots
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace GJMLocks.Response
open Tamarin.Semantics
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
abbrev E := deep.sig.equations
abbrev R := deep.protocolAndDeductionRules
abbrev C := MsgE FV PV E
abbrev M := Msg FV PV
abbrev Q := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev GS := GSubst FV PV
abbrev Exe := Execution FV PV E
abbrev Valid (ex : Exe) := ex.Valid deep.sig R
abbrev tick (i : Nat) := ((i + 1 : Nat) : Rat)
abbrev Fire (ex : Exe) (i : Nat) (r : Rule) (σ : GS) := Execution.Fired deep ex i r σ

open Classical

-- Reduce a root only when its pattern matches.
noncomputable def rewriteRoot (e : Equation) (m : M) : M :=
  if h : ∃ θ : Nat → M, m = e.lhs.inst θ then e.rhs.inst h.choose else m

noncomputable def reduce (f : FunctionSymbolName) (xs : List M) : M :=
  match f.text with
  | "fst" => rewriteRoot E[0] (.app f xs)
  | "snd" => rewriteRoot E[1] (.app f xs)
  | "adec_u" => rewriteRoot E[2] (.app f xs)
  | "checkpcs" => rewriteRoot E[4] (rewriteRoot E[3] (.app f xs))
  | "convertpcs" => rewriteRoot E[5] (.app f xs)
  | "verify_u" => rewriteRoot E[8] (.app f xs)
  | _ => .app f xs

noncomputable def model : EquationModel FV PV M := ⟨.fresh,.pub,reduce⟩
noncomputable abbrev norm := model.eval

theorem rewriteClass {e} (he : e ∈ E) (x : M) : Q (rewriteRoot e x) = Q x := by
  unfold rewriteRoot
  split
  · rename_i h
    conv => rhs; rw [h.choose_spec]
    exact (Msg.cls_eq_iff.mpr (EqE.inst he h.choose)).symm
  · rfl

theorem rootClass (f : FunctionSymbolName) (xs : List M) :
    Q (reduce f xs) = Q (.app f xs) := by
  unfold reduce
  split
  all_goals first | rfl | exact rewriteClass (List.getElem_mem ..) _ | exact (rewriteClass (List.getElem_mem ..) _).trans (rewriteClass (List.getElem_mem ..) _)

theorem classNorm (x : M) : Q (norm x) = Q x := by
  induction x using Msg.ind with
  | hfresh k => rfl
  | hpub p => rfl
  | happ f xs ih =>
    rw [norm, EquationModel.eval, EquationModel.evalList_eq_map]
    change Q (reduce f _) = _
    rw [rootClass]
    unfold Q
    rw [Msg.cls_app, Msg.cls_app f xs, List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

def atArg (i : Nat) : M → M
  | .app _ xs => xs.getD i (.pub "none".toUTF8)
  | x => x

def Determined (e : Equation) := ∀ α β : Nat → M,
  e.lhs.inst α = e.lhs.inst β → e.rhs.inst α = e.rhs.inst β

theorem matched (e : Equation) (d : Determined e) (α : Nat → M) :
    rewriteRoot e (e.lhs.inst α) = e.rhs.inst α := by
  unfold rewriteRoot
  split
  · rename_i h
    exact d _ _ h.choose_spec.symm
  · rename_i h
    exact (h ⟨α,rfl⟩).elim

theorem converted (α : Nat → M) : rewriteRoot E[5] (E[5].lhs.inst α) = E[5].rhs.inst α :=
  matched E[5] (fun _ _ h => congrArg (fun m => atArg 0 (atArg 1 m)) h) α

theorem respects : model.Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact matched E[0] (fun _ _ h => congrArg (fun m => atArg 0 (atArg 0 m)) h) (fun n => norm (σ n))
  · exact matched E[1] (fun _ _ h => congrArg (fun m => atArg 1 (atArg 0 m)) h) (fun n => norm (σ n))
  · exact matched E[2] (fun _ _ h => congrArg (fun m => atArg 0 (atArg 0 m)) h) (fun n => norm (σ n))
  · let α := fun n => norm (σ n)
    change rewriteRoot E[4] (rewriteRoot E[3] (E[3].lhs.inst α)) = E[3].rhs.inst α
    rw [matched E[3] (fun _ _ _ => rfl)]
    unfold rewriteRoot
    split <;> rfl
  · let α := fun n => norm (σ n)
    change rewriteRoot E[4] (rewriteRoot E[3] (E[4].lhs.inst α)) = E[4].rhs.inst α
    have skip : rewriteRoot E[3] (E[4].lhs.inst α) = E[4].lhs.inst α := by
      unfold rewriteRoot
      split
      · rename_i h
        have eq := congrArg (atArg 4) h.choose_spec
        exact absurd (Term.app.inj eq).1 (by decide)
      · rfl
    rw [skip]; exact matched E[4] (fun _ _ _ => rfl) α
  · exact converted (fun n => norm (σ n))
  · exact matched E[0] (fun _ _ h => congrArg (fun m => atArg 0 (atArg 0 m)) h) (fun n => norm (σ n))
  · exact matched E[1] (fun _ _ h => congrArg (fun m => atArg 1 (atArg 0 m)) h) (fun n => norm (σ n))
  · exact matched E[8] (fun _ _ h => congrArg (fun m => atArg 0 (atArg 0 m)) h) (fun n => norm (σ n))

noncomputable abbrev view := model.onClass respects
theorem reify (q : C) : Q (view q) = q := by
  induction q using Quotient.inductionOn with
  | _ x => exact classNorm x

abbrev raw (σ : GS) (s : String) (sort : MSort := .msg) := σ ⟨s,sort⟩
abbrev value (σ : GS) (s : String) (sort : MSort := .msg) := norm (raw σ s sort)
abbrev lit (x : String) : M := .pub x.toUTF8
abbrev Built (x : M) := x.Built deep.sig
abbrev Act (ex : Exe) (name : String) (xs : List M) (t : Rat) :=
  ex.trace.actionOccursAt ⟨name,false,xs.map Q⟩ t
abbrev col (n : Nat) (f : GFact FV PV E) := view (f.args.getD n (Q (lit "missing")))
abbrev actionArg (a n : Nat) (gr : GroundRuleInstance FV PV E) :=
  view ((gr.actions[a]?.map Fact.args).getD [] |>.getD n (Q (lit "missing")))

structure Run where
  ex : Exe
  valid : Valid ex
  adm : deep.IsAdmissibleTrace ex.trace
  θ : Valuation FV PV
  sorted : θ.RespectsSorts deep.sig

theorem clean : R.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by decide +kernel

theorem normalized {ex name i xs} (h : ex.trace.actionOccursAt (⟨name,false,xs⟩ : GFact FV PV E) i) :
    Act ex name (xs.map view) i := by
  have eq : (xs.map view).map Q = xs := by
    clear h; induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,List.map_cons,reify,ih]
  change ex.trace.actionOccursAt ⟨name,false,(xs.map view).map Q⟩ i
  rw [eq]; exact h

theorem sortedPub {H : Run} {i r σ} (f : Fire H.ex i r σ) (x : String) : ∃ p, value σ x .pub = .pub p := by
  obtain ⟨p,h⟩ := f.sorted ⟨x,.pub⟩
  unfold value raw; rw [h]; exact ⟨p,rfl⟩

end
end GJMLocks.Response
