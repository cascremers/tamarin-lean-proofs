import Distribution.examples.asiaccs20_eccDAA.CERTIFY.TPM_DAA_JoinCertify_with_fix_noBSN.ReplayModel
import TamarinDyLean.ProtocolProofs.EquationModel
import TamarinDyLean.ProtocolProofs.LinearStages
import TamarinDyLean.ProtocolProofs.QuotientApplication
import TamarinDyLean.ProtocolProofs.RegisteredBudget

namespace TPM_DAA_JoinCertify_with_fix_noBSN.Unforgeable
open Tamarin.Semantics
set_option maxHeartbeats 15000000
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

-- Each left-hand side has a distinct root. Instantiate only the equation
-- for that symbol, leaving nonmatching applications unchanged.
noncomputable def rewriteRoot (e : Equation) (m : M) : M :=
  if h : ∃ θ : Nat → M, m = e.lhs.inst θ then e.rhs.inst h.choose else m

noncomputable def reduce (f : FunctionSymbolName) (xs : List M) : M :=
  match f.text with
  | "fst" => rewriteRoot E[0] (.app f xs)
  | "snd" => rewriteRoot E[1] (.app f xs)
  | "adec" => rewriteRoot E[2] (.app f xs)
  | "sdec" => rewriteRoot E[3] (.app f xs)
  | "calcE" => rewriteRoot E[4] (.app f xs)
  | "calcRB" => rewriteRoot E[5] (.app f xs)
  | "calcRD" => rewriteRoot E[6] (.app f xs)
  | "calcL_J_cert" => rewriteRoot E[7] (.app f xs)
  | "calcE_S_cert" => rewriteRoot E[8] (.app f xs)
  | "verifyCre1" => rewriteRoot E[9] (.app f xs)
  | "verifyCre2" => rewriteRoot E[10] (.app f xs)
  | "verifyCre3" => rewriteRoot E[11] (.app f xs)
  | "verifyCre4" => rewriteRoot E[12] (.app f xs)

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
  all_goals first | rfl | exact rewriteClass (List.getElem_mem ..) _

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

theorem determines0 : Determined E[0] := by
  intro α β h
  have h0 : α 0 = β 0 := congrArg (fun m => atArg 0 ( atArg 0 (m))) h
  change α 0 = β 0
  rw [h0]

theorem determines1 : Determined E[1] := by
  intro α β h
  have h1 : α 1 = β 1 := congrArg (fun m => atArg 1 ( atArg 0 (m))) h
  change α 1 = β 1
  rw [h1]

theorem determines2 : Determined E[2] := by
  intro α β h
  have h0 : α 0 = β 0 := congrArg (fun m => atArg 0 ( atArg 0 (m))) h
  change α 0 = β 0
  rw [h0]

theorem determines3 : Determined E[3] := by
  intro α β h
  have h0 : α 0 = β 0 := congrArg (fun m => atArg 0 ( atArg 0 (m))) h
  change α 0 = β 0
  rw [h0]

theorem determines4 : Determined E[4] := by
  intro α β h
  have h0 : α 0 = β 0 := congrArg (fun m => atArg 0 ( atArg 0 ( atArg 0 ( atArg 0 (m))))) h
  have h2 : α 2 = β 2 := congrArg (fun m => atArg 1 ( atArg 0 ( atArg 0 (m)))) h
  change Term.app "E" [α 0,α 2] = Term.app "E" [β 0,β 2]
  rw [h0,h2]

theorem determines5 : Determined E[5] := by
  intro α β h
  have h0 : α 0 = β 0 := congrArg (fun m => atArg 0 ( atArg 0 ( atArg 0 ( atArg 0 (m))))) h
  have h3 : α 3 = β 3 := congrArg (fun m => atArg 1 ( atArg 0 ( atArg 0 (m)))) h
  change Term.app "RB" [α 0,α 3] = Term.app "RB" [β 0,β 3]
  rw [h0,h3]

theorem determines6 : Determined E[6] := by
  intro α β h
  have h0 : α 0 = β 0 := congrArg (fun m => atArg 0 ( atArg 0 ( atArg 0 ( atArg 0 (m))))) h
  have h4 : α 4 = β 4 := congrArg (fun m => atArg 0 ( atArg 1 ( atArg 0 ( atArg 0 (m))))) h
  have h3 : α 3 = β 3 := congrArg (fun m => atArg 1 ( atArg 1 ( atArg 0 ( atArg 0 (m))))) h
  change Term.app "RD" [α 0,Term.app "multp" [α 4,α 3]] = Term.app "RD" [β 0,Term.app "multp" [β 4,β 3]]
  rw [h0,h4,h3]

theorem determines7 : Determined E[7] := by
  intro α β h
  have h0 : α 0 = β 0 := congrArg (fun m => atArg 0 ( atArg 0 (m))) h
  have h3 : α 3 = β 3 := congrArg (fun m => atArg 0 ( atArg 1 ( atArg 1 (m)))) h
  change Term.app "L_J" [α 0,Term.app "PointG1" [Term.app "H_p" [Term.app "F1" [α 3]],Term.app "F2" [α 3]]] = Term.app "L_J" [β 0,Term.app "PointG1" [Term.app "H_p" [Term.app "F1" [β 3]],Term.app "F2" [β 3]]]
  rw [h0,h3]

theorem determines8 : Determined E[8] := by
  intro α β h
  have h0 : α 0 = β 0 := congrArg (fun m => atArg 0 ( atArg 0 (m))) h
  have h6 : α 6 = β 6 := congrArg (fun m => atArg 0 ( atArg 1 (m))) h
  have h7 : α 7 = β 7 := congrArg (fun m => atArg 0 ( atArg 1 ( atArg 1 (m)))) h
  have h8 : α 8 = β 8 := congrArg (fun m => atArg 0 ( atArg 1 ( atArg 1 ( atArg 1 (m))))) h
  have h9 : α 9 = β 9 := congrArg (fun m => atArg 1 ( atArg 1 ( atArg 1 ( atArg 1 (m))))) h
  change Term.app "E_S" [α 0,Term.app "multp" [α 6,Term.app "multp" [α 7,Term.app "multp" [α 8,α 9]]]] = Term.app "E_S" [β 0,Term.app "multp" [β 6,Term.app "multp" [β 7,Term.app "multp" [β 8,β 9]]]]
  rw [h0,h6,h7,h8,h9]

theorem determines9 : Determined E[9] := by
  intro α β h
  rfl

theorem determines10 : Determined E[10] := by
  intro α β h
  rfl

theorem determines11 : Determined E[11] := by
  intro α β h
  rfl

theorem determines12 : Determined E[12] := by
  intro α β h
  rfl

theorem respects : model.Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact matched E[0] determines0 (fun n => norm (σ n))
  · exact matched E[1] determines1 (fun n => norm (σ n))
  · exact matched E[2] determines2 (fun n => norm (σ n))
  · exact matched E[3] determines3 (fun n => norm (σ n))
  · exact matched E[4] determines4 (fun n => norm (σ n))
  · exact matched E[5] determines5 (fun n => norm (σ n))
  · exact matched E[6] determines6 (fun n => norm (σ n))
  · exact matched E[7] determines7 (fun n => norm (σ n))
  · exact matched E[8] determines8 (fun n => norm (σ n))
  · exact matched E[9] determines9 (fun n => norm (σ n))
  · exact matched E[10] determines10 (fun n => norm (σ n))
  · exact matched E[11] determines11 (fun n => norm (σ n))
  · exact matched E[12] determines12 (fun n => norm (σ n))

noncomputable abbrev view := model.onClass respects
theorem reify (q : C) : Q (view q) = q := by
  induction q using Quotient.inductionOn with
  | _ x => exact classNorm x

end TPM_DAA_JoinCertify_with_fix_noBSN.Unforgeable
