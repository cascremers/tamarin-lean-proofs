import Generated.Correspondence.Distribution.examples.accountability.masters_thesis_morio.OCSPS.Theory
import TamarinDyLean.ProtocolProofs.ConstructorFields
import TamarinDyLean.ProtocolProofs.LocalStateHistory
import TamarinDyLean.ProtocolProofs.TupleTags

namespace OCSPS.Accountability
open Tamarin.Semantics ConstructorOccurrence
open Classical
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
abbrev E := deep.sig.equations
abbrev C := MsgE FV PV E
abbrev M := Msg FV PV
abbrev Q := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev GS := GSubst FV PV
abbrev fv (s : String) : Var := ⟨s,.fresh⟩
abbrev mv (s : String) : Var := ⟨s,.msg⟩
abbrev pv (s : String) : Var := ⟨s,.pub⟩
abbrev F (σ : GS) (s : String) := σ (fv s)
abbrev V (σ : GS) (s : String) := σ (mv s)
abbrev P (σ : GS) (s : String) := σ (pv s)
abbrev lit (x : String) : M := .pub x.toUTF8
abbrev pair (x y : M) : M := .app "pair" [x,y]
abbrev sk (x : M) : M := .app "sk" [x]
abbrev pk (x : M) : M := .app "pk" [x]
abbrev ident (x : M) : M := .app "id" [x]
abbrev extract (x : M) : M := .app "extract" [x]
abbrev sign (x y : M) : M := .app "sig" [x,y]
abbrev certificate (x : M) := sign (pk (sk x)) (sk (lit "CA"))
abbrev truth : M := .app "true" []
abbrev body (key cert status time : M) := pair key (pair cert (pair status time))
abbrev role (x tag : M) := pair (lit "roles") (pair x tag)
abbrev entry (x : M) := pair (lit "cert_status") x
abbrev R := deep.protocolAndDeductionRules
abbrev rules := R ++ [freshRule]
abbrev Exe := Execution FV PV E
abbrev Fire (ex : Exe) := Execution.Fired deep ex
abbrev Valid (ex : Exe) := ex.Valid deep.sig R
abbrev row (s : String) (xs : List C) : GFact FV PV E := ⟨s,false,xs⟩
abbrev tick (i : Nat) := ((i+1 : Nat) : Rat)
abbrev ruleAt := CausalPredecessor.LocalStateHistory.ruleAt deep
abbrev noFact := CausalPredecessor.LocalStateHistory.noFact
abbrev arg0 := CausalPredecessor.LocalStateHistory.input deep
abbrev conc0 := CausalPredecessor.LocalStateHistory.output deep
abbrev act0 (r : Nat) := (ruleAt r).actions.getD 0 noFact
abbrev TArg (r i : Nat) := (act0 r).args.getD i (.pub "")
abbrev field (i : Nat) (f : GFact FV PV E) := f.args[i]?.getD (Q (lit "missing"))

def keyMark : Pattern := { name := "sk", retained := some (.arg 0), views := fun f =>
  match f.text with
  | "pk" => some (.projectArg true 0)
  | "id" | "sig" | "extract" => some (.arg 0)
  | _ => none }
def sigMark : Pattern := { name := "sig", retained := some (.arg 0), views := fun f =>
  match f.text with
  | "extract" => some (.projectArg true 0)
  | "id" | "pk" | "sk" => some (.arg 0)
  | _ => none }

theorem laws (symbol : Pattern) (which : symbol = keyMark ∨ symbol = sigMark) (g : Guard E) : (model symbol g).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [payload,payload]; exact Msg.cls_eq_iff.mpr (.inst he σ)
  · repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
    all_goals rcases which with rfl|rfl <;> rfl

def columns : Exposure.Columns := (rules.flatMap (fun r => r.premises ++ r.conclusions)).map
  (fun f => (f.name,f.args.zipIdx.filterMap (fun (t,i) => match t with
    | .var v => if ["is_r.1","is_r.2","is_r.3"].contains v.name then none else some i
    | _ => some i))) |>.eraseDups
def sites (s : Pattern) (n : Nat) := (obligations s columns [ruleAt n]).filterMap (fun (_,entry) => match entry with
  | .application xs => some xs | _ => none)
abbrev site (s : Pattern) (n : Nat) := (ruleAt n,Site.application ((sites s n).getD 0 []))

/-- The extra observation decodes a successful verification into a signing
identity, the signature payload and their original message classes. -/
def Verifies (s m k : C) := ∃ x d : M, s = Q (sign x (sk d)) ∧ m = Q x ∧ k = Q (pk (sk d))
def auth : EquationModel FV PV (C × Exposure.Bits) :=
  ⟨fun n => (Q (.fresh n),Exposure.clear),fun x => (Q (.pub x),Exposure.clear),fun f xs =>
    (MsgE.applySym f (xs.map Prod.fst),
      match f.text,xs with
      | "true",[] => fun _ => true
      | "verify_u",[s,m,k] => fun _ => decide (Verifies s.1 m.1 k.1)
      | "id",x::_ | "pk",x::_ | "sk",x::_ | "sig",x::_ | "extract",x::_ => x.2
      | _,_ => (Exposure.operation f).run (xs.map Prod.snd))⟩

theorem original (x : M) : (auth.eval x).1 = Q x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    change _ = Msg.cls E (.app f xs)
    rw [Msg.cls_app]
    change MsgE.applySym f ((auth.evalList xs).map Prod.fst) = _
    rw [EquationModel.evalList_eq_map,List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)
theorem authSound : auth.Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [original,original]; exact Msg.cls_eq_iff.mpr (.inst he σ)
  · repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
    all_goals first | rfl
                    | funext p
                      change decide (Verifies (auth.eval (sign _ (sk _))).1 (auth.eval _).1 (auth.eval (pk (sk _))).1) = true
                      rw [original,original,original]
                      exact decide_eq_true ⟨_,_,rfl,rfl,rfl⟩

theorem verified {s m k : M} (h : Q (.app "verify_u" [s,m,k]) = Q truth) : Verifies (Q s) (Q m) (Q k) := by
  have yes := congrFun (congrArg Prod.snd (auth.sound authSound (Msg.cls_eq_iff.mp h))) []
  change decide (Verifies (auth.eval s).1 (auth.eval m).1 (auth.eval k).1) = true at yes
  simpa only [original,decide_eq_true_eq] using yes

theorem pairParts {a b x y : M} (eq : Q (pair a b) = Q (pair x y)) : Q a = Q x ∧ Q b = Q y := by
  have left := congrArg (fun q : C => MsgE.applySym "fst" [q]) eq
  have right := congrArg (fun q : C => MsgE.applySym "snd" [q]) eq
  rw [TupleTags.left_pair (by exact .head _),TupleTags.left_pair (by exact .head _)] at left
  rw [TupleTags.right_pair (by exact .tail _ (.head _)),TupleTags.right_pair (by exact .tail _ (.head _))] at right
  exact ⟨left,right⟩
theorem unary {x y : M} (f : FunctionSymbolName) (h : Q x = Q y) : Q (.app f [x]) = Q (.app f [y]) := by
  change Msg.cls E (.app f [x]) = Msg.cls E (.app f [y])
  rw [Msg.cls_app,Msg.cls_app]; simp only [List.map_cons,List.map_nil,h]

theorem owner (x : M) : Q (ident (pk (sk x))) = Q x := by
  exact Msg.cls_eq_iff.mpr (.inst (show E[4] ∈ E from List.getElem_mem ..) (fun _ => x))
theorem message (x d : M) : Q (extract (sign x (sk d))) = Q x := by
  exact Msg.cls_eq_iff.mpr (.inst (show E[2] ∈ E from List.getElem_mem ..) (fun i => if i = 0 then x else d))
theorem certOwner (x : M) : Q (ident (extract (certificate x))) = Q x :=
  (unary "id" (message (pk (sk x)) (lit "CA"))).trans (owner x)

end
end OCSPS.Accountability
