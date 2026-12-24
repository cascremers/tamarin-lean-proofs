import Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.Theory
import TamarinDyLean.ProtocolProofs.ConstructorVerification
import TamarinDyLean.ProtocolProofs.AllocationCheck
import TamarinDyLean.ProtocolProofs.ExposureBefore
import TamarinDyLean.ProtocolProofs.StateProvenance
import TamarinDyLean.ProtocolProofs.TupleTags
import TamarinDyLean.ProtocolProofs.DHObservation

namespace edhoc.Authentication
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
abbrev F (σ : GS) (s : String) := σ (fv s)
abbrev V (σ : GS) (s : String) := σ (mv s)
abbrev lit (x : String) : M := .pub x.toUTF8
abbrev pk (x : M) : M := .app "pk" [x]
abbrev hash (x : M) : M := .app "hash" [x]
abbrev pair (x y : M) : M := .app "pair" [x,y]
abbrev share (s : M) : M := .app "exp" [lit "g",s]
abbrev R := deep.protocolAndDeductionRules
abbrev rules := R ++ [freshRule]
abbrev Exe := Execution FV PV E
abbrev Fire (ex : Exe) := Execution.Fired deep ex
abbrev Valid (ex : Exe) := ex.Valid deep.sig R
abbrev row (s : String) (xs : List C) : GFact FV PV E := ⟨s,false,xs⟩
abbrev tick (i : Nat) := ((i+1 : Nat) : Rat)
abbrev ruleAt (n : Nat) := R.getD n freshRule
abbrev noFact : Fact TheoryTerm := ⟨"",false,[]⟩
abbrev arg0 (r : Nat) := (ruleAt r).premises.getD 0 noFact
abbrev conc0 (r : Nat) := (ruleAt r).conclusions.getD 0 noFact
abbrev act0 (r : Nat) := (ruleAt r).actions.getD 0 noFact
abbrev field (i : Nat) (f : GFact FV PV E) := f.args[i]?.getD (Q (lit "missing"))
abbrev eventArg (r i : Nat) := (act0 r).args.getD i (.pub "")
abbrev ground (r i : Nat) (σ : GS) := Q ((eventArg r i).inst σ)
abbrev cipher : Pattern := { name := "senc", retained := some (.arg 0), views := fun f => if f.text == "sdec" then some (.project true (.arg 0)) else none }
abbrev signer : Pattern := "sign"
abbrev expander : Pattern := "hkdfexpand"
abbrev hasher : Pattern := "hash"
abbrev publicKey : Pattern := "pk"

theorem exposureOK (n : FV) : (Exposure.model n).Respects E := by
  intro e he σ
  repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
  all_goals first | rfl | exact funext (fun p => (Bool.xor_assoc ..).symm) | exact funext (fun p => Bool.xor_comm ..) |
    exact funext (fun p => Bool.xor_self ..) | exact funext (fun p => Bool.xor_false ..)

theorem constructorOK (sym : Pattern) (kind : sym = signer ∨ sym = cipher ∨ sym = publicKey ∨ sym = expander ∨ sym = hasher)
    (g : Guard E) : (model sym g).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [payload,payload]; exact Msg.cls_eq_iff.mpr (.inst he σ)
  · repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
    all_goals rcases kind with rfl|rfl|rfl|rfl|rfl
    all_goals first | rfl | exact funext (fun p => (Bool.xor_assoc ..).symm) | exact funext (fun p => Bool.xor_comm ..) |
      exact funext (fun p => Bool.xor_self ..) | exact funext (fun p => Bool.xor_false ..)

theorem pairParts {a b x y : M} (eq : Q (pair a b) = Q (pair x y)) : Q a = Q x ∧ Q b = Q y := by
  have left := congrArg (fun q : C => MsgE.applySym "fst" [q]) eq
  have right := congrArg (fun q : C => MsgE.applySym "snd" [q]) eq
  rw [TupleTags.left_pair (by exact .head _),TupleTags.left_pair (by exact .head _)] at left
  rw [TupleTags.right_pair (by exact .tail _ (.head _)),TupleTags.right_pair (by exact .tail _ (.head _))] at right
  exact ⟨left,right⟩

theorem pkInjective {x y : M} (eq : Q (pk x) = Q (pk y)) : Q x = Q y :=
  (List.cons.inj (application_fields publicKey [x] [y] (constructorOK _ (.inr (.inr (.inl rfl))) _) eq)).1

theorem pkCong {x y : M} (h : Q x = Q y) : Q (pk x) = Q (pk y) := by
  change Msg.cls E (.app "pk" [x]) = Msg.cls E (.app "pk" [y])
  rw [Msg.cls_app,Msg.cls_app]; simp only [List.map_cons,List.map_nil,h]

def columns : Exposure.Columns := (rules.flatMap (fun r => r.premises ++ r.conclusions)).map
  (fun f => (f.name,List.range f.args.length)) |>.eraseDups

def sites (sym : Pattern) (n : Nat) := (obligations sym columns [ruleAt n]).filterMap (fun (_,s) => match s with
  | .application xs => some xs | _ => none)
abbrev originSite (sym : Pattern) (n s : Nat) := (ruleAt n,Site.application ((sites sym n).getD s []))

theorem restrictedEquality {ex i σ} (n : Nat) (member : n ∈ [32,48,68,82]) (valid : Valid ex)
    (fire : Fire ex i (ruleAt n) σ) (adm : deep.IsAdmissibleTrace ex.trace) (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) :
    ground n 0 σ = ground n 1 σ := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  have built (j : Nat) (hj : j < 2) : ((eventArg n j).inst σ).Built deep.sig := by
    apply deep.built_term (by intro h; contradiction) fire.sorted
    match j,hj with | 0,_ | 1,_ => rcases member with rfl|rfl|rfl|rfl <;> decide +kernel
  have seen := (fire.firingAt valid).action (act0 n) (by rcases member with rfl|rfl|rfl|rfl <;> exact .head _)
  have eq := adm.2 deep.restrictions[0] (.head _) θ sorts (tick i) _ (built 0 (by decide)) _ (built 1 (by decide))
  apply Msg.cls_eq_iff.mpr
  rcases member with rfl|rfl|rfl|rfl <;> exact eq seen

end
end edhoc.Authentication
