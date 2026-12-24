import Generated.Correspondence.Distribution.examples.accountability.Shared.SapicRWhoDunit
import TamarinDyLean.ProtocolProofs.IndexedBudget
import TamarinDyLean.ProtocolProofs.QuotientApplication
import TamarinDyLean.ProtocolProofs.AllocationConclusion
import TamarinDyLean.ProtocolProofs.EquationModel
import TamarinDyLean.ProtocolProofs.FiringFresh
open Tamarin.Semantics
namespace WhoDunit.Blame
abbrev R := deep.protocolAndDeductionRules
abbrev E := deep.sig.equations
abbrev M := Msg FV PV
abbrev C := MsgE FV PV E
abbrev Q := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev GS := GSubst FV PV
abbrev Exe := Execution FV PV E
abbrev Valid (ex : Exe) := ex.Valid deep.sig R
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

inductive V where
  | name (p : PV)
  | nonce (x : FV)
  | pair (a b : V)
  | privateKey (owner : V)
  | signed (m k : V)
  | pubKey (k : V)
  | other (term : M)

def message : V → M
  | .name p => .pub p
  | .nonce n => .fresh n
  | .pair a b => .app "pair" [message a,message b]
  | .privateKey a => .app "sk" [message a]
  | .signed m k => .app "sig" [message m,message k]
  | .pubKey k => .app "pk" [message k]
  | .other m => m

abbrev yes := V.other (.app "true" [])
noncomputable def check (s m key : V) : V := by
  classical
  exact if ∃ k, s = .signed m (.privateKey k) ∧ key = .pubKey (.privateKey k) then yes
    else .other (.app "verify_u" [message s,message m,message key])

theorem accepts (m k : V) : check (.signed m (.privateKey k)) m (.pubKey (.privateKey k)) = yes := by
  classical
  exact ite_eq_left ⟨k,rfl,rfl⟩

theorem verified {s m key : V} (h : check s m key = yes) :
    ∃ k, s = .signed m (.privateKey k) ∧ key = .pubKey (.privateKey k) := by
  classical
  apply Classical.byContradiction
  intro no
  rw [check,ite_eq_right no] at h
  have eq := congrArg (fun t : M => match t with | .app f _ => f.text | _ => "") (V.other.inj h)
  exact (by decide : "verify_u" ≠ "true") eq

noncomputable def observe (f : FunctionSymbolName) (xs : List V) : V :=
  match f.text,xs with
  | "pair", [a,b] => .pair a b
  | "fst", [.pair a _] | "snd", [.pair _ a] => a
  | "sk", [a] => .privateKey a
  | "extract", [.signed m (.privateKey _)] => m
  | "sig", [m,k] => .signed m k
  | "pk", [k] => .pubKey k
  | "verify_u", [s,m,k] => check s m k
  | _, _ => .other (.app f (xs.map message))

noncomputable def model : EquationModel FV PV V := ⟨V.nonce,V.name,observe⟩
theorem respects : model.Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact accepts _ _

noncomputable abbrev view := model.onClass respects
private theorem representsApp (f : FunctionSymbolName) (xs : List V) :
    Q (message (observe f xs)) = Q (.app f (xs.map message)) := by
  unfold observe
  split <;> first | rfl | rename_i eq
  all_goals change f = _ at eq
  all_goals subst f
  all_goals try rfl
  all_goals apply Eq.symm; apply Msg.cls_eq_iff.mpr
  · rename_i a b
    exact EqE.inst (List.getElem_mem (l := E) (n := 0) (by decide)) (fun i => if i = 0 then message a else message b)
  · rename_i a b
    exact EqE.inst (List.getElem_mem (l := E) (n := 1) (by decide)) (fun i => if i = 0 then message a else message b)
  · rename_i m k
    exact EqE.inst (List.getElem_mem (l := E) (n := 2) (by decide)) (fun i => if i = 0 then message m else message k)
  · rename_i s m key
    classical
    by_cases h : ∃ k, s = .signed m (.privateKey k) ∧ key = .pubKey (.privateKey k)
    · obtain ⟨k,rfl,rfl⟩ := h
      rw [accepts]
      exact EqE.inst (List.getElem_mem (l := E) (n := 5) (by decide))
        (fun i => if i = 0 then message m else message k)
    · rw [check,ite_eq_right h]
      exact EqE.refl _

abbrev lit (x : String) := V.name x.toUTF8
noncomputable abbrev v (m : M) := view (Q m)
theorem messageClass : ∀ m : M, Q (message (v m)) = Q m
  | .fresh _ | .pub _ => rfl
  | .var x => nomatch x
  | .app f xs => by
    change Q (message (observe f (model.evalList xs))) = Q (.app f xs)
    rw [representsApp, EquationModel.evalList_eq_map]
    apply TamarinDyLean.cls_app_congr f []
    simp only [List.map_map, List.map_eq_map_iff]
    intro x hx
    exact messageClass x
termination_by m => sizeOf m
decreasing_by have := List.sizeOf_lt_of_mem hx; simp_wf; omega

abbrev pub (σ : GS) (x : String) := σ ⟨x,.pub⟩
abbrev fresh (σ : GS) (x : String) := σ ⟨x,.fresh⟩
abbrev msg (σ : GS) (x : String) := σ ⟨x,.msg⟩
noncomputable abbrev P (σ : GS) (x : String) := v (pub σ x)
noncomputable abbrev F (σ : GS) (x : String) := v (fresh σ x)
noncomputable abbrev X (σ : GS) (x : String) := v (msg σ x)
abbrev tick (i : Nat) := ((i+1 : Nat) : Rat)
abbrev Fired (ex : Exe) (i : Nat) (r : Rule) (σ : GS) := Execution.Fired deep ex i r σ
theorem later {i j : Nat} (h : i < j) : tick i < tick j := by unfold tick; exact_mod_cast Nat.succ_lt_succ h

theorem clean : R.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by decide +kernel


theorem equalClass {a b : M} (h : v a = v b) : Q a = Q b := by
  rw [← messageClass a,← messageClass b,h]

end WhoDunit.Blame
