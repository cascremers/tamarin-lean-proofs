import Distribution.examples.thesis_SvenHammann_POIDC.Pairwise_POIDC_H.ReplayModel
import TamarinDyLean.ProtocolProofs.QuotientApplication
import TamarinDyLean.ProtocolProofs.AllocationConclusion
import TamarinDyLean.ProtocolProofs.EquationModel
import TamarinDyLean.ProtocolProofs.FiringFresh
open Tamarin.Semantics
namespace Pairwise_POIDC_H.Login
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

-- Retain pair structure and the three private signature projections.
-- The two sorts of atoms remain distinct even modulo the equations.
inductive V where
  | name (p : PV)
  | nonce (x : FV)
  | pair (x y : V)
  | signed (m r k : V)
  | digest (data : V)
  | publicKey (k : V)
  | proof (data : V)
  | other (term : M)

/-- Reconstruct the represented message, including applications whose arguments
do not match a reduction equation. This preserves arbitrary quantified user IDs. -/
def message : V → M
  | .name p => .pub p
  | .nonce n => .fresh n
  | .pair a b => .app "pair" [message a,message b]
  | .signed m r k => .app "sign_u" [message m,message r,message k]
  | .digest a => .app "h" [message a]
  | .publicKey a => .app "pk" [message a]
  | .proof a => .app "zk_prove" [message a]
  | .other m => m

abbrev pseudonym (uid client : V) := V.digest (.pair uid client)
abbrev maskedSubject (uid client nonce : V) := V.digest (.pair (pseudonym uid client) nonce)
abbrev certified (p uid : V) := ∃ client nonce, p = .proof (maskedSubject uid client nonce)
abbrev yes := V.other (.app "true" [])

noncomputable def checkSubject (proof uid : V) : V := by
  classical
  exact if certified proof uid then yes else .other (.app "zk_verify" [message proof,message uid])

theorem acceptsSubject {p uid} (h : certified p uid) : checkSubject p uid = yes := by
  classical
  exact ite_eq_left h

theorem subjectOfCheck {p uid} (h : checkSubject p uid = yes) : certified p uid := by
  classical
  apply Classical.byContradiction
  intro no
  rw [checkSubject,ite_eq_right no] at h
  have eq := congrArg (fun t : M => match t with | .app f _ => f.text | _ => "") (V.other.inj h)
  exact (by decide : "zk_verify" ≠ "true") eq

noncomputable def observe (f : FunctionSymbolName) (xs : List V) : V :=
  match f.text,xs with
  | "h", [a] => .digest a
  | "pk", [k] => .publicKey k
  | "pair", [a,b] => .pair a b
  | "fst", [.pair a _] | "snd", [.pair _ a] => a
  | "sign_u", [m,r,k] => .signed m r k
  | "mangle", [.signed m _ k,r] => .signed m r k
  | "e1", [.signed x _ _] | "e2", [.signed _ x _] | "e3", [.signed _ _ x] => x
  | "zk_prove", [a] => .proof a
  | "zk_verify", [p,d] => checkSubject p d
  | _, _ => .other (.app f (xs.map message))

noncomputable def model : EquationModel FV PV V := ⟨V.nonce,V.name,observe⟩

theorem respects : model.Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact acceptsSubject ⟨_,_,rfl⟩

noncomputable abbrev view := model.onClass respects
private theorem representsApp (f : FunctionSymbolName) (xs : List V) :
    Q (message (observe f xs)) = Q (.app f (xs.map message)) := by
  unfold observe
  split <;> first | rfl | rename_i eq
  all_goals change f = _ at eq
  all_goals subst f
  all_goals try rfl
  all_goals try (apply Eq.symm; apply Msg.cls_eq_iff.mpr)
  · rename_i a b
    exact EqE.inst (List.getElem_mem (l := E) (n := 0) (by decide)) (fun i => if i = 0 then message a else message b)
  · rename_i a b
    exact EqE.inst (List.getElem_mem (l := E) (n := 1) (by decide)) (fun i => if i = 0 then message a else message b)
  · rename_i m r k x
    exact EqE.inst (List.getElem_mem (l := E) (n := 2) (by decide)) (fun i => match i with | 0 => message m | 1 => message r | 2 => message k | _ => message x)
  · rename_i m r k
    exact EqE.inst (List.getElem_mem (l := E) (n := 3) (by decide)) (fun i => match i with | 0 => message m | 1 => message r | _ => message k)
  · rename_i m r k
    exact EqE.inst (List.getElem_mem (l := E) (n := 4) (by decide)) (fun i => match i with | 0 => message m | 1 => message r | _ => message k)
  · rename_i m r k
    exact EqE.inst (List.getElem_mem (l := E) (n := 5) (by decide)) (fun i => match i with | 0 => message m | 1 => message r | _ => message k)

  · rename_i proof uid
    classical
    by_cases h : certified proof uid
    · obtain ⟨client,nonce,rfl⟩ := h
      rw [show checkSubject (.proof (maskedSubject uid client nonce)) uid = yes from acceptsSubject ⟨_,_,rfl⟩]
      exact EqE.inst (List.getElem_mem (l := E) (n := 6) (by decide))
        (fun i => match i with | 0 => message uid | 1 => message client | _ => message nonce)
    · rw [checkSubject,ite_eq_right h]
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

end Pairwise_POIDC_H.Login
