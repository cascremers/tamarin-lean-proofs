import Distribution.examples.sapic.export.States.scytl_voting_system.ScytlEntry
import TamarinDyLean.ProtocolProofs.EquationModel

namespace Scytl_Voting_System.Safety.Check
open Tamarin.Semantics
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
open Classical

abbrev key (x : M) : M := .app "sk" [x]
abbrev pkey (x : M) : M := .app "pub" [x]
abbrev honest (x : M) : M := .app "honest" [x]
abbrev auth (x : M) : M := .app "cc" [x]
abbrev vote (x : M) : M := .app "v" [x]
abbrev weight (k x : M) : M := .app "w" [k,x]
abbrev code (k x : M) : M := .app "f" [k,x]
abbrev signed (k x : M) : M := .app "sign_u" [k,x]
abbrev cut (x : M) : M := .app "cut" [x]
abbrev cipher (p x r : M) : M := .app "enc" [p,.app "phi" [x],r]
abbrev proof (p k c ec w r : M) : M := .app "zkp" [p,pkey k,c,ec,w,r,k]
abbrev yes : M := .app "true" []

abbrev ValidCut (p k x r ec : M) :=
  ec = weight k (cut (cipher p x r)) ∨ ec = cut (cipher p (weight k x) r)

def Accepts (args : List M) := ∃ p k x r ec ec',
  args = [p, pkey k, cipher p x r, ec, weight k x,
    proof p k (cipher p x r) ec' (weight k x) r] ∧ ValidCut p k x r ec ∧ ValidCut p k x r ec'

-- A root reduction for each of the equations, including all four choices
-- of the cut term in the ballot and in its proof.
noncomputable def reduce (f : FunctionSymbolName) (xs : List M) : M :=
  match f.text, xs with
  | "fst", [.app "pair" [a,_]] | "snd", [.app "pair" [_,a]] => a
  | "check", [.app "pub" [k],.app "sign_u" [k',x]] => if k = k' then x else .app f xs
  | "dec", [k,.app "enc" [.app "pub" [k'],x,_]] => if k = k' then x else .app f xs
  | "get_id", [.app "pub" [.app "sk" [x]]] => x
  | "get_message", [.app "sign_u" [_,x]] => x
  | "get_w", [.app "w" [k,x],k'] => if k = k' then x else .app f xs
  | "pk", [x] => pkey (key x)
  | "verifE", [p,.app "enc" [p',_,_]] => if p = p' then yes else .app f xs
  | "verifP", xs => if Accepts xs then yes else .app f xs
  | "verifS", [.app "pub" [k],x,.app "sign_u" [k',x']] =>
      if k = k' ∧ x = x' then yes else .app f xs
  | _, _ => .app f xs

noncomputable def normal : EquationModel FV PV M := ⟨.fresh,.pub,reduce⟩
noncomputable abbrev norm := normal.eval

theorem respects : normal.Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],
    E[10],E[11],E[12],E[13],E[14],E[15]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | change @ite M _ _ _ _ = _
  all_goals try exact if_pos rfl
  all_goals try (apply if_pos; constructor <;> rfl)
  all_goals
    apply if_pos
    refine ⟨norm (σ 0),norm (σ 1),norm (σ 2),norm (σ 3),_,_,rfl,?_,?_⟩
    all_goals first | exact .inl rfl | exact .inr rfl

noncomputable abbrev view := normal.onClass respects

theorem rootClass (f : FunctionSymbolName) (xs : List M) :
    Q (reduce f xs) = Q (.app f xs) := by
  unfold reduce
  split
  all_goals try split
  all_goals try rfl
  all_goals
    unfold FunctionSymbolName.text at *
    subst f
    apply Eq.symm
    apply Msg.cls_eq_iff.mpr
  · rename_i x y
    exact EqE.inst (show E[0] ∈ E from List.getElem_mem ..) (fun i => [x,y].getD i x)
  · rename_i x y
    exact EqE.inst (show E[1] ∈ E from List.getElem_mem ..) (fun i => [x,y].getD i x)
  · rename_i k k' x h
    subst k'
    exact EqE.inst (show E[2] ∈ E from List.getElem_mem ..) (fun i => [k,x].getD i x)
  · rename_i k k' x r h
    subst k'
    exact EqE.inst (show E[3] ∈ E from List.getElem_mem ..) (fun i => [k,x,r].getD i x)
  · rename_i x
    exact EqE.inst (show E[5] ∈ E from List.getElem_mem ..) (fun _ => x)
  · rename_i k x
    exact EqE.inst (show E[6] ∈ E from List.getElem_mem ..) (fun i => [k,x].getD i x)
  · rename_i k x k' h
    subst k'
    exact EqE.inst (show E[7] ∈ E from List.getElem_mem ..) (fun i => [k,x].getD i x)
  · rename_i x
    exact EqE.inst (show E[8] ∈ E from List.getElem_mem ..) (fun _ => x)
  · rename_i p p' x r h
    subst p'
    exact EqE.inst (show E[10] ∈ E from List.getElem_mem ..) (fun i => [p,x,r].getD i x)
  · rename_i h
    obtain ⟨p,k,x,r,a,b,rfl,ha,hb⟩ := h
    let θ := fun i => [p,k,x,r].getD i x
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact EqE.inst (show E[14] ∈ E from List.getElem_mem ..) θ
    · exact EqE.inst (show E[13] ∈ E from List.getElem_mem ..) θ
    · exact EqE.inst (show E[12] ∈ E from List.getElem_mem ..) θ
    · exact EqE.inst (show E[11] ∈ E from List.getElem_mem ..) θ
  · rename_i k x k' x' h
    obtain ⟨rfl,rfl⟩ := h
    exact EqE.inst (show E[15] ∈ E from List.getElem_mem ..) (fun i => [k,x].getD i x)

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

abbrev Built (x : M) := x.Built deep.sig

theorem sub {f : FunctionSymbolName} {xs : List M} (h : Built (.app f xs)) :
    ∀ x ∈ xs, Built x := by
  cases h with
  | app _ _ _ all => exact all
  | nat _ n _ => contradiction

theorem unary {x : M} (f : FunctionSymbolName) (h : deep.sig.hasSym f 1 = true)
    (hx : Built x) : Built (.app f [x]) :=
  .app _ _ h (by intro a ha; obtain rfl := List.mem_singleton.mp ha; exact hx)

theorem yesBuilt : Built yes := .app _ _ rfl (by simp)

theorem reducedBuilt {f : FunctionSymbolName} {xs : List M} (h : Built (.app f xs)) :
    Built (reduce f xs) := by
  unfold reduce
  split
  all_goals try split
  all_goals try exact h
  all_goals try exact yesBuilt
  all_goals try exact sub (sub h _ (.head _)) _ (.head _)
  all_goals try exact sub (sub h _ (.head _)) _ (.tail _ (.head _))
  all_goals try exact sub (sub h _ (.tail _ (.head _))) _ (.tail _ (.head _))
  · exact sub (sub (sub h _ (.head _)) _ (.head _)) _ (.head _)
  · exact unary "pub" rfl (unary "sk" rfl (sub h _ (.head _)))

theorem normBuilt {x : M} (h : Built x) : Built (norm x) := by
  induction x using Msg.ind with
  | hfresh k => exact .fresh _
  | hpub p => exact .pub _
  | happ f xs ih =>
    rw [norm, EquationModel.eval, EquationModel.evalList_eq_map]
    apply reducedBuilt
    cases h with
    | nat _ n _ => contradiction
    | app _ _ sym all =>
      refine .app _ _ (by rw [List.length_map]; exact sym) ?_
      intro y hy
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
      exact ih a ha (all a ha)

end Scytl_Voting_System.Safety.Check
