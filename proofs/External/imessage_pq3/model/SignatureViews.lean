import External.imessage_pq3.model.SessionEvents
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.BranchingOrigins

namespace iMessagePQ3.SignatureViews
open Tamarin.Semantics GroundExecution Exposure BranchingViews SessionIndex
open SessionEvents (T R Q row)
open ConstructorOccurrence (Guard Site)
set_option maxHeartbeats 2000000
abbrev M := Msg FV PV
abbrev Exe := Execution FV PV E
abbrev rules := T.protocolAndDeductionRules ++ [freshRule]
abbrev pk (x : M) : M := .app "pk" [x]
abbrev lit (s : String) : M := .pub s.toUTF8
abbrev pair (x y : M) : M := .app "pair" [x,y]
abbrev pub (σ : GSubst FV PV) (x : String) := σ ⟨x,.pub⟩
abbrev msg (σ : GSubst FV PV) (x : String) := σ ⟨x,.msg⟩
abbrev fr (σ : GSubst FV PV) (x : String) := σ ⟨x,.fresh⟩
abbrev field {f h : GFact FV PV E} (eq : f = h) (i : Nat) := congrArg (fun (a : GFact FV PV E) => a.args[i]?) eq

private def primary (f : FunctionSymbolName) : ArgumentView :=
  match f.text with
  | "concat" | "prefix" | "suffix" | "encap" | "decap" | "Just" | "unjust" => .arg 0
  | _ => .primitive (operation f)

def alternatives (f : FunctionSymbolName) : List ArgumentView :=
  if f.text = "default" then [.arg 0,.arg 1] else [primary f]

noncomputable def ops : Operations E := by
  classical
  refine ⟨alternatives,fun f xs => if f.text = "default" then
    (if xs[0]? = some SessionEvents.noneKey then .arg 1 else .arg 0) else primary f,?_⟩
  intro f xs
  simp only [alternatives]
  split <;> first | split <;> simp | simp

inductive Focus where | identity | signature | derivation | chainHalf
def Focus.name : Focus → Option String | .identity => none | .signature => some "sign" | .derivation => some "hkdf" | .chainHalf => some "suffix"

theorem pickJust (x : M) (y : Q) : ops.choose "default" [cls (.app "Just" [x]),y] = .arg 0 := by
  classical
  have ne : cls (.app "Just" [x]) ≠ SessionEvents.noneKey := Ne.symm (SessionEvents.none_ne_just x)
  simp [ops,ne]
theorem pickNone (y : Q) : ops.choose "default" [SessionEvents.noneKey,y] = .arg 1 := by
  classical
  simp [ops,SessionEvents.noneKey]

theorem naturalClear (k : Focus) (g : Guard E) (atoms : FV → Bits) (x : M) (h : x.IsNat) :
    ((model ops k.name g atoms).eval x).2 = clear := by
  cases h <;> cases k <;> rfl

private theorem defaultJust (k : Focus) (g : Guard E) (atoms : FV → Bits) (x y : M) :
    ((model ops k.name g atoms).eval (.app "default" [.app "Just" [x],y])).2 = ((model ops k.name g atoms).eval x).2 := by
  rw [projected _ _ _ _ _ _ (by cases k <;> decide)]
  simp only [List.map_cons,List.map_nil,pickJust]
  cases k <;> rfl
private theorem defaultNone (k : Focus) (g : Guard E) (atoms : FV → Bits) (y : M) :
    ((model ops k.name g atoms).eval (.app "default" [.app "None" [],y])).2 = ((model ops k.name g atoms).eval y).2 := by
  rw [projected _ _ _ _ _ _ (by cases k <;> decide)]
  change (ops.choose "default" [SessionEvents.noneKey,cls y]).run _ = _
  rw [pickNone]
  rfl

theorem laws (k : Focus) (g : Guard E) (atoms : FV → Bits) : (model ops k.name g atoms).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [payload,payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12],E[13],E[14],E[15],E[16],E[17]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact defaultJust k g atoms _ _ | exact defaultNone k g atoms _ | skip
    all_goals cases k
    all_goals first
      | rfl
      | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
      | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
      | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_comm ..
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..


def sortedSite (_ : Rule) : Site → Bool | .variable v => v.sort != .msg | _ => false

theorem sortedClear (k : Focus) (g : Guard E) {ex : Exe} {r i σ} (fire : Execution.Fired T ex i r σ)
    (s : Site) (skip : sortedSite r s = true) : value ops k.name g (fun _ => clear) σ s = clear := by
  cases s with
  | application => contradiction
  | «variable» v =>
    change ((model ops k.name g (fun _ => clear)).eval (σ v)).2 = clear
    have sort := fire.sorted v
    cases hv : v.sort <;> rw [hv] at sort
    all_goals first
      | obtain ⟨_,raw⟩ := sort; rw [raw]; rfl
      | exact naturalClear k _ _ _ sort
      | simp [sortedSite,hv] at skip

end iMessagePQ3.SignatureViews
