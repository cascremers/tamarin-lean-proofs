import External.imessage_pq3.model.DerivedKnowledge

namespace iMessagePQ3.RatchetProjection
open Tamarin.Semantics GroundExecution Exposure BranchingViews SessionIndex SignatureViews
open SessionEvents (T R Q)
open ConstructorOccurrence (Site Guard exactArgs)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

/-- Select one of the two projections of a split ratchet seed. -/
inductive Half where | root | chain
private def Half.index : Half → Nat | .root => 0 | .chain => 1
private def Half.hidden : Half → String | .root => "suffix" | .chain => "prefix"
def choices (side : Half) (f : FunctionSymbolName) : List ArgumentView :=
  if f.text = "concat" then [.arg side.index] else if f.text = side.hidden then [.primitive .opaque] else alternatives f

noncomputable def halfOps (side : Half) : Operations E where
  alternatives := choices side
  choose f xs := if f.text = "concat" then .arg side.index else if f.text = side.hidden then .primitive .opaque else ops.choose f xs
  allowed f xs := by
    unfold choices
    by_cases c : f.text = "concat"
    · simp [c]
    by_cases p : f.text = side.hidden
    · simp only [ite_eq_right c,ite_eq_left p,List.mem_singleton]
    · simp only [ite_eq_right c,ite_eq_right p]
      have allowed := ops.allowed f xs
      change ops.choose f xs ∈ alternatives f at allowed
      exact allowed

private theorem defaultJust (side : Half) (g : Guard E) (atoms : FV → Bits) (x y : M) :
    ((model (halfOps side) (some "hkdf") g atoms).eval (.app "default" [.app "Just" [x],y])).2 =
      ((model (halfOps side) (some "hkdf") g atoms).eval x).2 := by
  rw [projected _ _ _ _ _ _ (by decide)]
  cases side <;> change (ops.choose "default" [cls (.app "Just" [x]),cls y]).run _ = _
  all_goals rw [pickJust]; rfl

private theorem defaultNone (side : Half) (g : Guard E) (atoms : FV → Bits) (y : M) :
    ((model (halfOps side) (some "hkdf") g atoms).eval (.app "default" [.app "None" [],y])).2 =
      ((model (halfOps side) (some "hkdf") g atoms).eval y).2 := by
  rw [projected _ _ _ _ _ _ (by decide)]
  cases side <;> change (ops.choose "default" [SessionEvents.noneKey,cls y]).run _ = _
  all_goals rw [pickNone]; rfl

theorem lawsFor (side : Half) (g : Guard E) (atoms : FV → Bits) : (model (halfOps side) (some "hkdf") g atoms).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [payload,payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12],E[13],E[14],E[15],E[16],E[17]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact defaultJust side g atoms _ _ | exact defaultNone side g atoms _ | skip
    all_goals cases side
    all_goals first
      | rfl
      | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
      | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
      | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_comm ..
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..

private theorem natClear (side : Half) (g : Guard E) (x : M) (h : x.IsNat) :
    ((model (halfOps side) (some "hkdf") g (fun _ => clear)).eval x).2 = clear := by cases side <;> cases h <;> rfl

theorem sortedFor (side : Half) (g : Guard E) {ex : Exe} {r i σ} (fire : Execution.Fired T ex i r σ)
    (s : Site) (skip : sortedSite r s = true) : value (halfOps side) (some "hkdf") g (fun _ => clear) σ s = clear := by
  cases s with
  | application => contradiction
  | «variable» v =>
    change ((model (halfOps side) (some "hkdf") g (fun _ => clear)).eval (σ v)).2 = clear
    have sort := fire.sorted v
    cases hv : v.sort <;> rw [hv] at sort
    all_goals first
      | obtain ⟨_,raw⟩ := sort; rw [raw]; rfl
      | exact natClear side _ _ sort
      | simp [sortedSite,hv] at skip

noncomputable abbrev rightOps := halfOps .chain
abbrev laws := lawsFor .chain
abbrev sorted := sortedFor .chain

end iMessagePQ3.RatchetProjection
