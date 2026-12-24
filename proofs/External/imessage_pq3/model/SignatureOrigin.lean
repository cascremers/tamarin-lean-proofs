import External.imessage_pq3.model.SignatureViews
import TamarinDyLean.ProtocolProofs.BranchingVerification

namespace iMessagePQ3.SignatureOrigin
open Tamarin.Semantics GroundExecution Exposure BranchingViews SessionIndex SignatureViews
open SessionEvents (T R Q row)
open ConstructorOccurrence (Site SignatureGuard signingGuard)
set_option maxHeartbeats 2000000

private theorem defaultJust (g : SignatureGuard E) (x y : M) :
    ((verification ops g).eval (.app "default" [.app "Just" [x],y])).2 = ((verification ops g).eval x).2 := by
  rw [verification_projected _ _ _ _ (by decide) (by decide)]
  simp only [List.map_cons,List.map_nil,pickJust]
  rfl
private theorem defaultNone (g : SignatureGuard E) (y : M) :
    ((verification ops g).eval (.app "default" [.app "None" [],y])).2 = ((verification ops g).eval y).2 := by
  rw [verification_projected _ _ _ _ (by decide) (by decide)]
  change (ops.choose "default" [SessionEvents.noneKey,cls y]).run _ = _
  rw [pickNone]
  rfl

theorem verifyLaws (g : SignatureGuard E) : (verification ops g).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [verification_fst,verification_fst]
    exact laws .signature _ _ e he σ
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12],E[13],E[14],E[15],E[16],E[17]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | exact defaultJust g _ _
      | exact defaultNone g _
      | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
      | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
      | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_comm ..
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..
      | funext p; exact Bool.not_or_self ..

def cols : Columns := [("IDSIdentityData",[1]),("K",[0]),("In",[0]),("Out",[0]),("Session",[8,9,10,11,12,13,14]),
  ("IDSClientData",[1,2,3]),("IDSQuery",[1,2,3,4]),("RootKey",[3,4]),("ChainKey",[3]),("MessageKey",[3]),
  ("NewKemKey",[2,3]),("ECDHKey",[2]),("NonPQSecKey",[0])]
private def ignore (_ : Rule) : Site → Bool | .variable v => v.sort != .msg | _ => false
noncomputable abbrev origins := sites ops (some "sign") cols ignore rules
noncomputable def target (data key : Q) : SignatureGuard E := by classical exact fun m k => decide (m = data ∧ k = key)

theorem origin {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (t : TheoryTerm)
    (selected : t ∈ select cols p) (site : .variable ⟨"signature",.msg⟩ ∈ fields alternatives (some "sign") t)
    {data key : M} (success : cls (.app "verify" [msg σ "signature",data,key]) = cls (.app "true" [])) :
    ∃ ep ∈ origins, ∃ ρ u, u < i ∧ Execution.Fired T ex u ep.1 ρ ∧
      value ops (some "sign") (signingGuard (target (cls data) (cls key))) (fun _ => clear) ρ ep.2 ≠ clear := by
  classical
  let g := target (cls data) (cls key)
  have mark := mark_of_verified ops g (verifyLaws g) success (by simp [g,target])
  let law := laws .signature (signingGuard g) (fun _ => clear)
  have dirty := dirtyAt ops _ _ _ law (σ := σ) selected site (fun off => Bool.noConfusion (mark.symm.trans (congrFun off [])))
  apply earlier ops _ _ _ law cols ignore valid (cutoff := i) _ fire (Nat.le_refl _) p mem dirty
  intro j s τ _ step _ site skip
  cases site with
  | application => contradiction
  | «variable» v =>
    change ((signatures ops g).eval (τ v)).2 = clear
    have sort := step.sorted v
    cases hv : v.sort <;> rw [hv] at sort
    all_goals first
      | obtain ⟨_,raw⟩ := sort; rw [raw]; rfl
      | exact naturalClear .signature _ _ _ sort
      | simp [ignore,hv] at skip

theorem matched {ρ : GSubst FV PV} {m k : TheoryTerm} {data key : Q}
    (hit : value ops (some "sign") (signingGuard (target data key)) (fun _ => clear) ρ (.application [m,k]) ≠ clear) :
    cls (m.inst ρ) = data ∧ cls (pk (k.inst ρ)) = key := by
  classical
  apply Classical.byContradiction
  intro no
  apply hit
  funext p
  apply decide_eq_false
  exact fun ⟨a,b⟩ => no ⟨a,(Msg.cls_app "pk" [k.inst ρ]).trans b⟩

end iMessagePQ3.SignatureOrigin
