import External.imessage_pq3.model.ChainInterval

namespace iMessagePQ3.ChainHalf
open Tamarin.Semantics GroundExecution Exposure BranchingViews SessionIndex SignatureViews RegisteredKeys ChainOwners ChainInterval
open SessionEvents (T R Q row)
open ConstructorOccurrence (Site exactArgs)
open RatchetKeys (Material V)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private noncomputable abbrev view (seed : Q) (key : Q) :=
  ((model ops (some "suffix") (exactArgs [seed]) (fun _ => clear)).onClass (laws .chainHalf _ _) key).2

private theorem matchingKey {a b root ck target} (shape : Ordered a b root ck)
    (hit : view target ck ≠ clear) : ck = MsgE.applySym "suffix" [target] := by
  classical
  cases shape with
  | start m _ _ _ =>
    change ((model ops (some "suffix") _ _).eval (.app "suffix" [m.seed.term])).2 ≠ clear at hit
    rw [markedApplication] at hit
    have same : [cls m.seed.term] = [target] := by
      apply Classical.byContradiction
      intro absent
      exact hit (by funext p; exact decide_eq_false absent)
    exact (Msg.cls_app "suffix" [m.seed.term]).trans (congrArg (MsgE.applySym "suffix") same)
  | advance prev _ => exact False.elim (hit rfl)

theorem origin {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (used : Execution.Fired T ex i rules[40] σ) (m : Material) (same : cls (msg σ "x1") = cls (RatchetKeys.right m.seed).term) :
    (∃ j τ, Execution.Fired T ex j rules[41] τ ∧ cls (msg τ "x1") = cls m.seed.term) ∨
    (∃ j τ, Execution.Fired T ex j R[9] τ ∧ cls (msg τ "ck") = cls (RatchetKeys.right m.seed).term ∧
      ∃ k : Step, ∃ u ν, Execution.Fired T ex u k.rule ν ∧
        cls (pub τ "A") = cls (pub ν "Me") ∧ cls (msg τ "ck") = cls (k.chain.inst ν)) := by
  obtain ⟨ep,he,τ,j,_,fire,hit⟩ := applicationOrigin ops "suffix" [m.seed.term] ChainKnowledge.cols sortedSite
    (laws .chainHalf _ _) valid used rules[40].premises[0] (List.getElem_mem ..)
    (t := .var ⟨"x1",.msg⟩) (by decide +kernel) same (fun _ cur _ s h => sortedClear .chainHalf _ cur s h)
  change ep ∈ [(R[9],.variable ⟨"ck",.msg⟩),(rules[41],.application [.var ⟨"x1",.msg⟩])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨k,ν,u,_,gen,who,ck⟩ := chain valid fire
    have h := participants valid k gen
    change view (cls m.seed.term) (cls (msg τ "ck")) ≠ clear at hit
    rw [ck] at hit
    have matched := h.elim (fun f => matchingKey f hit) (fun f => matchingKey f hit)
    exact Or.inr ⟨j,τ,fire,ck.trans (matched.trans (Msg.cls_app "suffix" [m.seed.term]).symm),k,u,ν,gen,who,ck⟩
  · exact Or.inl ⟨j,τ,fire,(List.cons.inj (argumentsOfHit ops _ hit)).1⟩


def SeedUsed (ex : Exe) (root ck : Q) := ∃ m : Material, root = cls (RatchetKeys.left m.seed).term ∧
  Segment (cls (RatchetKeys.right m.seed).term) ck ∧ ∃ j τ, Execution.Fired T ex j rules[41] τ ∧
    cls (msg τ "x1") = cls m.seed.term

theorem resolve {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {a b root ck}
    (bound : Bound a b root ck) {i σ} (use : Execution.Fired T ex i rules[40] σ) (eq : cls (msg σ "x1") = ck) :
    Logged ex a b ck ∨ SeedUsed ex root ck := by
  rcases ChainInterval.resolve valid bound use eq with logged | ⟨m,rootEq,seg,j,τ,derive,key⟩
  · exact Or.inl logged
  rcases origin valid derive m key with ⟨j,τ,project,seed⟩ | ⟨j,τ,leak,same,k,u,ν,gen,who,field⟩
  · exact Or.inr ⟨m,rootEq,seg,j,τ,project,seed⟩
  have issued := participants valid k gen
  have owner := issued.rootOwner bound ((issued.rootOfHalf m (field.symm.trans same)).trans rootEq.symm)
  exact Or.inl ⟨j,τ,leak,who ▸ owner,same ▸ seg⟩

end iMessagePQ3.ChainHalf
