import External.imessage_pq3.model.RatchetProjection
import External.imessage_pq3.model.ChainHalf

namespace iMessagePQ3.SeedOrigin
open Tamarin.Semantics GroundExecution Exposure BranchingViews SessionIndex SignatureViews RegisteredKeys ChainOwners
open SessionEvents (T R Q row)
open ConstructorOccurrence (Site exactArgs)
open RatchetKeys (Material V)
open RatchetProjection (rightOps)
open DerivedKnowledge (hk)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def labels := ["msg_key","msg_key_ind","chain_key"]
def Untagged (y : Q) := ∀ s ∈ labels, y ≠ cls (lit s)

private def skip (r : Rule) (site : Site) := sortedSite r site || match site with
  | .application [_,.pub text] => labels.contains text
  | _ => false

private theorem skipped {x y : Q} (untagged : Untagged y) {ex : Exe} {r i σ} (fire : Execution.Fired T ex i r σ)
    (s : Site) (h : skip r s = true) : value rightOps (some "hkdf") (exactArgs [x,y]) (fun _ => clear) σ s = clear := by
  classical
  simp only [skip,Bool.or_eq_true] at h
  rcases h with sort | tag
  · exact RatchetProjection.sorted _ fire s sort
  · split at tag
    next t name =>
      funext path
      apply decide_eq_false
      exact fun eq => untagged name (List.contains_iff_mem.mp tag) (List.cons.inj (List.cons.inj eq).2).1.symm
    next => contradiction

private noncomputable abbrev view (wanted : List Q) (c : Q) :=
  ((model rightOps (some "hkdf") (exactArgs wanted) (fun _ => clear)).onClass (RatchetProjection.laws _ _) c).2

private theorem registered {a b root ck x y} (shape : Ordered a b root ck) (untagged : Untagged y)
    (hit : view [x,y] ck ≠ clear) :
    (∃ p q, y = cls (pair p q)) ∧ ck = MsgE.applySym "suffix" [MsgE.applySym "hkdf" [x,y]] := by
  classical
  cases shape with
  | start m paired _ _ =>
    let mid := (RatchetKeys.derive (RatchetKeys.derive m.dh m.previous) m.kem).term
    change ((model rightOps (some "hkdf") (exactArgs [x,y]) (fun _ => clear)).eval (hk mid m.context.term)).2 ≠ clear at hit
    rw [markedApplication] at hit
    have args : [cls mid,cls m.context.term] = [x,y] := by
      apply Classical.byContradiction
      intro absent
      exact hit (by funext p; exact decide_eq_false absent)
    obtain ⟨p,q,ctx⟩ := paired
    refine ⟨⟨p,q,(List.cons.inj (List.cons.inj args).2).1.symm.trans (congrArg cls ctx)⟩,?_⟩
    have seed := (Msg.cls_app "hkdf" [mid,m.context.term]).trans (congrArg (MsgE.applySym "hkdf") args)
    exact (Msg.cls_app "suffix" [m.seed.term]).trans (congrArg (fun z => MsgE.applySym "suffix" [z]) seed)
  | advance prev _ =>
    change ((model rightOps (some "hkdf") _ _).eval (hk prev.term (lit "chain_key"))).2 ≠ clear at hit
    rw [markedApplication] at hit
    exfalso
    apply hit
    funext p
    apply decide_eq_false
    exact fun eq => untagged "chain_key" (by decide) (List.cons.inj (List.cons.inj eq).2).1.symm

def DisclosedHalf (ex : Exe) (x y : M) := (∃ p q, cls y = cls (pair p q)) ∧
  ∃ j τ, Execution.Fired T ex j R[9] τ ∧ cls (msg τ "ck") = cls (.app "suffix" [hk x y]) ∧
    ∃ k : Step, ∃ u ν, Execution.Fired T ex u k.rule ν ∧
      cls (pub τ "A") = cls (pub ν "Me") ∧ cls (msg τ "ck") = cls (k.chain.inst ν)

theorem origin {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (used : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (t : TheoryTerm)
    (sel : t ∈ select ChainKnowledge.cols p) (x y : M) (eq : cls (t.inst σ) = cls (hk x y)) (untagged : Untagged (cls y)) :
    (∃ j τ, Execution.Fired T ex j rules[40] τ ∧ cls (msg τ "x1") = cls x ∧ cls (msg τ "x2") = cls y) ∨
    DisclosedHalf ex x y := by
  obtain ⟨ep,he,τ,j,_,fire,hit⟩ := applicationOrigin rightOps "hkdf" [x,y] ChainKnowledge.cols skip
    (RatchetProjection.laws _ _) valid used p mem sel eq (fun _ cur _ s h => skipped untagged cur s h)
  change ep ∈ [(R[9],.variable ⟨"ck",.msg⟩),(rules[40],.application [.var ⟨"x1",.msg⟩,.var ⟨"x2",.msg⟩])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨k,ν,u,_,gen,who,ck⟩ := chain valid fire
    have bound := participants valid k gen
    change view [cls x,cls y] (cls (msg τ "ck")) ≠ clear at hit
    rw [ck] at hit
    obtain ⟨pairing,matched⟩ := bound.elim (fun f => registered f untagged hit) (fun f => registered f untagged hit)
    have seed := congrArg (fun z : Q => MsgE.applySym "suffix" [z]) (Msg.cls_app "hkdf" [x,y]).symm
    exact Or.inr ⟨pairing,j,τ,fire,ck.trans (matched.trans (seed.trans (Msg.cls_app "suffix" [hk x y]).symm)),k,u,ν,gen,who,ck⟩
  · have args := argumentsOfHit rightOps _ hit
    exact Or.inl ⟨j,τ,fire,(List.cons.inj args).1,(List.cons.inj (List.cons.inj args).2).1⟩

end iMessagePQ3.SeedOrigin
