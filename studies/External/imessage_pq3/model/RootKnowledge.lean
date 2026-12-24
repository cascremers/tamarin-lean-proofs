import External.imessage_pq3.model.RootPhases

namespace iMessagePQ3.RootKnowledge
open Tamarin.Semantics GroundExecution Exposure BranchingViews SessionIndex SignatureViews RootPhases
open SessionEvents (T R Q row)
open ConstructorOccurrence (Site exactArgs)
open RatchetKeys (Material)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private def cols : Columns := IdentityKeys.cols.filter (fun x => x.1 != "RootKey" && x.1 != "Session") ++
  [("Session",[8,9,10,11,12,14]),("NonPQSecKey",[0])]
private def skip (r : Rule) (s : Site) := sortedSite r s || match s with
  | .application [_,.pub t] => SeedOrigin.labels.contains t
  | _ => false
private abbrev mid (m : Material) := (RatchetKeys.derive (RatchetKeys.derive m.dh m.previous) m.kem).term
private noncomputable abbrev opsR := RatchetProjection.halfOps .root
private abbrev wanted (m : Material) := [cls (mid m),cls m.context.term]
private noncomputable abbrev mark (m : Material) := model opsR (some "hkdf") (exactArgs (wanted m)) (fun _ => clear)
private theorem law (m : Material) : (mark m).Respects E := RatchetProjection.lawsFor .root _ _

private theorem skipped {ex : Exe} {r i σ} (m : Material) (context : SeedOrigin.Untagged (cls m.context.term))
    (fire : Execution.Fired T ex i r σ) (s : Site) (h : skip r s = true) :
    value opsR (some "hkdf") (exactArgs (wanted m)) (fun _ => clear) σ s = clear := by
  classical
  simp only [skip,Bool.or_eq_true] at h
  rcases h with sort | tag
  · exact RatchetProjection.sortedFor .root _ fire s sort
  · split at tag
    next t name =>
      funext path
      apply decide_eq_false
      exact fun eq => context name (List.contains_iff_mem.mp tag) (List.cons.inj (List.cons.inj eq).2).1.symm
    next => contradiction

def Logged (ex : Exe) (me them kem root : Q) := ∃ i σ, Execution.Fired T ex i R[8] σ ∧
  (cls (pub σ "A") = me ∨ cls (pub σ "A") = them) ∧ cls (msg σ "kemSS") = kem ∧ cls (msg σ "rk") = root

/-- Knowing a historical root requires computing its seed or disclosing this
exact root with the KEM secret and participant recorded when it was stored. -/
theorem origin {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (k : Phase) {i σ} (issue : Execution.Fired T ex i k.step.rule σ)
    (input : RatchetDerivation.Input ex (cls (k.step.root.inst σ))) :
    (∃ j τ, Execution.Fired T ex j rules[40] τ ∧ cls (msg τ "x1") = cls (mid (k.material valid issue))) ∨
    Logged ex (cls (pub σ "Me")) (cls (pub σ "Them")) (cls (k.secret σ 2)) (cls (k.step.root.inst σ)) := by
  classical
  let m := k.material valid issue
  have paired : ∃ a b : M, m.context.term = pair a b := by cases k <;> exact ⟨_,_,rfl⟩
  have ctx : SeedOrigin.Untagged (cls m.context.term) := by
    obtain ⟨a,b,eq⟩ := paired
    intro s _
    rw [eq]
    exact Ne.symm (TamarinDyLean.public_ne_constructor AuthenticatedPacket.ok _ (f := "pair") (by decide +kernel) [a,b]
      (by decide : T.sig.hasSym "pair" 2 = true))
  obtain ⟨u,ρ,use,h⟩ := input
  have dirty (p : Fact TheoryTerm) (sel : cls (k.step.root.inst σ) ∈ select cols (p.inst E ρ)) :
      ¬ Clear opsR (some "hkdf") (exactArgs (wanted m)) (fun _ => clear) (law m) cols (p.inst E ρ) := by
    intro clean
    have off := clean _ sel
    rw [k.root valid issue] at off
    change ((mark m).eval (DerivedKnowledge.hk (mid m) m.context.term)).2 = clear at off
    rw [markedApplication] at off
    have bit := congrFun off []
    change decide (wanted m = wanted m) = false at bit
    simp at bit
  obtain ⟨p,mem,selected⟩ : ∃ p ∈ rules[40].premises, cls (k.step.root.inst σ) ∈ select cols (p.inst E ρ) := by
    rcases h with h | h <;> rw [← h]
    · exact ⟨rules[40].premises[0],List.getElem_mem ..,List.mem_singleton_self _⟩
    · exact ⟨rules[40].premises[1],List.getElem_mem ..,List.mem_singleton_self _⟩
  obtain ⟨ep,he,τ,j,_,fire,hit⟩ := earlier opsR (some "hkdf") (exactArgs (wanted m)) (fun _ => clear)
    (law m) cols skip valid (fun _ cur _ s h => skipped m ctx cur s h) use (Nat.le_refl _) p mem (dirty p selected)
  change ep ∈ [(R[8],.variable ⟨"rk",.msg⟩),(rules[40],.application [.var ⟨"x1",.msg⟩,.var ⟨"x2",.msg⟩])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨l,ν,v,gen,who,rk,kem⟩ := registered valid fire
    let n := l.material valid gen
    have eq := rk.trans (congrArg cls (l.root valid gen))
    have ev := congrArg Prod.snd ((mark m).sound (law m) (Msg.cls_eq_iff.mp eq))
    change ((mark m).eval (msg τ "rk")).2 ≠ clear at hit
    rw [ev] at hit
    change ((mark m).eval (DerivedKnowledge.hk (mid n) n.context.term)).2 ≠ clear at hit
    rw [markedApplication] at hit
    have args : wanted n = wanted m := by
      apply Classical.byContradiction
      intro absent
      exact hit (funext (fun _ => decide_eq_false absent))
    have seed : cls n.seed.term = cls m.seed.term := (Msg.cls_app "hkdf" [mid n,n.context.term]).trans
      ((congrArg (MsgE.applySym "hkdf") args).trans (Msg.cls_app "hkdf" [mid m,m.context.term]).symm)
    have root : cls (l.step.root.inst ν) = cls (k.step.root.inst σ) := by
      rw [l.root valid gen,k.root valid issue]
      exact Msg.cls_eq_iff.mpr (.cong "prefix" [] [] (Msg.cls_eq_iff.mp seed))
    have matchOwner := (ChainOwners.participants valid l.step gen).rootOwner (ChainOwners.participants valid k.step issue) root
    have matchKem := (l.history adm valid gen).functional (k.history adm valid issue) root
    exact Or.inr ⟨j,τ,fire,who ▸ matchOwner,kem.trans matchKem,rk.trans root⟩
  · exact Or.inl ⟨j,τ,fire,(List.cons.inj (argumentsOfHit opsR _ hit)).1⟩

end iMessagePQ3.RootKnowledge
