import External.imessage_pq3.model.ChainKnowledge

namespace iMessagePQ3.ChainInterval
open Tamarin.Semantics GroundExecution SessionIndex SignatureViews ChainOwners RegisteredKeys
open RatchetKeys (Material V)
open SessionEvents (T R Q row)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

/-- Zero or more symmetric chain advances. The endpoints are quotient classes. -/
inductive Segment (first : Q) : Q → Prop where
  | here : Segment first first
  | next (k : V) (past : Segment first (cls k.term)) : Segment first (cls (RatchetKeys.derive k RatchetKeys.chainTag).term)

private theorem Segment.forms {first last : Q} (steps : Segment first last) (start : V)
    (eq : first = cls start.term) (normal : NormalForms.Normal start.term) :
    ∃ stop : V, last = cls stop.term ∧ NormalForms.Normal stop.term ∧
      (start.term = stop.term ∨ SubSynt start.term stop.term) := by
  induction steps with
  | here => exact ⟨start,eq,normal,Or.inl rfl⟩
  | next k _ ih =>
    obtain ⟨prev,toPrev,np,earlier⟩ := ih
    let finish := RatchetKeys.derive prev RatchetKeys.chainTag
    have nfTag : NormalForms.Normal RatchetKeys.chainTag.term :=
      TamarinDyLean.NormalConstructor.literal (by decide +kernel) (by decide +kernel) _
    have nf : NormalForms.Normal finish.term := TamarinDyLean.NormalConstructor.application (f := "hkdf")
      (by decide +kernel) (List.forall_mem_cons.mpr ⟨np,List.forall_mem_singleton.mpr nfTag⟩)
    have sub : SubSynt prev.term finish.term := .arg (.head _)
    exact ⟨finish,Msg.cls_eq_iff.mpr (.cong "hkdf" [] [RatchetKeys.chainTag.term] (Msg.cls_eq_iff.mp toPrev)),nf,
      Or.inr (earlier.elim (fun h => h ▸ sub) (fun below => below.trans sub))⟩

theorem Segment.order {x y : M} (h : Segment (cls x) (cls y)) (built : x.Built T.sig) :
    Subterm T.sig x y ∨ EqE E x y := by
  obtain ⟨first,eq,nf⟩ := NormalForms.representative ⟨x,built⟩
  obtain ⟨last,el,nl,same | sub⟩ := h.forms first eq nf
  · exact Or.inr ((Msg.cls_eq_iff.mp eq).trans (same ▸ (Msg.cls_eq_iff.mp el).symm))
  · exact Or.inl ⟨_,_,⟨first.built,Msg.cls_eq_iff.mp eq,nf⟩,⟨last.built,Msg.cls_eq_iff.mp el,nl⟩,_,_,.refl _,.refl _,sub⟩

def Logged (ex : Exe) (a b ck : Q) := ∃ i σ, Execution.Fired T ex i R[9] σ ∧
  (cls (pub σ "A") = a ∨ cls (pub σ "A") = b) ∧ Segment (cls (msg σ "ck")) ck

def AtRoot (ex : Exe) (root ck : Q) := ∃ m : Material, root = cls (RatchetKeys.left m.seed).term ∧
  Segment (cls (RatchetKeys.right m.seed).term) ck ∧ ∃ i σ, Execution.Fired T ex i rules[40] σ ∧
    cls (msg σ "x1") = cls (RatchetKeys.right m.seed).term

private theorem fromOrdered {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {a b root ck}
    (ordered : Ordered a b root ck) {i σ} (use : Execution.Fired T ex i rules[40] σ) (eq : cls (msg σ "x1") = ck) :
    Logged ex a b ck ∨ AtRoot ex root ck := by
  induction ordered generalizing i σ with
  | start m _ _ _ => exact Or.inr ⟨m,rfl,.here,i,σ,use,eq⟩
  | advance k prior ih =>
    rcases ChainKnowledge.advance valid use k.term eq with ⟨j,τ,_,outer,same⟩ | ⟨j,τ,leak,same,phase,u,ν,issue,who,field⟩
    · rcases ih outer same with ⟨j,ρ,fire,owner,seg⟩ | ⟨m,root,seg,j,ρ,fire,base⟩
      · exact Or.inl ⟨j,ρ,fire,owner,.next k seg⟩
      · exact Or.inr ⟨m,root,.next k seg,j,ρ,fire,base⟩
    · have link := participants valid phase issue
      have bound : Bound a b _ _ := Or.inl (Ordered.advance k prior)
      have owner := link.agree bound (field.symm.trans same)
      refine Or.inl ⟨j,τ,leak,?_,?_⟩
      · rw [who]; exact owner
      · rw [same]; exact .here

theorem resolve {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {a b root ck}
    (bound : Bound a b root ck) {i σ} (use : Execution.Fired T ex i rules[40] σ) (eq : cls (msg σ "x1") = ck) :
    Logged ex a b ck ∨ AtRoot ex root ck := by
  rcases bound with f | f
  · exact fromOrdered valid f use eq
  · rcases fromOrdered valid f use eq with ⟨j,τ,h,who,seg⟩ | base
    · exact Or.inl ⟨j,τ,h,who.symm,seg⟩
    · exact Or.inr base

end iMessagePQ3.ChainInterval
