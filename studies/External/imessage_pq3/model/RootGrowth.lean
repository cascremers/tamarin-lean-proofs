import External.imessage_pq3.model.NormalForms

namespace iMessagePQ3.RootGrowth
open Tamarin.Semantics TamarinDyLean SessionIndex RatchetKeys NormalForms
private abbrev T := sourceTheory

/-- Each public ratchet extends the previous root. The flag records whether
the interval contains at least one such transition. -/
inductive Growth (x : Q) : Bool → Q → Prop where
  | initial : Growth x false x
  | extend (m : Material) {strict} : Growth x strict (cls m.previous.term) →
      Growth x true (cls (left m.seed).term)

private theorem deriveEq {a b c d : V} (ac : cls a.term = cls c.term) (bd : cls b.term = cls d.term) :
    cls (derive a b).term = cls (derive c d).term := by
  apply Msg.cls_eq_iff.mpr
  exact (.trans (.cong "hkdf" [] [b.term] (Msg.cls_eq_iff.mp ac))
    (.cong "hkdf" [c.term] [] (Msg.cls_eq_iff.mp bd)))

private theorem normalDerive {a b : V} (ha : Normal a.term) (hb : Normal b.term) : Normal (derive a b).term :=
  NormalConstructor.application (f := "hkdf") (by decide +kernel)
    (List.forall_mem_cons.mpr ⟨ha,List.forall_mem_singleton.mpr hb⟩)

private theorem extendNormal (m : Material) {p : V} (eq : cls m.previous.term = cls p.term) (np : Normal p.term) :
    ∃ n : V, cls (left m.seed).term = cls n.term ∧ Normal n.term ∧ SubSynt p.term n.term := by
  obtain ⟨d,hd,nd⟩ := representative m.dh
  obtain ⟨k,hk,nk⟩ := representative m.kem
  obtain ⟨c,hc,nc⟩ := representative m.context
  let v : Material := ⟨d,p,k,c⟩
  have seed : cls m.seed.term = cls v.seed.term := deriveEq (deriveEq (deriveEq hd eq) hk) hc
  have ns : Normal v.seed.term := normalDerive (normalDerive (normalDerive nd np) nk) nc
  refine ⟨left v.seed,Msg.cls_eq_iff.mpr (.cong "prefix" [] [] (Msg.cls_eq_iff.mp seed)),
    NormalConstructor.application (f := "prefix") (by decide +kernel) (List.forall_mem_singleton.mpr ns),?_⟩
  have a : SubSynt p.term (derive d p).term := .arg (.tail _ (.head _))
  have b : SubSynt (derive d p).term (derive (derive d p) k).term := .arg (.head _)
  have e : SubSynt (derive (derive d p) k).term v.seed.term := .arg (.head _)
  exact ((a.trans b).trans e).trans (.arg (.head _))

private theorem forms {x y : Q} {strict} (h : Growth x strict y) (start : V)
    (eq : x = cls start.term) (ns : Normal start.term) :
    ∃ last : V, y = cls last.term ∧ Normal last.term ∧ (start.term = last.term ∨ SubSynt start.term last.term) := by
  induction h with
  | initial => exact ⟨start,eq,ns,Or.inl rfl⟩
  | extend m _ ih =>
    obtain ⟨prev,ep,np,sub⟩ := ih
    obtain ⟨last,el,nl,proper⟩ := extendNormal m ep np
    exact ⟨last,el,nl,Or.inr (sub.elim (fun h => h ▸ proper) (fun below => below.trans proper))⟩

theorem order {x y : RatchetKeys.M} (built : x.Built T.sig) {strict} (h : Growth (cls x) strict (cls y)) :
    Subterm T.sig x y ∨ EqE E x y := by
  obtain ⟨first,eq,nf⟩ := representative ⟨x,built⟩
  obtain ⟨last,el,nl,same | sub⟩ := forms h first eq nf
  · exact Or.inr ((Msg.cls_eq_iff.mp eq).trans (same ▸ (Msg.cls_eq_iff.mp el).symm))
  · exact Or.inl ⟨_,_,⟨first.built,Msg.cls_eq_iff.mp eq,nf⟩,⟨last.built,Msg.cls_eq_iff.mp el,nl⟩,_,_,.refl _,.refl _,sub⟩


private theorem properForms {x y : Q} (h : Growth x true y) (start : V) (eq : x = cls start.term) (nf : Normal start.term) :
    ∃ last : V, y = cls last.term ∧ Normal last.term ∧ SubSynt start.term last.term := by
  cases h with
  | extend m prior =>
    obtain ⟨p,hp,np,order⟩ := forms prior start eq nf
    obtain ⟨last,el,nl,strict⟩ := extendNormal m hp np
    exact ⟨last,el,nl,order.elim (fun h => h ▸ strict) (fun below => below.trans strict)⟩

theorem proper {x y : RatchetKeys.M} (built : x.Built T.sig) (h : Growth (cls x) true (cls y)) :
    Subterm T.sig x y := by
  obtain ⟨first,eq,nf⟩ := representative ⟨x,built⟩
  obtain ⟨last,el,nl,sub⟩ := properForms h first eq nf
  exact ⟨_,_,⟨first.built,Msg.cls_eq_iff.mp eq,nf⟩,⟨last.built,Msg.cls_eq_iff.mp el,nl⟩,_,_,.refl _,.refl _,sub⟩

end iMessagePQ3.RootGrowth
