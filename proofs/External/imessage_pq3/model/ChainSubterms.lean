import External.imessage_pq3.model.NormalForms

namespace iMessagePQ3.ChainSubterms
open Tamarin.Semantics GroundExecution TamarinDyLean SessionIndex RatchetKeys NormalForms
private abbrev T := sourceTheory
private abbrev AC := T.sig.acEquations
private abbrev W := T.sig.rewriteRules
private abbrev M := Msg FV PV
private theorem ok : SigOK T.sig :=
  .of_fragment Replay.bytes_disjoint Replay.confluent (parts_of_report Replay.fragment).1

private theorem normalSuffix (v : V) (n : Normal v.term) : Normal (right v).term :=
  NormalConstructor.application (f := "suffix") (by decide +kernel) (List.forall_mem_singleton.mpr n)

private theorem normalAdvance (v : V) (n : Normal v.term) : Normal (derive v chainTag).term := by
  apply NormalConstructor.application (f := "hkdf") (by decide +kernel)
  have constant : Normal chainTag.term := NormalConstructor.literal (by decide +kernel) (by decide +kernel) _
  exact List.forall_mem_cons.mpr ⟨n,List.forall_mem_singleton.mpr constant⟩

private theorem linkedForms {r d c} (h : Linked r d c) :
    ∃ seed chain : V, r = cls (left seed).term ∧ c = cls chain.term ∧
      Normal seed.term ∧ Normal chain.term ∧
      ((right seed).term = chain.term ∨ SubSynt (right seed).term chain.term) := by
  induction h with
  | initial m =>
    obtain ⟨seed,eq,norm⟩ := representative m.seed
    have lift (f : String) : cls (.app f [m.seed.term]) = cls (.app f [seed.term]) :=
      Msg.cls_eq_iff.mpr (.cong f [] [] (Msg.cls_eq_iff.mp eq))
    exact ⟨seed,right seed,lift "prefix",lift "suffix",norm,normalSuffix seed norm,Or.inl rfl⟩
  | advance ck _ ih =>
    obtain ⟨seed,chain,root,eq,ns,nc,sub⟩ := ih
    have grow : SubSynt chain.term (derive chain chainTag).term := .arg (.head _)
    refine ⟨seed,derive chain chainTag,root,Msg.cls_eq_iff.mpr (.cong "hkdf" [] [chainTag.term] (Msg.cls_eq_iff.mp eq)),
      ns,normalAdvance chain nc,Or.inr ?_⟩
    exact sub.elim (fun h => h ▸ grow) (fun below => below.trans grow)

theorem order {x y : M} (hx : x.Built T.sig) {d} (h : Linked (cls (.app "prefix" [x])) d (cls y)) :
    Subterm T.sig x y ∧
    (Subterm T.sig (.app "suffix" [x]) y ∨ EqE E (.app "suffix" [x]) y) := by
  obtain ⟨seed,chain,roots,ck,ns,nc,sub⟩ := linkedForms h
  have eq := free_application_argument ok (f := "prefix") (xs := [x]) (ys := [seed.term])
    (by decide +kernel) (by decide : T.sig.hasSym "prefix" 1 = true) (by decide : T.sig.hasSym "prefix" 1 = true) roots 0 rfl rfl hx seed.built
  have leftEq := Msg.cls_eq_iff.mp eq
  have rightEq := Msg.cls_eq_iff.mp ck
  have under : SubSynt seed.term (right seed).term := .arg (.head _)
  have nested := sub.elim (fun h => h ▸ under) (fun below => under.trans below)
  refine ⟨⟨seed.term,chain.term,⟨seed.built,leftEq,ns⟩,⟨chain.built,rightEq,nc⟩,_,_,.refl _,.refl _,nested⟩,?_⟩
  have lifted : EqE E (.app "suffix" [x]) (right seed).term := .cong "suffix" [] [] leftEq
  rcases sub with equal | proper
  · exact Or.inr (lifted.trans (equal ▸ rightEq.symm))
  · exact Or.inl ⟨_,_,⟨(right seed).built,lifted,normalSuffix seed ns⟩,⟨chain.built,rightEq,nc⟩,_,_,.refl _,.refl _,proper⟩

end iMessagePQ3.ChainSubterms
