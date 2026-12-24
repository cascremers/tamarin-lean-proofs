import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.GjmFairnessMessages

namespace GJMLocks.Fairness
open Tamarin.Semantics Response IndexedBudget
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

abbrev args (p : Parties) (sid : M) : List M := [.pub p.a,.pub p.b,terms p,sid]
abbrev Occ (H : Run) (name : String) (p : Parties) (sid : M) := ∃ i, Act H.ex name (args p sid) i
abbrev Corrupted (H : Run) (p : Parties) := ∃ i, Act H.ex "Corrupt" [.pub p.a] i
abbrev Finished (H : Run) (p : Parties) := ∃ sid, Built sid ∧ Occ H "ContractA" p sid

theorem publicNorm {σ : GS} (s : σ.RespectsSorts deep.sig) (v : String) :
    value σ v .pub = .pub (publicName (raw σ v .pub)) := congrArg norm (pubForm s v)

theorem contractOf {σ : GS} (s : σ.RespectsSorts deep.sig) : contract σ = terms (parties σ) := by
  unfold contract terms parties
  simp only [publicNorm s]

theorem termsInj {p q : Parties} (eq : terms p = terms q) : p = q := by
  cases p; cases q
  simp only [terms,Response.pair,Term.app.injEq,List.cons.injEq,Term.pub.injEq,and_true,true_and] at eq
  cases eq.1; cases eq.2.1; cases eq.2.2.1; cases eq.2.2.2
  rfl

theorem freshBuiltHere {σ : GS} (s : σ.RespectsSorts deep.sig) (var : String) :
    Built (value σ var .fresh) := by
  obtain ⟨p,h⟩ := s ⟨var,.fresh⟩
  unfold value raw; rw [h]; exact .fresh _

theorem pairIsBuilt {x y : M} (hx : Built x) (hy : Built y) : Built (Response.pair x y) :=
  .app _ _ rfl (by intro a h; rcases List.mem_cons.mp h with rfl|h; exact hx; exact List.mem_singleton.mp h ▸ hy)

theorem termsBuilt (p : Parties) : Built (terms p) :=
  pairIsBuilt (.pub _) (pairIsBuilt (.pub _) (pairIsBuilt (.pub _) (pairIsBuilt (.pub _) (.pub _))))

theorem startAt {H : Run} {i σ} (f : Fire H.ex i R[11] σ) :
    Occ H "StartA" (parties σ) (value σ "sida") := by
  have act := normalized (xs := (R[11].actions[1].inst E σ).args) ((f.firingAt H.valid).action _ (.tail _ (.head _)))
  change Act H.ex "StartA" [value σ "A" .pub,value σ "B" .pub,contract σ,value σ "sida"] _ at act
  rw [contractOf f.sorted,publicNorm f.sorted "A",publicNorm f.sorted "B"] at act
  exact ⟨_,act⟩

theorem timely {H : Run} {p sid} (bs : Built sid) (start : Occ H "StartA" p sid)
    (honest : ¬ Corrupted H p) : Finished H p ∨ Occ H "AbortA" p sid := by
  obtain ⟨i,event⟩ := start
  have t := (timelinessA.semantics_iff.mpr timelinessA_proof) H.ex.trace H.adm H.θ H.sorted
    i (.pub p.a) (.pub _) (.pub p.b) (.pub _) (terms p) (termsBuilt p) sid bs event
  rcases t with (done|abort)|corrupt
  · exact .inl ⟨sid,bs,done⟩
  · exact .inr abort
  · exact (honest corrupt).elim

abbrev stateTerms (f : GFact FV PV E) := Response.pair (col 0 f) (Response.pair (col 1 f)
  (Response.pair (col 2 f) (Response.pair (lit "TTP") (col 3 f))))

theorem earlier {H : Run} {i r σ} (f : Fire H.ex i r σ) (p : Tamarin.Semantics.Fact TheoryTerm) (mem : p ∈ r.premises)
    (r' : Tamarin.Semantics.Rule) (q : Tamarin.Semantics.Fact TheoryTerm) (only : deep.producers p.name = [(r',q)]) :
    ∃ j τ, Fire H.ex j r' τ ∧ q.inst E τ = p.inst E σ := by
  obtain ⟨ep,found,τ,j,_,g,eq⟩ := f.origin H.valid p mem
  rw [only] at found
  obtain rfl := List.mem_singleton.mp found
  exact ⟨j,τ,g,eq⟩

/-- This copy of the session identifier follows the linear choice between
sending A's ordinary signature and sending the initial abort request. -/
def choiceStates : Fields := [("State_11111111",6),
  ("State_111111111",6),
  ("State_1111111111",6),
  ("State_111111111111",6),
  ("State_1111111111211",6)]
def choices : Fields := [("State_1111111111111",6),
  ("State_11111111112111",6),
  ("State_1111111111221",6)]

theorem balancedChoices : (R ++ [freshRule]).all (balancedOutputs choiceStates choices) = true := by decide +kernel

abbrev Chosen (H : Run) (i : Nat) (sid : M) :=
  ∃ hi : i < H.ex.seq.length, ∃ f ∈ (H.ex.seq[i]'hi).1.conclusions, field choices f = some (Q sid)

theorem sameChoice {H : Run} {i j sid} (a : Chosen H i sid) (b : Chosen H j sid) : i = j := by
  obtain ⟨hi,p,hp,hx⟩ := a
  obtain ⟨hj,q,hq,hy⟩ := b
  exact uniqueOutput H.valid choiceStates choices balancedChoices clean (Q sid) hi hj hp hq hx hy

theorem choose {H : Run} {i r σ} (f : Fire H.ex i r σ) (a : Tamarin.Semantics.Fact TheoryTerm) (mem : a ∈ r.conclusions)
    (key : field choices (a.inst E σ) = some (Q (raw σ "sida"))) : Chosen H i (value σ "sida") :=
  ⟨f.within,a.inst E σ, f.same ▸ List.mem_map_of_mem mem,key.trans (congrArg some (classNorm _).symm)⟩

theorem origin14at11 {H : Run} {i σ} (f : Fire H.ex i R[14] σ) :
    ∃ j τ, Fire H.ex j R[11] τ ∧ parties τ = parties σ ∧ value τ "sida" = value σ "sida" := by
  obtain ⟨_,τ13,f13,e13⟩ := earlier (H := H) f R[14].premises[0] (List.getElem_mem ..) R[13] R[13].conclusions[0] rfl
  have s13 : parties τ13 = parties σ := termsInj ((contractOf f13.sorted).symm.trans ((congrArg stateTerms e13).trans (contractOf f.sorted)))
  have sid13 : value τ13 "sida" = value σ "sida" := congrArg (col 6) e13
  obtain ⟨_,τ12,f12,e12⟩ := earlier (H := H) f13 R[13].premises[0] (List.getElem_mem ..) R[12] R[12].conclusions[0] rfl
  have s12 : parties τ12 = parties τ13 := termsInj ((contractOf f12.sorted).symm.trans ((congrArg stateTerms e12).trans (contractOf f13.sorted)))
  have sid12 : value τ12 "sida" = value τ13 "sida" := congrArg (col 6) e12
  obtain ⟨_,τ11,f11,e11⟩ := earlier (H := H) f12 R[12].premises[0] (List.getElem_mem ..) R[11] R[11].conclusions[0] rfl
  have s11 : parties τ11 = parties τ12 := termsInj ((contractOf f11.sorted).symm.trans ((congrArg stateTerms e11).trans (contractOf f12.sorted)))
  have sid11 : value τ11 "sida" = value τ12 "sida" := congrArg (col 6) e11
  exact ⟨_,_,f11,s11 |>.trans s12 |>.trans s13,sid11 |>.trans sid12 |>.trans sid13⟩

theorem origin25at11 {H : Run} {i σ} (f : Fire H.ex i R[25] σ) :
    ∃ j τ, Fire H.ex j R[11] τ ∧ parties τ = parties σ ∧ value τ "sida" = value σ "sida" := by
  obtain ⟨_,τ24,f24,e24⟩ := earlier (H := H) f R[25].premises[0] (List.getElem_mem ..) R[24] R[24].conclusions[0] rfl
  have s24 : parties τ24 = parties σ := termsInj ((contractOf f24.sorted).symm.trans ((congrArg stateTerms e24).trans (contractOf f.sorted)))
  have sid24 : value τ24 "sida" = value σ "sida" := congrArg (col 6) e24
  obtain ⟨_,τ12,f12,e12⟩ := earlier (H := H) f24 R[24].premises[0] (List.getElem_mem ..) R[12] R[12].conclusions[0] rfl
  have s12 : parties τ12 = parties τ24 := termsInj ((contractOf f12.sorted).symm.trans ((congrArg stateTerms e12).trans (contractOf f24.sorted)))
  have sid12 : value τ12 "sida" = value τ24 "sida" := congrArg (col 6) e12
  obtain ⟨_,τ11,f11,e11⟩ := earlier (H := H) f12 R[12].premises[0] (List.getElem_mem ..) R[11] R[11].conclusions[0] rfl
  have s11 : parties τ11 = parties τ12 := termsInj ((contractOf f11.sorted).symm.trans ((congrArg stateTerms e11).trans (contractOf f12.sorted)))
  have sid11 : value τ11 "sida" = value τ12 "sida" := congrArg (col 6) e11
  exact ⟨_,_,f11,s11 |>.trans s12 |>.trans s24,sid11 |>.trans sid12 |>.trans sid24⟩

theorem origin19at14 {H : Run} {i σ} (f : Fire H.ex i R[19] σ) :
    ∃ j τ, Fire H.ex j R[14] τ ∧ parties τ = parties σ ∧ value τ "sida" = value σ "sida" := by
  obtain ⟨_,τ14,f14,e14⟩ := earlier (H := H) f R[19].premises[1] (List.getElem_mem ..) R[14] R[14].conclusions[0] rfl
  have s14 : parties τ14 = parties σ := termsInj ((contractOf f14.sorted).symm.trans ((congrArg stateTerms e14).trans (contractOf f.sorted)))
  have sid14 : value τ14 "sida" = value σ "sida" := congrArg (col 6) e14
  exact ⟨_,_,f14,s14,sid14⟩

theorem origin30at25 {H : Run} {i σ} (f : Fire H.ex i R[30] σ) :
    ∃ j τ, Fire H.ex j R[25] τ ∧ parties τ = parties σ ∧ value τ "sida" = value σ "sida" := by
  obtain ⟨_,τ25,f25,e25⟩ := earlier (H := H) f R[30].premises[1] (List.getElem_mem ..) R[25] R[25].conclusions[0] rfl
  have s25 : parties τ25 = parties σ := termsInj ((contractOf f25.sorted).symm.trans ((congrArg stateTerms e25).trans (contractOf f.sorted)))
  have sid25 : value τ25 "sida" = value σ "sida" := congrArg (col 6) e25
  exact ⟨_,_,f25,s25,sid25⟩

theorem origin37at35 {H : Run} {i σ} (f : Fire H.ex i R[37] σ) :
    ∃ j τ, Fire H.ex j R[35] τ ∧ parties τ = parties σ ∧ value τ "sida" = value σ "sida" := by
  obtain ⟨_,τ36,f36,e36⟩ := earlier (H := H) f R[37].premises[0] (List.getElem_mem ..) R[36] R[36].conclusions[0] rfl
  have s36 : parties τ36 = parties σ := termsInj ((contractOf f36.sorted).symm.trans ((congrArg stateTerms e36).trans (contractOf f.sorted)))
  have sid36 : value τ36 "sida" = value σ "sida" := congrArg (col 7) e36
  obtain ⟨_,τ35,f35,e35⟩ := earlier (H := H) f36 R[36].premises[1] (List.getElem_mem ..) R[35] R[35].conclusions[1] rfl
  have s35 : parties τ35 = parties τ36 := termsInj ((contractOf f35.sorted).symm.trans ((congrArg stateTerms e35).trans (contractOf f36.sorted)))
  have sid35 : value τ35 "sida" = value τ36 "sida" := congrArg (col 6) e35
  exact ⟨_,_,f35,s35 |>.trans s36,sid35 |>.trans sid36⟩

theorem origin37at36 {H : Run} {i σ} (f : Fire H.ex i R[37] σ) :
    ∃ j τ, Fire H.ex j R[36] τ ∧ parties τ = parties σ ∧ value τ "sida" = value σ "sida" := by
  obtain ⟨_,τ36,f36,e36⟩ := earlier (H := H) f R[37].premises[0] (List.getElem_mem ..) R[36] R[36].conclusions[0] rfl
  have s36 : parties τ36 = parties σ := termsInj ((contractOf f36.sorted).symm.trans ((congrArg stateTerms e36).trans (contractOf f.sorted)))
  have sid36 : value τ36 "sida" = value σ "sida" := congrArg (col 7) e36
  exact ⟨_,_,f36,s36,sid36⟩

theorem origin106at105 {H : Run} {i σ} (f : Fire H.ex i R[106] σ) :
    ∃ j τ, Fire H.ex j R[105] τ ∧ parties τ = parties σ := by
  obtain ⟨_,τ105,f105,e105⟩ := earlier (H := H) f R[106].premises[0] (List.getElem_mem ..) R[105] R[105].conclusions[0] rfl
  have s105 : parties τ105 = parties σ := termsInj ((contractOf f105.sorted).symm.trans ((congrArg stateTerms e105).trans (contractOf f.sorted)))
  exact ⟨_,_,f105,s105⟩

theorem timelyStart {H : Run} {i σ} (f : Fire H.ex i R[11] σ) (honest : ¬ Corrupted H (parties σ)) :
    Finished H (parties σ) ∨ Occ H "AbortA" (parties σ) (value σ "sida") := by
  have event := startAt (H := H) f
  simp only [Occ,Act,args,List.map_cons,List.map_nil,value,classNorm] at event ⊢
  exact timely (H := H) (p := parties σ) (sid := raw σ "sida") (f.sorted ⟨"sida",.msg⟩) event honest

theorem abortSource {H : Run} {p sid} (a : Occ H "AbortA" p sid) :
    ∃ i σ, Fire H.ex i R[37] σ ∧ parties σ = p ∧ value σ "sida" = norm sid := by
  obtain ⟨t,a⟩ := a
  obtain ⟨ep,found,σ,i,f,_,eq⟩ := Execution.fired_of_action (T := deep) H.valid a
  change ep ∈ [(R[37],R[37].actions[1])] at found
  obtain rfl := List.mem_singleton.mp found
  have ct : contract σ = terms p := congrArg (col 2) eq
  exact ⟨i,σ,f,termsInj ((contractOf f.sorted).symm.trans ct),congrArg (col 3) eq⟩

private abbrev names (gr : GroundRuleInstance FV PV E) := gr.conclusions.map (·.name)

theorem different {H : Run} {i j r r' σ τ} (f : Fire H.ex i r σ) (g : Fire H.ex j r' τ)
    (ne : names (r.inst E σ) ≠ names (r'.inst E τ)) : i ≠ j := by
  rintro rfl
  exact ne (congrArg names (f.same.symm.trans g.same))

theorem abortChoice {H : Run} {p sid} (a : Occ H "AbortA" p sid) :
    ∃ i σ, Fire H.ex i R[35] σ ∧ Chosen H i (norm sid) := by
  obtain ⟨_,τ,f,_,sidEq⟩ := abortSource a
  obtain ⟨i,σ,g,_,token⟩ := origin37at35 (H := H) f
  refine ⟨i,σ,g,token.trans sidEq ▸ ?_⟩
  exact choose g R[35].conclusions[1] (List.getElem_mem ..) rfl

theorem normAgain (x : M) : norm (norm x) = norm x := congrArg view (classNorm x)

theorem finish14 {H : Run} {i σ} (f : Fire H.ex i R[14] σ)
    (honest : ¬ Corrupted H (parties σ)) : Finished H (parties σ) := by
  obtain ⟨_,τ,g,ps,sid⟩ := origin14at11 (H := H) f
  rcases timelyStart (H := H) g (ps ▸ honest) with done|aborted
  · exact ps ▸ done
  obtain ⟨j,υ,abort,chosen⟩ := abortChoice aborted
  rw [normAgain] at chosen
  change Chosen H j (value τ "sida") at chosen
  rw [sid] at chosen
  have used := choose (H := H) f R[14].conclusions[0] (List.getElem_mem ..) (by rfl)
  exact (different (H := H) f abort (by intro eq; exact (by decide : ("State_1111111111111" : String) ≠ "Out") (congrArg (fun ns => ns.headD "") eq)) (sameChoice used chosen)).elim

theorem finish25 {H : Run} {i σ} (f : Fire H.ex i R[25] σ)
    (honest : ¬ Corrupted H (parties σ)) : Finished H (parties σ) := by
  obtain ⟨_,τ,g,ps,sid⟩ := origin25at11 (H := H) f
  rcases timelyStart (H := H) g (ps ▸ honest) with done|aborted
  · exact ps ▸ done
  obtain ⟨j,υ,abort,chosen⟩ := abortChoice aborted
  rw [normAgain] at chosen
  change Chosen H j (value τ "sida") at chosen
  rw [sid] at chosen
  have used := choose (H := H) f R[25].conclusions[0] (List.getElem_mem ..) (by rfl)
  exact (different (H := H) f abort (by intro eq; exact (by decide : ("State_11111111112111" : String) ≠ "Out") (congrArg (fun ns => ns.headD "") eq)) (sameChoice used chosen)).elim

theorem finish19 {H : Run} {i σ} (f : Fire H.ex i R[19] σ)
    (honest : ¬ Corrupted H (parties σ)) : Finished H (parties σ) := by
  obtain ⟨_,τ,g,ps,_⟩ := origin19at14 (H := H) f
  exact ps ▸ finish14 (H := H) g (ps ▸ honest)

theorem finish30 {H : Run} {i σ} (f : Fire H.ex i R[30] σ)
    (honest : ¬ Corrupted H (parties σ)) : Finished H (parties σ) := by
  obtain ⟨_,τ,g,ps,_⟩ := origin30at25 (H := H) f
  exact ps ▸ finish25 (H := H) g (ps ▸ honest)

theorem lock81 {H : Run} {i σ} (f : Fire H.ex i R[81] σ) : Locked H i (terms (parties σ)) := by
  refine ⟨value σ "lock6" .fresh,freshBuiltHere f.sorted _,termsBuilt _,?_⟩
  rw [← contractOf f.sorted]
  exact normalized (xs := (R[81].actions[0].inst E σ).args) ((f.firingAt H.valid).action _ (.head _))

theorem lock88 {H : Run} {i σ} (f : Fire H.ex i R[88] σ) : Locked H i (terms (parties σ)) := by
  refine ⟨value σ "lock6" .fresh,freshBuiltHere f.sorted _,termsBuilt _,?_⟩
  rw [← contractOf f.sorted]
  exact normalized (xs := (R[88].actions[0].inst E σ).args) ((f.firingAt H.valid).action _ (.head _))

theorem lock95 {H : Run} {i σ} (f : Fire H.ex i R[95] σ) : Locked H i (terms (parties σ)) := by
  refine ⟨value σ "lock7" .fresh,freshBuiltHere f.sorted _,termsBuilt _,?_⟩
  rw [← contractOf f.sorted]
  exact normalized (xs := (R[95].actions[0].inst E σ).args) ((f.firingAt H.valid).action _ (.head _))

end
end GJMLocks.Fairness
