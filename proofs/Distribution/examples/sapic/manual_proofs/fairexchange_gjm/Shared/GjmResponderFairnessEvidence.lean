import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_fairnessB.GjmFairnessBInitiatorFairnessProofs
import Generated.SemanticResults.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_fairnessB.GjmFairnessBResponderTimelinessProofs
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.GjmResponderFairnessCommands

run_cmd GjmResponderFairnessCommands.preservation

namespace GJMLocks.Fairness.Responder
open Tamarin.Semantics Response
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

abbrev CorruptedB (H : Run) (p : Parties) := ∃ i, Act H.ex "Corrupt" [.pub p.b] i
abbrev FinishedB (H : Run) (p : Parties) := ∃ sid, Built sid ∧ Occ H "ContractB" p sid
abbrev BSource (H : Run) (p : Parties) (φ : Phase) :=
  ∃ n, ∃ hn : n < R.length, n ∈ Responder.barriers φ ∧ ∃ i σ, Fire H.ex i (R[n]'hn) σ ∧ parties σ = p

private def excludeB {H : Run} {p φ} (none : ¬ BSource H p φ) (honest : ¬ CorruptedB H p)
    (mode : signer p φ = .name p.b ∨ φ = .abort) : Responder.History p φ where
  toRun := H
  gate n hn enabled fire m := none ⟨n,hn,enabled,_,_,fire,Fairness.partiesEq fire.sorted m⟩
  leak := by
    intro i r σ fire occ m
    rw [pubView fire.sorted] at m
    rcases mode with id|rfl
    · rw [id] at m
      have eq := (pubForm fire.sorted "x").trans (congrArg Term.pub (View.name.inj m))
      apply honest
      have ev := (fire.firingAt H.valid).action _ occ
      change Act H.ex "Corrupt" [raw σ "x" .pub] _ at ev
      rw [eq] at ev
      exact ⟨_,ev⟩
    · contradiction

private theorem inputB {φ p} (h : Responder.History p φ)
    (preserve : ∀ r ∈ R ++ [freshRule], Responder.Preserves φ r)
    {i r σ} (f : Fire h.ex i r σ) (q : Tamarin.Semantics.Fact TheoryTerm) (mem : q ∈ r.premises) :
    Responder.tracked p φ (q.inst E σ) :=
  f.premise_invariant h.valid (Responder.tracked p φ) (fun fire hr => preserve _ hr h fire) q mem

private abbrev scopeView (σ : GS) := View.pair (obs (raw σ "A" .pub)) (.pair (obs (raw σ "B" .pub))
  (.pair (obs (raw σ "TEXT" .pub)) (.pair (cst "TTP") (obs (raw σ "TTP" .pub)))))
private abbrev sigB (σ : GS) := View.signed (.pair (scopeView σ) (cst "2")) (.key (obs (raw σ "B" .pub)))
private abbrev cert (σ : GS) := View.signed (.signed (.pair (scopeView σ) (.pair (obs (raw σ "A" .pub))
  (.pair (obs (raw σ "B" .pub)) (cst "abort")))) (.key (cst "A")))
  (.key (.pair (cst "TTP") (obs (raw σ "TTP" .pub))))

theorem judgeSourcesB {H : Run} {i σ} (f : Fire H.ex i R[105] σ) (honest : ¬ CorruptedB H (parties σ))
    {φ} (mode : φ = .startB ∨ φ = .plainB) : BSource H (parties σ) φ := by
  apply Classical.byContradiction
  intro absent
  have identity : signer (parties σ) φ = .name (parties σ).b ∨ φ = .abort := by
    rcases mode with rfl|rfl <;> exact .inl rfl
  let h := excludeB absent honest identity
  have preserve : ∀ r ∈ R ++ [freshRule], Responder.Preserves φ r := by
    rcases mode with rfl|rfl
    · exact preserves_startB
    · exact preserves_plainB
  have safe : Safe (parties σ) φ (sigB σ) :=
    (inputB h preserve f R[105].premises[2] (List.getElem_mem ..)).1.1.2.2
  rcases mode with rfl|rfl <;>
    exact safe.2 (by simp [scopeView,sigB,pubView f.sorted,body,signer,parties,scope])

private abbrev roleEvent (name : String) : Tamarin.Semantics.Fact TheoryTerm :=
  ⟨name,false,R[46].actions[1].args⟩

private theorem eventAt {H : Run} {i r σ name} (fire : Fire H.ex i r σ) (member : roleEvent name ∈ r.actions) :
    Occ H name (parties σ) (raw σ "sidb") := by
  have act := normalized (xs := ((roleEvent name).inst E σ).args) ((fire.firingAt H.valid).action _ member)
  change Act H.ex name [value σ "A" .pub,value σ "B" .pub,contract σ,value σ "sidb"] _ at act
  rw [contractOf fire.sorted,publicNorm fire.sorted "A",publicNorm fire.sorted "B"] at act
  refine ⟨tick i,?_⟩
  simpa only [args,Act,value,List.map_cons,List.map_nil,classNorm] using act

private theorem timelyB {H : Run} {i r σ} (fire : Fire H.ex i r σ) (start : roleEvent "StartB" ∈ r.actions)
    (honest : ¬ CorruptedB H (parties σ)) : FinishedB H (parties σ) ∨ Occ H "AbortB" (parties σ) (raw σ "sidb") := by
  obtain ⟨t,event⟩ := eventAt (H := H) fire start
  let p := parties σ
  have out := timelinessB.holds H.ex.trace H.adm H.θ H.sorted t (.pub p.a) (.pub _)
    (.pub p.b) (.pub _) (terms p) (termsBuilt p) (raw σ "sidb") (fire.sorted ⟨"sidb",.msg⟩) event
  rcases out with (done|abort)|corrupt
  · exact .inl ⟨_,fire.sorted ⟨"sidb",.msg⟩,done⟩
  · exact .inr abort
  · exact (honest corrupt).elim


private theorem abortInput {H : Run} {p sid} (e : Occ H "AbortB" p sid) :
    ∃ i σ, (Fire H.ex i R[54] σ ∨ Fire H.ex i R[72] σ) ∧ parties σ = p := by
  obtain ⟨t,a⟩ := e
  obtain ⟨ep,found,τ,_,event,_,eq⟩ := Execution.fired_of_action (T := deep) H.valid a
  change ep ∈ [(R[55],R[55].actions[1]),(R[73],R[73].actions[1])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl
  · have ct : contract τ = terms p := congrArg (col 2) eq
    obtain ⟨j,σ,f,edge⟩ := earlier (H := H) event R[55].premises[0] (.head _) R[54] R[54].conclusions[0] rfl
    have same : contract σ = contract τ := congrArg stateTerms edge
    exact ⟨j,σ,Or.inl f,termsInj ((contractOf f.sorted).symm.trans (same.trans ct))⟩
  · have ct : contract τ = terms p := congrArg (col 2) eq
    obtain ⟨j,σ,f,edge⟩ := earlier (H := H) event R[73].premises[0] (.head _) R[72] R[72].conclusions[0] rfl
    have same : contract σ = contract τ := congrArg stateTerms edge
    exact ⟨j,σ,Or.inr f,termsInj ((contractOf f.sorted).symm.trans (same.trans ct))⟩

theorem abortSourcesB {H : Run} {p sid} (e : Occ H "AbortB" p sid) (honest : ¬ CorruptedB H p) :
    BSource H p .abort := by
  obtain ⟨i,σ,step,rfl⟩ := abortInput e
  apply Classical.byContradiction
  intro absent
  let h := excludeB absent honest (.inr rfl)
  have safe : Safe (parties σ) .abort (cert σ) := by
    rcases step with f|f
    · exact (inputB h Responder.preserves_abort f R[54].premises[2] (List.getElem_mem ..)).1.1.2.2
    · exact (inputB h Responder.preserves_abort f R[72].premises[2] (List.getElem_mem ..)).1.1.2.2
  exact safe.2 (by simp [cert,scopeView,pubView (step.elim (·.sorted) (·.sorted)),body,parties,scope,signer])

theorem judgeFinishB {H : Run} {i σ} (f : Fire H.ex i R[105] σ) (honest : ¬ CorruptedB H (parties σ)) :
    FinishedB H (parties σ) := by
  obtain ⟨n,hn,member,j,τ,start,ps⟩ := judgeSourcesB f honest (.inl rfl)
  have outcome : FinishedB H (parties τ) ∨ Occ H "AbortB" (parties τ) (raw τ "sidb") := by
    change n ∈ [46,64] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl <;> exact timelyB (H := H) start (.tail _ (.head _)) (ps ▸ honest)
  rcases outcome with done|aborted
  · exact ps ▸ done
  have locked : Fairness.Source H (parties σ) .abort := abortSourcesB (ps ▸ aborted : Occ H "AbortB" (parties σ) _) honest
  obtain ⟨n,hn,member,k,υ,issued,params⟩ := judgeSourcesB f honest (.inr rfl)
  change n ∈ [49,59,67,77,88,95] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,issued.sorted ⟨"sidb",.msg⟩,params ▸ eventAt (H := H) issued (.tail _ (.head _))⟩
  · exact ⟨_,issued.sorted ⟨"sidb",.msg⟩,params ▸ eventAt (H := H) issued (.tail _ (.head _))⟩
  · exact ⟨_,issued.sorted ⟨"sidb",.msg⟩,params ▸ eventAt (H := H) issued (.tail _ (.head _))⟩
  · exact ⟨_,issued.sorted ⟨"sidb",.msg⟩,params ▸ eventAt (H := H) issued (.tail _ (.head _))⟩
  · exact ((noResolution locked params).1 issued).elim
  · exact ((noResolution locked params).2 issued).elim

end
end GJMLocks.Fairness.Responder
