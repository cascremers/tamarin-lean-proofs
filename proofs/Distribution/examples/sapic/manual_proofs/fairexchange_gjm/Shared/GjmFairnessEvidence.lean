import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.GjmFairnessSessions
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.GjmFairnessPreservation

namespace GJMLocks.Fairness
open Tamarin.Semantics Response
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

abbrev Source (H : Run) (p : Parties) (φ : Phase) :=
  ∃ n, ∃ hn : n < R.length, n ∈ barriers φ ∧ ∃ i σ, Fire H.ex i (R[n]'hn) σ ∧ parties σ = p

theorem partiesEq {p : Parties} {σ : GS} (s : σ.RespectsSorts deep.sig) (m : hit p σ) : parties σ = p := by
  simp only [hit,Matches,pubView s,View.name.injEq] at m
  cases p
  obtain ⟨a,b,c,d⟩ := m
  unfold parties; simp only at a b c d
  rw [a,b,c,d]

def exclude {H : Run} {p φ} (none : ¬ Source H p φ) (honest : ¬ Corrupted H p)
    (mode : signer p φ = .name p.a ∨ φ = .abort) : History p φ where
  toRun := H
  gate n hn enabled fire m := none ⟨n,hn,enabled,_,_,fire,partiesEq fire.sorted m⟩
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

theorem input {φ p} (h : History p φ) (preserve : ∀ r ∈ R ++ [freshRule], Preserves φ r)
    {i r σ} (f : Fire h.ex i r σ) (q : Tamarin.Semantics.Fact TheoryTerm) (mem : q ∈ r.premises) :
    tracked p φ (q.inst E σ) :=
  f.premise_invariant h.valid (tracked p φ) (fun fire hr => preserve _ hr h fire) q mem

private abbrev scopeAt (σ : GS) := View.pair (obs (raw σ "A" .pub)) (.pair (obs (raw σ "B" .pub))
  (.pair (obs (raw σ "TEXT" .pub)) (.pair (cst "TTP") (obs (raw σ "TTP" .pub)))))
private abbrev signatureAt (σ : GS) :=
  View.signed (.pair (scopeAt σ) (cst "1")) (.key (obs (raw σ "A" .pub)))
private abbrev abortAt (σ : GS) :=
  View.signed (.signed (.pair (scopeAt σ) (.pair (obs (raw σ "A" .pub))
    (.pair (obs (raw σ "B" .pub)) (cst "abort")))) (.key (cst "A")))
    (.key (.pair (cst "TTP") (obs (raw σ "TTP" .pub))))

theorem judgeSources {H : Run} {i σ} (f : Fire H.ex i R[105] σ) (honest : ¬ Corrupted H (parties σ))
    {φ} (mode : φ = .startA ∨ φ = .plainA) : Source H (parties σ) φ := by
  apply Classical.byContradiction
  intro absent
  have identity : signer (parties σ) φ = .name (parties σ).a ∨ φ = .abort := by
    rcases mode with rfl|rfl <;> exact .inl rfl
  let h := exclude absent honest identity
  have preserve : ∀ r ∈ R ++ [freshRule], Preserves φ r := by
    rcases mode with rfl|rfl
    · exact preserves_startA
    · exact preserves_plainA
  have safe : Safe (parties σ) φ (signatureAt σ) :=
    (input h preserve f R[105].premises[2] (List.getElem_mem ..)).1.1.2.1
  rcases mode with rfl|rfl <;>
    exact safe.2 (by simp [scopeAt,signatureAt,pubView f.sorted,body,signer,parties,scope])

theorem abortSources {H : Run} {p sid} (e : Occ H "AbortA" p sid) (honest : ¬ Corrupted H p) :
    Source H p .abort := by
  obtain ⟨_,τ,aborted,pt,_⟩ := abortSource e
  obtain ⟨_,σ,f,ps,_⟩ := origin37at36 (H := H) aborted
  obtain rfl := (ps.trans pt).symm
  apply Classical.byContradiction
  intro absent
  let h := exclude absent honest (.inr rfl)
  have safe : Safe (parties σ) .abort (abortAt σ) :=
    (input h preserves_abort f R[36].premises[2] (List.getElem_mem ..)).1.1.2.2
  exact safe.2 (by simp [abortAt,scopeAt,pubView f.sorted,body,parties,scope,signer])

/-- The single contract lock makes a resolution and an abort grant mutually exclusive. -/
theorem noResolution {H : Run} {p} (a : Source H p .abort) {i σ} (params : parties σ = p) :
    ¬ Fire H.ex i R[88] σ ∧ ¬ Fire H.ex i R[95] σ := by
  obtain ⟨n,hn,member,j,τ,abort,pt⟩ := a
  change n ∈ [81] at member
  obtain rfl := List.mem_singleton.mp member
  have locked : Locked H j (terms (parties σ)) := (pt.trans params.symm) ▸ lock81 (H := H) abort
  constructor
  · intro f
    have ne := different (H := H) abort f (by intro eq; exact
      (by decide : ("State_111112111" : String) ≠ "State_1111122111") (congrArg (fun ns => ns.headD "") eq))
    exact ne (oneLock locked (lock88 (H := H) f))
  · intro f
    have ne := different (H := H) abort f (by intro eq; exact
      (by decide : ("State_111112111" : String) ≠ "State_1111122211") (congrArg (fun ns => ns.headD "") eq))
    exact ne (oneLock locked (lock95 (H := H) f))

theorem judgeFinish {H : Run} {i σ} (f : Fire H.ex i R[105] σ) (honest : ¬ Corrupted H (parties σ)) :
    Finished H (parties σ) := by
  obtain ⟨n,hn,member,j,τ,start,ps⟩ := judgeSources f honest (.inl rfl)
  change n ∈ [11] at member
  obtain rfl := List.mem_singleton.mp member
  rcases timelyStart (H := H) start (ps ▸ honest) with done|aborted
  · exact ps ▸ done
  have locked := abortSources (ps ▸ aborted : Occ H "AbortA" (parties σ) _) honest
  obtain ⟨n,hn,member,k,υ,issued,params⟩ := judgeSources f honest (.inr rfl)
  change n ∈ [14,19,25,30,88,95] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact params ▸ finish14 (H := H) issued (params ▸ honest)
  · exact params ▸ finish19 (H := H) issued (params ▸ honest)
  · exact params ▸ finish25 (H := H) issued (params ▸ honest)
  · exact params ▸ finish30 (H := H) issued (params ▸ honest)
  · exact ((noResolution locked params).1 issued).elim
  · exact ((noResolution locked params).2 issued).elim

end
end GJMLocks.Fairness
