import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_timelinessB.Theory
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_timelinessB.GjmSignaturePreservation

namespace GJMLocks
open Tamarin.Semantics ResponderSignature

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- A resolution attempt for Bob's private contract signature implies either the matching
responder start or a corruption of Bob. -/
theorem helperB_proof : helperB := by
  apply helperB.semantics_iff.1
  intro tr adm θ ht i a ha b hb m hm ev
  obtain ⟨ex,valid,rfl⟩ := adm.1
  change ex.trace.actionOccursAt ⟨"AtriesResolve",false,[Q a,Q b,Q m]⟩ i at ev
  change (∃ j, ex.trace.actionOccursAt ⟨"Bstarted",false,[Q a,Q b,Q m]⟩ j) ∨
    ∃ k, ex.trace.actionOccursAt ⟨"Corrupt",false,[Q b]⟩ k
  obtain ⟨ep,he,σ,j,fire,rfl,same⟩ := Execution.fired_of_action (T := deep) valid ev
  change ep ∈ [(R[91], R[91].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have matched : Matches (params σ) (v (pubVar σ "A")) (v (pubVar σ "B"))
      (v (pubVar σ "TEXT")) (v (pubVar σ "TTP")) := by
    simp only [Matches,pubView fire.sorted,and_self]
  have args : (startEvent.inst E σ).args = [Q a,Q b,Q m] := congrArg Fact.args same
  have bEq : Q (pubVar σ "B") = Q b := by
    have eq := congrArg (fun xs => xs[1]?) args
    exact Option.some.inj eq
  apply Classical.byContradiction
  intro absent
  let h : History := { params σ with
    ex := ex, valid := valid
    noStart := by
      intro t event
      apply absent
      left
      refine ⟨t,?_⟩
      rw [← startEq fire.sorted matched] at event
      have eq : startEvent.inst E σ = ⟨"Bstarted",false,[Q a,Q b,Q m]⟩ :=
        congrArg (fun xs => (⟨"Bstarted",false,xs⟩ : GFact FV PV E)) args
      exact eq ▸ event
    noCorrupt := by
      intro t event
      apply absent
      right
      refine ⟨t,?_⟩
      change ex.trace.actionOccursAt ⟨"Corrupt",false,[Q (.pub (nameOf (pubVar σ "B")))]⟩ t at event
      rwa [← pubForm fire.sorted "B", bEq] at event }
  have invariant := Execution.valid_action_invariant (T := deep) h.valid (state h.toTarget)
    (fun f mem => preserves _ mem h f) ((fire.firingAt valid).action R[91].actions[1] (.tail _ (.head _)))
  change (Safe (params σ) _ ∧ Safe (params σ) _ ∧
    Safe (params σ) (.signed (.pair (.pair (v (pubVar σ "A")) (.pair (v (pubVar σ "B"))
      (.pair (v (pubVar σ "TEXT")) (.pair (.name "TTP".toUTF8) (v (pubVar σ "TTP"))))))
      (.name "2".toUTF8)) (.key (v (pubVar σ "B")))) ∧ True) ∧ True at invariant
  apply invariant.1.2.2.1.2
  simp only [pubView fire.sorted,params,body,and_self]
end GJMLocks
