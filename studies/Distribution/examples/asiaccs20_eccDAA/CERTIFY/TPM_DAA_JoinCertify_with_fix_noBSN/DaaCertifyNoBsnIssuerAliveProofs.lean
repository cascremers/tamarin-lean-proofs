import Distribution.examples.asiaccs20_eccDAA.CERTIFY.TPM_DAA_JoinCertify_with_fix_noBSN.ReplayModel
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.ProtocolProofs.RuleOccurrence

namespace TPM_DAA_JoinCertify_with_fix_noBSN
open Tamarin.Semantics CausalPredecessor

/-- Trace either side of the join to a platform step that logs both Role and Alive. -/
theorem oracle_auth_aliveness_issuer_proof : oracle_auth_aliveness_issuer := by
  intro tr adm θ _ pke _ msg _ i commit
  obtain ⟨j, xs, _, ⟨seen, _⟩, _⟩ :=
    priorArguments deep ⟨"Store_DAA", false, some []⟩ ⟨"Commit", false, some []⟩
      [⟨"Issuer_State_01", false, some []⟩,
       ⟨"EK_FOR_ISSUER", true, some []⟩,
       ⟨"Host_State_02", false, some []⟩,
       ⟨"Host_State_03", false, some []⟩,
       ⟨"Host_State_04", false, some []⟩,
       ⟨"Host_State_05", false, some []⟩,
       ⟨"Host_State_06", false, some []⟩] 2
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      adm.1 commit (k := []) rfl
  obtain ⟨ep, mem, σ, step, hit⟩ := Theory.emitter_of_occurs adm.1 seen
  have check : (deep.emitters "Store_DAA").all (fun e =>
      e.1.actions.any (fun a => a.name == "Alive")) = true := by decide +kernel
  obtain ⟨a, ha, name⟩ := List.any_eq_true.mp (List.all_eq_true.mp check ep mem)
  have alive := step.together a ha
  obtain ⟨ys, built, eq⟩ := deep.action_arguments "Alive" 1
    (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
    (by decide +kernel) adm.1 alive (beq_iff_eq.mp name)
  rw [eq] at alive
  have role : (deep.emitters "Store_DAA").all (fun e =>
      decide (⟨"Role", false, [.pub "Platform"]⟩ ∈ e.1.actions)) = true := by decide +kernel
  have platform := step.together ⟨"Role", false, [.pub "Platform"]⟩
    (of_decide_eq_true (List.all_eq_true.mp role ep mem))
  exact .inl ⟨ys 0, built 0, j, alive, platform⟩

end TPM_DAA_JoinCertify_with_fix_noBSN
