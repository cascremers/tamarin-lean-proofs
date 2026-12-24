import Distribution.examples.asiaccs20_eccDAA.CERTIFY.TPM_DAA_JoinCertify_with_fix_noBSN.ReplayModel
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace TPM_DAA_JoinCertify_with_fix_noBSN
open Tamarin.Semantics CausalPredecessor

/-- Both commit rules require the public key installed by the issuer. -/
theorem oracle_auth_aliveness_host_very_weak_proof : oracle_auth_aliveness_host_very_weak := by
  intro tr adm θ _ pke _ msg _ i commit
  obtain ⟨j, xs, _, ⟨seen, _⟩, _⟩ :=
    priorArguments deep ⟨"Issuer_Init", false, some []⟩ ⟨"Commit", false, some []⟩
      [⟨"Pk", true, some []⟩] 1
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      adm.1 commit (k := []) rfl
  obtain ⟨pat, mem, σ, _, hit⟩ := Theory.action_origin adm.1 seen
  change pat ∈ [⟨"Issuer_Init", false, [.pub "Issuer"]⟩] at mem
  obtain rfl := List.mem_singleton.mp mem
  rw [← hit] at seen
  exact .inl ⟨j, seen⟩

end TPM_DAA_JoinCertify_with_fix_noBSN
