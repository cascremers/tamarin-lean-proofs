import Distribution.examples.asiaccs20_eccDAA.CERTIFY.TPM_DAA_JoinCertify_with_fix_noBSN.ReplayModel
import Distribution.examples.asiaccs20_eccDAA.Shared.DaaEndorsement

namespace TPM_DAA_JoinCertify_with_fix_noBSN
open Tamarin.Semantics CausalPredecessor

theorem auto_restricition_pke_comes_from_tpm_proof : auto_restricition_pke_comes_from_tpm := by
  intro tr adm θ _ pke _ i seen
  have ok : DaaEndorsement.shape.Respects deep.sig.equations := by
    intro e mem σ
    repeat first
      | obtain rfl | mem := List.mem_cons.mp mem
      | exact (List.not_mem_nil mem).elim
      | rfl
  exact DaaEndorsement.origin (T := deep) ok (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
    adm.1 (pke := pke) seen

end TPM_DAA_JoinCertify_with_fix_noBSN
