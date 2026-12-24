import Distribution.examples.asiaccs20_eccDAA.CERTIFY.TPM_DAA_JoinCertify_with_fix_noBSN.ReplayModel
import TamarinDyLean.ProtocolProofs.RegisteredBudget

namespace TPM_DAA_JoinCertify_with_fix_noBSN
open Tamarin.Semantics

-- Platform_Setup consumes the linear TPM_Initialised fact for Bind argument 1.
theorem auto_restriction_one_tpm_per_host_proof : auto_restriction_one_tpm_per_host := by
  intro tr adm θ sorted a _ b _ key hk i j ⟨left, right⟩
  have once := adm.2 deep.restrictions[3] (List.getElem_mem ..) θ sorted key hk
  exact IndexedBudget.uniqueFromAction (T := deep)
    [("TPM_Initialised", 0)] [("Bind", 0)] "TPM_Init"
    (by decide +kernel) (by decide +kernel) adm.1 (key.cls deep.sig.equations)
    (fun p q hp hq => once p q ⟨hp, hq⟩) rfl rfl left right

end TPM_DAA_JoinCertify_with_fix_noBSN
