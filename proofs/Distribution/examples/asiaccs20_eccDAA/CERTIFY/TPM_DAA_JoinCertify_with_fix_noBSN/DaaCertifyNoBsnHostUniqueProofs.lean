import Distribution.examples.asiaccs20_eccDAA.CERTIFY.TPM_DAA_JoinCertify_with_fix_noBSN.ReplayModel
import TamarinDyLean.ProtocolProofs.RegisteredBudget

namespace TPM_DAA_JoinCertify_with_fix_noBSN
open Tamarin.Semantics

-- Platform_Setup consumes the linear Host_Initialised fact for Bind argument 2.
theorem auto_restriction_one_host_per_tpm_proof : auto_restriction_one_host_per_tpm := by
  intro tr adm θ sorted key hk a _ b _ i j ⟨left, right⟩
  have once := adm.2 deep.restrictions[2] (List.getElem_mem ..) θ sorted key hk
  exact IndexedBudget.uniqueFromAction (T := deep)
    [("Host_Initialised", 0)] [("Bind", 1)] "Host_Init"
    (by decide +kernel) (by decide +kernel) adm.1 (key.cls deep.sig.equations)
    (fun p q hp hq => once p q ⟨hp, hq⟩) rfl rfl left right

end TPM_DAA_JoinCertify_with_fix_noBSN
