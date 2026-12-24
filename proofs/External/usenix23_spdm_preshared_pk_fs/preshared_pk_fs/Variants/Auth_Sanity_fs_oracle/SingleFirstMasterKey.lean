import External.usenix23_spdm_preshared_pk_fs.preshared_pk_fs.Variants.Auth_Sanity_fs_oracle.Theory
import TamarinDyLean.ProtocolProofs.IndexedBudget
import TamarinDyLean.Replay.Kernel

namespace spdm_pk_fs.SingleFirstMasterKey
open Tamarin.Semantics

theorem proof : spdm_pk_fs.SingleFirstMasterKey := by
  intro tr adm θ _ tid _ sid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i j ⟨left,right⟩
  exact IndexedBudget.uniqueTime (T := spdm_pk_fs.deep)
    [("KeyExchangeInit",0),("KeyExchangeResp",0)] [("FirstMasterSecret",1)]
    (by decide +kernel) (by decide +kernel) adm.1 (Msg.cls spdm_pk_fs.deep.sig.equations sid)
    rfl rfl left right

#tamarin_check_axioms proof
end spdm_pk_fs.SingleFirstMasterKey
