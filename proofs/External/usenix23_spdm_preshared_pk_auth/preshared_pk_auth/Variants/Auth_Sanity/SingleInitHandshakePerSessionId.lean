import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.Trace
import TamarinDyLean.ProtocolProofs.PrefixBudget

namespace spdm_pk_auth.SingleInitHandshakePerSessionId
open Tamarin.Semantics GroundExecution
private abbrev T := spdm_pk_auth.deep
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) T.sig.equations

theorem proof : spdm_pk_auth.SingleInitHandshakePerSessionId := by
  intro tr adm θ _ msg_sid _ msg_tid1 _ msg_tid2 _ msg_oidI1 _ msg_oidI2 _ msg_oidR1 _ msg_oidR2 _ msg_somepkR1 _ msg_somepkR2 _ msg_secret1 _ msg_secret2 _ time_i time_j ⟨first,second⟩
  let flow : PrefixBudget.Flow := ⟨["KeyExchangeInit"],"SesssionMajorSecretInit",1,⟨"sid",.fresh⟩⟩
  apply flow.uniqueTime (T := T) (by decide +kernel) (by decide +kernel) _ adm.1
    (cls msg_sid) [] rfl rfl rfl rfl first second
  intro a b same
  apply String.toByteArray_inj.mp
  apply Classical.byContradiction
  intro different
  exact distinctFreeMessages _ _ rfl rfl (fun eq => different (Term.pub.inj eq)) same

#tamarin_check_axioms proof
end spdm_pk_auth.SingleInitHandshakePerSessionId
