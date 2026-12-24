import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.InitiatorSecret
import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.ResponderSecret
import External.usenix23_spdm_preshared_pk_fs.preshared_pk_fs.Variants.Auth_Sanity_fs_oracle.Unrestricted

namespace spdm_pk_fs.secretfirst
open Tamarin.Semantics GroundExecution spdm_pk_auth PeerCredentials SignedRecord HandshakeSecrets StatePhases

theorem protectedFirst {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (adm : T.IsAdmissibleTrace ex.trace) {tid sid bsid i r secret t}
    (seen : ex.trace.actionOccursAt (row "FirstMasterSecret" [tid,sid,bsid,i,r,secret]) t) :
    DHObservation.marked (view ex secret) = true := by
  obtain ⟨ep,he,σ,k,fire,_,eq⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[18],R[18].actions[11]),(R[19],R[19].actions[8])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · have hidden := ResponderSecret.hidden valid adm fire
    have key : cls (R[18].actions[11].args[5].inst σ) = secret := Option.some.inj (col eq 5)
    rw [← key]
    change (((DHObservation.marked (view ex (cls (v σ "handshake_secret"))) || false) || false) || false) = true
    unfold Protected at hidden
    rw [hidden]
    rfl
  · have hidden := InitiatorSecret.hidden valid adm fire
    have key : cls (R[19].actions[8].args[5].inst σ) = secret := Option.some.inj (col eq 5)
    rw [← key]
    change (((DHObservation.marked (view ex (cls (v σ "handshake_secret"))) || false) || false) || false) = true
    unfold Protected at hidden
    rw [hidden]
    rfl

theorem unknown {tr : Trace FV PV T.sig.equations} (adm : T.IsAdmissibleTrace tr)
    {tid sid bsid i r secret t u}
    (seen : tr.actionOccursAt (row "FirstMasterSecret" [tid,sid,bsid,i,r,secret]) t)
    (known : tr.actionOccursAt (row "K" [secret]) u) : False := by
  obtain ⟨ex,valid,rfl⟩ := adm.1
  have marked := protectedFirst valid adm seen
  exact Bool.noConfusion (marked.symm.trans ((HandshakeNetwork.network valid known []).2))

theorem proof : spdm_pk_fs.secretfirst := by
  rintro tr adm θ _ sid _ tid _ bsid _ i _ r _ secret _ t seen ⟨u,known⟩
  exact unknown (unrestricted adm) seen known

#tamarin_check_axioms proof
end spdm_pk_fs.secretfirst
