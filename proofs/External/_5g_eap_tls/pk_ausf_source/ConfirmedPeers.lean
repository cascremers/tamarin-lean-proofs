import External._5g_eap_tls.pk_ausf_source.ConfirmationPaths
import External._5g_eap_tls.pk_ausf_source.KeyConfirmation
import External._5g_eap_tls.pk_ausf_source.SessionKeyProtection

namespace «5G_EAP_TLS».ConfirmedPeers
open Tamarin.Semantics «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin
open «5G_EAP_TLS».SessionKeyMatch (derived Silent keys silentOf)
open «5G_EAP_TLS».ConfirmationPaths (stored Link)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Unrevealed (ex : Exe) (σ : GSubst FV PV) : Prop where
  au : Silent ex (v σ "idAUSF")
  sub : Silent ex (v σ "supi")

abbrev Earlier (ex : Exe) (i : Nat) (σ : GSubst FV PV) (r : Rule) (key : GSubst FV PV → M) :=
  ∃ j τ, j < i ∧ Execution.Fired T ex j r τ ∧ Link τ σ (key τ) (stored σ)

private theorem sender {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) {i σ τ} (network : Bool)
    (recv : Execution.Fired T ex i (KeyConfirmation.rule network) τ)
    (protectedKey : SessionKeyProtection.Protected ex (cls (v σ "idAUSF")) (cls (v σ "supi")) (cls (stored τ)))
    (quiet : Unrevealed ex σ) :
    ∃ j π, j < i ∧ Execution.Fired T ex j (KeyConfirmation.origin network) π ∧ cls (KeyConfirmation.key network π) = cls (stored τ) := by
  rcases protectedKey with ⟨C,au,secret⟩ | ⟨x,_,sub,t,leak⟩
  · exact KeyConfirmation.source C adm network recv (fun _ _ => silentOf au quiet.au _) secret
  · exact (silentOf sub quiet.sub t leak).elim

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
/-- A confirmed handset has an earlier SEAF key grant and an earlier AUSF
success with the same subscriber, AUSF, serving network and network key. -/
theorem handset (adm : T.IsAdmissibleTrace ex.trace) {i σ} (finish : Execution.Fired T ex i R[35] σ)
    (quiet : Unrevealed ex σ) : Earlier ex i σ R[29] stored ∧ Earlier ex i σ R[28] derived := by
  obtain ⟨c,χ,_,client,localLink⟩ := ConfirmationPaths.handset valid finish
  obtain ⟨a,α,lt1,confirm,key⟩ := sender adm true finish (SessionKeyProtection.handsetConfirmed valid finish) quiet
  obtain ⟨b,β,lt2,ack,ab⟩ := ConfirmationPaths.completedNetwork valid confirm
  obtain ⟨d,δ,lt3,accept,bd⟩ := ConfirmationPaths.network valid ack
  obtain ⟨s,ρ,lt4,server,ds⟩ := ConfirmationPaths.grant valid accept
  let net := bd.trans ab
  let path := ds.trans net
  have common : cls (derived χ) = cls (derived ρ) := localLink.key.trans (path.key.trans key).symm
  obtain ⟨au,sub⟩ := SessionKeyMatch.fromClient valid adm client server common (silentOf localLink.au quiet.au)
  have link : Link ρ σ (derived ρ) (stored σ) := ⟨au.symm.trans localLink.au,sub.symm.trans localLink.sub,
    (keys common).2.symm.trans localLink.sn,path.key.trans key⟩
  exact ⟨⟨d,δ,by omega,accept,ds.au.symm.trans link.au,ds.sub.symm.trans link.sub,ds.sn.symm.trans link.sn,net.key.trans key⟩,
    ⟨s,ρ,by omega,server,link⟩⟩

include valid in
/-- The SEAF's accepted confirmation has an earlier handset success for its
locally stored subscriber and network. -/
theorem network (adm : T.IsAdmissibleTrace ex.trace) {i σ} (finish : Execution.Fired T ex i R[31] σ)
    (quiet : Unrevealed ex σ) : Earlier ex i σ R[30] derived := by
  obtain ⟨a,α,lt1,accept,localLink⟩ := ConfirmationPaths.network valid finish
  obtain ⟨s,ρ,_,server,grant⟩ := ConfirmationPaths.grant valid accept
  let path := grant.trans localLink
  have protectedKey := SessionKeyProtection.network valid adm accept
  obtain ⟨c,χ,lt,client,key⟩ := sender adm false finish (σ := σ) (by
    change SessionKeyProtection.Protected ex (cls (v σ "idAUSF")) (cls (v σ "supi")) (cls (stored σ))
    rw [← localLink.au,← localLink.sub,← localLink.key]
    exact protectedKey) quiet
  have common := key.trans path.key.symm
  obtain ⟨au,sub⟩ := SessionKeyMatch.fromServer valid adm client server common (silentOf path.sub quiet.sub)
  exact ⟨c,χ,lt,client,au.trans path.au,sub.trans path.sub,(keys common).2.trans path.sn,key⟩

include valid in
/-- The AUSF's acknowledgement on its protected channel carries a SEAF
confirmation for the key originally granted by the AUSF. -/
theorem server (adm : T.IsAdmissibleTrace ex.trace) {i σ} (finish : Execution.Fired T ex i R[32] σ)
    (quiet : Unrevealed ex σ) : Earlier ex i σ R[30] derived := by
  obtain ⟨s,ρ,_,issued,localLink⟩ := ConfirmationPaths.server valid finish
  obtain ⟨a,α,lt1,ack,ak⟩ := ConfirmationPaths.serverAcknowledged valid finish
  have protectedKey := SessionKeyProtection.serverConfirmed valid adm finish
  obtain ⟨c,χ,lt2,client,key⟩ := sender adm false ack (σ := σ) (by rw [ak]; exact protectedKey) quiet
  have common := (key.trans ak).trans localLink.key.symm
  obtain ⟨au,sub⟩ := SessionKeyMatch.fromServer valid adm client issued common (silentOf localLink.sub quiet.sub)
  exact ⟨c,χ,by omega,client,au.trans localLink.au,sub.trans localLink.sub,(keys common).2.trans localLink.sn,key.trans ak⟩

end «5G_EAP_TLS».ConfirmedPeers
