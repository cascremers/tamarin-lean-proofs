import External.matter_case.case.Variants.LKGT.PeerCertificates

namespace MatterCASE.AuthenticatedShares
open Tamarin.Semantics Ephemeral FabricKeys SigningKeys Signatures PeerCertificates
set_option maxHeartbeats 1500000

theorem initiator {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (fire : Execution.Fired T ex i R[10] σ) (honest : ¬ LeakBefore ex "Leak_NOsK" (cls (v σ "rNid")) i) :
    Generated ex (cls (v σ "rEphpK")) := by
  obtain ⟨ρ,j,fabric,rootEq⟩ := root valid fire R[10].premises[3] (List.getElem_mem ..) rfl (rootKey := v σ "rootPk") rfl
  have cert := checked adm valid fire R[10].actions[0] (List.getElem_mem ..)
    R[10].actions[0].args[0] R[10].actions[0].args[1] (by decide +kernel) (by decide +kernel) rfl
  obtain ⟨τ,k,registered,nodeEq,keyEq⟩ := commissioned valid fire R[10].premises[1] (List.getElem_mem ..)
    ⟨"certSigR",.msg⟩ R[10].premises[1].args[0] (List.getElem_mem ..) (by decide +kernel)
    (node := v σ "rNid") (pubKey := v σ "pkR") fabric rootEq cert
  have sig := checked adm valid fire R[10].actions[1] (List.getElem_mem ..)
    R[10].actions[1].args[0] R[10].actions[1].args[1] (by decide +kernel) (by decide +kernel) rfl
  exact peerShare valid fire R[10].premises[1] (List.getElem_mem ..)
    ⟨"sig2",.msg⟩ R[10].premises[1].args[0] (List.getElem_mem ..) (by decide +kernel)
    (body := triple (v σ "rNid") (fresh σ "fid") (v σ "pkR")) (certSig := v σ "certSigR")
    (localKey := share (fresh σ "iEphsK")) registered keyEq.symm (fun h => honest (nodeEq ▸ h)) sig

theorem responder {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (fire : Execution.Fired T ex i R[11] σ) (honest : ¬ LeakBefore ex "Leak_NOsK" (cls (v σ "iNid")) i) :
    Generated ex (cls (v σ "iEphpK")) := by
  obtain ⟨ρ,j,fabric,rootEq⟩ := root valid fire R[11].premises[2] (List.getElem_mem ..) rfl (rootKey := v σ "rootPk") rfl
  have cert := checked adm valid fire R[11].actions[0] (List.getElem_mem ..)
    R[11].actions[0].args[0] R[11].actions[0].args[1] (by decide +kernel) (by decide +kernel) rfl
  obtain ⟨τ,k,registered,nodeEq,keyEq⟩ := commissioned valid fire R[11].premises[1] (List.getElem_mem ..)
    ⟨"certSigI",.msg⟩ R[11].premises[1].args[0] (List.getElem_mem ..) (by decide +kernel)
    (node := v σ "iNid") (pubKey := v σ "pkI") fabric rootEq cert
  have sig := checked adm valid fire R[11].actions[1] (List.getElem_mem ..)
    R[11].actions[1].args[0] R[11].actions[1].args[1] (by decide +kernel) (by decide +kernel) rfl
  exact peerShare valid fire R[11].premises[1] (List.getElem_mem ..)
    ⟨"sig3",.msg⟩ R[11].premises[1].args[0] (List.getElem_mem ..) (by decide +kernel)
    (body := triple (v σ "iNid") (fresh σ "fid") (v σ "pkI")) (certSig := v σ "certSigI")
    (localKey := share (fresh σ "rEphsK")) registered keyEq.symm (fun h => honest (nodeEq ▸ h)) sig

end MatterCASE.AuthenticatedShares
