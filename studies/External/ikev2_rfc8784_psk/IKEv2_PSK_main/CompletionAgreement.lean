import External.ikev2_rfc8784_psk.IKEv2_PSK_main.SessionParameters

namespace IKEv2PSK_main.CompletionAgreement
open Tamarin.Semantics PresharedKeys AuthPayload AuthOrigin AuthAgreement SessionParameters
theorem atInitiator {tr : Trace FV PV E} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {xs : List Q} {i} (seen : tr.actionOccursAt (row "IKE_SA_CompletedTightI" xs) i) :
    ∃ j, tr.actionOccursAt (row "IKE_SA_CompletedTightR" xs) j ∧ j < i := by
  obtain ⟨ex,valid,rfl⟩ := valid
  obtain ⟨ep,he,σ,k,fire,rfl,same⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[8],R[8].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨τ,j,lt,peer,agree,_⟩ := initiatorPeer valid fire
  obtain ⟨seed,localMat⟩ := initiator valid fire
  have pm := matching ((parts (localMat.symm.trans agree.material)).2.trans (responder valid peer))
  have eq := congrArg (fun f : GFact FV PV E => f.args) same
  change [cls (v σ "SPI_init"),cls (v σ "SPI_resp"),cls (v σ "n_init"),cls (v σ "n_resp"),
    cls (pub σ "I"),cls (pub σ "R"),cls (v σ "generatedKey")] = xs at eq
  rw [pm.spiI,pm.spiR,pm.nonceI,pm.nonceR,agree.init,agree.resp,agree.material] at eq
  refine ⟨((j+1 : Nat) : Rat),?_,?_⟩
  · rw [← eq]
    exact (peer.firingAt valid).action R[7].actions[3] (List.getElem_mem ..)
  · exact_mod_cast Nat.add_lt_add_right lt 1

theorem atResponder {tr : Trace FV PV E} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {xs : List Q} {i} (seen : tr.actionOccursAt (row "IKE_SA_CompletedTightR" xs) i) :
    ∃ j, tr.actionOccursAt (row "IKE_SA_WeakAgreementI" xs) j ∧ j < i := by
  obtain ⟨ex,valid,rfl⟩ := valid
  obtain ⟨ep,he,σ,k,fire,rfl,same⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[7],R[7].actions[3])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨τ,j,lt,peer,agree,_⟩ := responderPeer valid fire
  have pm := matching ((responder valid fire).symm.trans (parts agree.material).2)
  have eq := congrArg (fun f : GFact FV PV E => f.args) same
  change [cls (v σ "SPI_init"),cls (v σ "SPI_resp"),cls (v σ "n_init"),cls (v σ "n_resp"),
    cls (pub σ "I"),cls (pub σ "R"),cls (materialR σ)] = xs at eq
  rw [pm.spiI,pm.spiR,pm.nonceI,pm.nonceR,agree.init,agree.resp,agree.material] at eq
  refine ⟨((j+1 : Nat) : Rat),?_,?_⟩
  · rw [← eq]
    exact (peer.firingAt valid).action R[6].actions[2] (List.getElem_mem ..)
  · exact_mod_cast Nat.add_lt_add_right lt 1

end IKEv2PSK_main.CompletionAgreement
