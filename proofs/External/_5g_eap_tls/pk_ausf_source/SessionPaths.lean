import External._5g_eap_tls.pk_ausf_source.ProtectedChannel
import TamarinDyLean.ProtocolProofs.ExecutionAgreement
import TamarinDyLean.ProtocolProofs.FreeConstructors
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace «5G_EAP_TLS».Channel
open Tamarin.Semantics TupleTags

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem signature : TagSignature FV PV E := ⟨by decide +kernel, by decide +kernel, litInj⟩

theorem sessionSig : TamarinDyLean.SigOK sourceTheory.sig :=
  TamarinDyLean.SigOK.of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

theorem sessionTransmission {ex : Execution FV PV E} (valid : ex.Valid sourceTheory.sig sourceTheory.protocolAndDeductionRules)
    {i r σ} (fire : Execution.Fired sourceTheory ex i r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (name : p.name = "In_S")
    (tags : List Tag) (seen : ∀ tag ∈ tags, tag.holds (p.inst E σ).args) :
    ∃ ep ∈ (sourceTheory.producers "Out_S").filter (fun ep => tags.all (fun tag => tag.fits ep.2)),
      ∃ τ u, u < i ∧ Execution.Fired sourceTheory ex u ep.1 τ ∧ (ep.2.inst E τ).args = (p.inst E σ).args := by
  obtain ⟨ep,he,τ,u,lt1,deliver,eq1⟩ := fire.origin valid p hp
  rw [name] at he
  change ep ∈ [(sourceTheory.rules[1],sourceTheory.rules[1].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,ρ,v,lt2,transport,eq2⟩ := deliver.origin valid sourceTheory.rules[1].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[0],sourceTheory.rules[0].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,π,w,lt3,send,eq3⟩ := transport.origin valid sourceTheory.rules[0].premises[0] (List.getElem_mem ..)
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  have a2 := congrArg (fun f : GFact FV PV E => f.args) eq2
  have a3 := congrArg (fun f : GFact FV PV E => f.args) eq3
  have same : (ep.2.inst E π).args = (p.inst E σ).args := a3.trans (a2.trans a1)
  exact ⟨ep,List.mem_filter.mpr ⟨he,signature.fits tags same seen⟩,π,w,by omega,send,same⟩

end «5G_EAP_TLS».Channel
