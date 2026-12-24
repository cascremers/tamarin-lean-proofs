import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.Path
import TamarinDyLean.ProtocolProofs.ExecutionAgreement
import TamarinDyLean.ProtocolProofs.FreeConstructors
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace CP_5G_Prose_authentication_protocol.Path
open Tamarin.Semantics

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem sessionSig : TamarinDyLean.SigOK sourceTheory.sig :=
  TamarinDyLean.SigOK.of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

theorem sessionTransmission {ex : Execution FV PV E} (valid : ex.Valid sourceTheory.sig sourceTheory.protocolAndDeductionRules)
    (clean : ¬ Revealed ex.trace) {i r σ} (fire : Execution.Fired sourceTheory ex i r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (name : p.name = "RcvS") (tag : String) (body : M)
    (payload : (p.inst E σ).args[3]? = some (cls (pair (lit tag) body))) :
    ∃ ep ∈ (sourceTheory.producers "SndS").filter (TamarinDyLean.channelTagFits 3 tag),
      ∃ τ j, j < i ∧ Execution.Fired sourceTheory ex j ep.1 τ ∧ (ep.2.inst E τ).args = (p.inst E σ).args := by
  obtain ⟨dep,hd,ρ,k,hk,delivered,ed⟩ := fire.origin valid p hp
  rw [name] at hd
  change dep ∈ [(sourceTheory.rules[1],sourceTheory.rules[1].conclusions[0])] at hd
  obtain rfl := List.mem_singleton.mp hd
  obtain ⟨mid,hm,τ,l,hl,carried,em⟩ := delivered.origin valid sourceTheory.rules[1].premises[0] (List.getElem_mem ..)
  change mid ∈ [(sourceTheory.rules[0],sourceTheory.rules[0].conclusions[0]),
    (sourceTheory.rules[2],sourceTheory.rules[2].conclusions[0])] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · obtain ⟨ep,he,κ,v,hv,sent,es⟩ := carried.origin valid sourceTheory.rules[0].premises[0] (List.getElem_mem ..)
    have delArgs := congrArg (fun f : GFact FV PV E => f.args) ed
    have midArgs := congrArg (fun f : GFact FV PV E => f.args) em
    have sendArgs := congrArg (fun f : GFact FV PV E => f.args) es
    have same := sendArgs.trans (midArgs.trans delArgs)
    have field := (congrArg (fun xs : List Q => xs[3]?) same).trans payload
    exact ⟨ep,List.mem_filter.mpr ⟨he,TamarinDyLean.channelTagFits_of_arg sessionSig
      (by decide) (by decide) (by decide) signature.fstEq signature.sndEq 3 tag body κ ep field⟩,κ,v,by omega,sent,same⟩
  · exact (clean ⟨τ ⟨"A",.msg⟩,carried.sorted ⟨"A",.msg⟩,_,(carried.firingAt valid).action
      sourceTheory.rules[2].actions[0] (List.getElem_mem ..)⟩).elim

end CP_5G_Prose_authentication_protocol.Path
