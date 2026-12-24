import External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.CertOrigin
import External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.MeasureAfterCert

namespace initphase_device_attestation.NoArtificialLTKMeasure
open Tamarin.Semantics GroundExecution Certificates
open RootProtection (T E cls)

theorem proof : initphase_device_attestation.NoArtificialLTKMeasure := by
  intro tr adm θ sorted tid ht a ha b hb pk hp sig _ i seen
  obtain ⟨ep,he,σ,fire,same⟩ := T.firing_of_action adm.1 seen
  change ep ∈ [(R[26],R[26].actions[4]),(R[28],R[28].actions[3])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · have measure := fire.action R[26].actions[3] (List.getElem_mem ..)
    have args := congrArg (fun f => f.args.take 4) same
    change (R[26].actions[3].inst E σ).args = [cls tid,cls a,cls b,cls pk] at args
    have observed : tr.actionOccursAt ⟨"MeasurePk",false,[cls tid,cls a,cls b,cls pk]⟩ i := by
      rw [← args]
      exact measure
    obtain ⟨cert,hc,j,issued,lt⟩ := MeasureAfterCert.proof tr adm θ sorted tid ht a ha b hb pk hp i observed
    rcases CertOrigin.proof tr adm θ sorted tid ht a ha b hb pk hp cert hc j issued with
      ⟨ltk,hk,u,prior,honest⟩ | ⟨ltk,hk,u,prior,attacker⟩
    · exact Or.inl ⟨ltk,hk,u,Std.lt_trans (show u < j from prior) (show j < i from lt),honest⟩
    · exact Or.inr ⟨ltk,hk,b,hb,u,Std.lt_trans (show u < j from prior) (show j < i from lt),attacker⟩
  · obtain ⟨src,hs,τ,u,lt,share,eq⟩ := fire.origin R[28].premises[1] (List.getElem_mem ..)
    change src ∈ [(R[3],R[3].conclusions[0])] at hs
    obtain rfl := List.mem_singleton.mp hs
    have owner := Option.some.inj ((congrArg (fun f => f.args[1]?) eq).trans (congrArg (fun f => f.args[2]?) same))
    have key := Option.some.inj ((congrArg (fun f => f.args[3]?) eq).trans (congrArg (fun f => f.args[3]?) same))
    change cls (τ ⟨"oid2",.fresh⟩) = cls b at owner
    change cls (.app "pk" [τ ⟨"ltk2",.fresh⟩]) = cls pk at key
    obtain ⟨n,value⟩ := share.sorted ⟨"ltk2",.fresh⟩
    have honest := share.action R[3].actions[5] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Honest",false,[cls (τ ⟨"oid2",.fresh⟩),cls (τ ⟨"ltk2",.fresh⟩),
      cls (.app "pk" [τ ⟨"ltk2",.fresh⟩])]⟩ u at honest
    rw [owner,key] at honest
    exact Or.inl ⟨τ ⟨"ltk2",.fresh⟩,value ▸ (Value.fresh n).built,u,lt,honest⟩

#tamarin_check_axioms proof
end initphase_device_attestation.NoArtificialLTKMeasure
