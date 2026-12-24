import External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.Certificates

namespace initphase_device_attestation.CertOrigin
open Tamarin.Semantics GroundExecution Certificates
open RootProtection (T E cls)
set_option maxRecDepth 8192

theorem proof : initphase_device_attestation.CertOrigin := by
  intro tr adm θ _ tid _ oidI _ oidR _ pk _ cert _ time seen
  obtain ⟨ep,he,σ,fire,same⟩ := T.firing_of_action adm.1 seen
  change ep ∈ [(R[20],R[20].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨id,idEq⟩ := fire.sorted ⟨"oidR",.fresh⟩
  change σ ⟨"oidR",.fresh⟩ = .fresh id at idEq
  have issued := issuedOfInput fire R[20].premises[2] R[20].premises[1]
    (List.getElem_mem ..) (List.getElem_mem ..) rfl R[20].premises[2].args[0]
    (.app "pair" [.var ⟨"oidR",.fresh⟩,(.app "pk" [.var ⟨"ltk",.fresh⟩])]) (.var ⟨"rootkey",.fresh⟩)
    (List.getElem_mem ..) (by decide +kernel) rfl id (.app "pk" [σ ⟨"ltk",.fresh⟩]) (by
      change cls (.app "pair" [σ ⟨"oidR",.fresh⟩,_]) = _
      rw [idEq] <;> rfl)
  have who := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) same)
  have publicKey := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) same)
  change cls (σ ⟨"oidR",.fresh⟩) = cls oidR at who
  change cls (.app "pk" [σ ⟨"ltk",.fresh⟩]) = cls pk at publicKey
  rw [idEq] at who
  rw [who,publicKey] at issued
  obtain ⟨ltk,built,t,lt,honest | registered⟩ := issued
  · exact Or.inl ⟨ltk,built,t,lt,honest⟩
  · exact Or.inr ⟨ltk,built,t,lt,registered⟩

#tamarin_check_axioms proof
end initphase_device_attestation.CertOrigin
