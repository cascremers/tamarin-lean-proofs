import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.Certificates

namespace spdm_kex.RCertOrigin
open Tamarin.Semantics GroundExecution Certificates
open RootProtection (T E cls)
set_option maxRecDepth 8192

theorem proof : spdm_kex.RCertOrigin := by
  intro tr adm θ _ tid _ oidI hi oidR _ pk _ cert _ time seen
  obtain ⟨ep,he,σ,fire,same⟩ := T.firing_of_action adm.1 seen
  change ep ∈ [(R[13],R[13].actions[4])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨id,idEq⟩ := fire.sorted ⟨"oidR",.fresh⟩
  change σ ⟨"oidR",.fresh⟩ = .fresh id at idEq
  have issued := issuedOfInput fire R[13].premises[1] R[13].premises[2]
    (List.getElem_mem ..) (List.getElem_mem ..) rfl R[13].premises[1].args[0]
    (.app "pair" [.var ⟨"oidR",.fresh⟩,(.var ⟨"in_pkR",.msg⟩)]) (.var ⟨"rootkey",.fresh⟩)
    (List.getElem_mem ..) (by decide +kernel) rfl id (σ ⟨"in_pkR",.msg⟩) (by
      change cls (.app "pair" [σ ⟨"oidR",.fresh⟩,_]) = _
      rw [idEq] <;> rfl)
  have who := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) same)
  have publicKey := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) same)
  change cls (σ ⟨"oidR",.fresh⟩) = cls oidR at who
  change cls (σ ⟨"in_pkR",.msg⟩) = cls pk at publicKey
  rw [idEq] at who
  rw [who,publicKey] at issued
  obtain ⟨ltk,built,t,lt,honest | registered⟩ := issued
  · exact Or.inl ⟨ltk,built,t,lt,honest⟩
  · exact Or.inr (Or.inl ⟨ltk,built,t,lt,registered⟩)

#tamarin_check_axioms proof
end spdm_kex.RCertOrigin
