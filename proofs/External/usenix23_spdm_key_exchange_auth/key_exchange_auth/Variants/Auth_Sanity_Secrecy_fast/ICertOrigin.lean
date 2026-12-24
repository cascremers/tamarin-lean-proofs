import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.Certificates

namespace spdm_kex.ICertOrigin
open Tamarin.Semantics GroundExecution Certificates
open RootProtection (T E cls)
set_option maxRecDepth 8192

theorem proof : spdm_kex.ICertOrigin := by
  intro tr adm θ _ tid _ oidI hi oidR _ pk _ cert _ time seen
  obtain ⟨ep,he,σ,fire,same⟩ := T.firing_of_action adm.1 seen
  change ep ∈ [(R[24],R[24].actions[5])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨id,idEq⟩ := fire.sorted ⟨"oidI",.fresh⟩
  change σ ⟨"oidI",.fresh⟩ = .fresh id at idEq
  have issued := issuedOfInput fire R[24].premises[3] R[24].premises[1]
    (List.getElem_mem ..) (List.getElem_mem ..) rfl R[24].premises[3].args[0]
    (.app "pair" [.var ⟨"oidI",.fresh⟩,(.app "pk" [.var ⟨"ltkI",.fresh⟩])]) (.var ⟨"rootKey",.fresh⟩)
    (List.getElem_mem ..) (by decide +kernel) rfl id (.app "pk" [σ ⟨"ltkI",.fresh⟩]) (by
      change cls (.app "pair" [σ ⟨"oidI",.fresh⟩,_]) = _
      rw [idEq] <;> rfl)
  have who := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) same)
  have publicKey := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) same)
  change cls (σ ⟨"oidI",.fresh⟩) = cls oidI at who
  change cls (.app "pk" [σ ⟨"ltkI",.fresh⟩]) = cls pk at publicKey
  rw [idEq] at who
  rw [who,publicKey] at issued
  obtain ⟨ltk,built,t,lt,honest | registered⟩ := issued
  · exact Or.inl ⟨oidI,hi,ltk,built,t,lt,honest⟩
  · exact Or.inr (Or.inl ⟨oidI,hi,ltk,built,t,lt,registered⟩)

#tamarin_check_axioms proof
end spdm_kex.ICertOrigin
