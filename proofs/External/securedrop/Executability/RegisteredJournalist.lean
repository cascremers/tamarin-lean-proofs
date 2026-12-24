import External.securedrop.Executability.Certificates

namespace SecureDrop.RegisteredJournalist
open Tamarin.Semantics GroundExecution CipherFields
open SourceKeys (col parts)
set_option maxHeartbeats 1500000

abbrev Unrevealed (tr : Tr) (nr : C) (i : Nat) :=
  ∀ t, t < ((i+1 : Nat) : Rat) → ¬ tr.actionOccursAt (row "Reveal_Newsroom_Key" [nr]) t
abbrev SignerUnrevealed (tr : Tr) (nr : C) (i : Nat) :=
  ∀ m : M, m.Built T.sig → ∀ t, t < ((i+1 : Nat) : Rat) → ¬ tr.actionOccursAt (row "Reveal_Journalist_SIG_Key" [nr,cls m]) t

/-- Follow the newsroom's certificate and the journalist's long-term certificate
to a registration with the APKE public key used in the receive event. -/
theorem enrolled {ex : PrivateKeys.Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (finish : Execution.Fired T ex i R[32] σ) (nrSecret : Unrevealed ex.trace (cls (pub σ "NR")) i)
    (sigSecret : SignerUnrevealed ex.trace (cls (pub σ "NR")) i) :
    ∃ ν u, Execution.Fired T ex u R[22] ν ∧ cls (pk (fr ν "j_apke_sk")) = cls (msg σ "j_apke_pk") := by
  obtain ⟨ep,he,τ,j,_,registered,eq⟩ := finish.origin valid R[32].premises[6] (List.getElem_mem ..)
  change ep ∈ [(R[15],R[15].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have nr : cls (pub τ "NR") = cls (pub σ "NR") := Option.some.inj (col eq 0)
  have trust : cls (pk (fr τ "ltk")) = cls (msg σ "nr_pk") := Option.some.inj (col eq 1)
  have quiet : SigningKeys.Quiet ex.trace .newsroom (cls (pub τ "NR")) (cls (pk (fr τ "ltk"))) i := by
    intro u before release
    exact nrSecret _ before (nr ▸ release)
  obtain ⟨ρ,u,_,journalist,record,signer⟩ := Certificates.enrollment adm valid .newsroom registered finish trust quiet
  have sigKey : cls (pk (fr ρ "j_sig_sk")) = cls (msg σ "j_sig_pk") := (parts record).2
  obtain ⟨ep,he,κ,v,_,root,related⟩ := journalist.origin valid R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[15],R[15].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have name : cls (pub κ "NR") = cls (pub ρ "NR") := Option.some.inj (col related 0)
  have rootKey : cls (fr κ "ltk") = cls (fr ρ "nr_sk") := Option.some.inj (col related 1)
  have shared := SigningKeys.sameOwner valid .newsroom root registered (rootKey.trans (SignatureChecks.pkInj (signer.trans trust.symm)))
  have issuingRoom := name.symm.trans (shared.trans nr)
  have sigBuilt := T.built_term SourceKeys.signature.natsyms journalist.sorted R[22].actions[2].args[0] (by decide)
  have sigQuiet : SigningKeys.Quiet ex.trace .journalist (cls (pub ρ "NR")) (cls (pk (fr ρ "j_sig_sk"))) i := by
    intro t before release
    exact sigSecret _ sigBuilt _ before (issuingRoom ▸ release)
  obtain ⟨ν,v,_,issued,record,_⟩ := Certificates.enrollment adm valid .journalist journalist finish sigKey sigQuiet
  exact ⟨ν,v,issued,(parts (parts record).2).2⟩

end SecureDrop.RegisteredJournalist
