import External.securedrop.Executability.RegisteredJournalist

namespace SecureDrop.SenderCertificates
open Tamarin.Semantics GroundExecution Exposure ConstructorOccurrence CipherFields
open SourceKeys (col parts)
open RegisteredJournalist (Unrevealed SignerUnrevealed)
set_option maxHeartbeats 2400000

inductive Check where | newsroom | fetching | ephemeral
def Check.signing : Check → SigningKeys.Kind
  | .newsroom => .newsroom | _ => .journalist
def Check.origin : Check → Rule | .ephemeral => R[26] | _ => R[22]
def Check.sig : Check → Var
  | .newsroom => ⟨"sig_j_sig_pk",.msg⟩ | .fetching => ⟨"sig_j_ltk",.msg⟩ | .ephemeral => ⟨"sig_j_eph",.msg⟩
def Check.data (k : Check) (σ : GSubst FV PV) : M := match k with
  | .newsroom => Certificates.Kind.payload .newsroom σ
  | .fetching => pair (lit "j-sig-ltk") (pair (Certificates.power (msg σ "k")) (msg σ "j_apke_pk"))
  | .ephemeral => pair (lit "j-sig-eph") (pair (msg σ "j_epke_pk") (msg σ "j_eapke_pk"))
def Check.record (k : Check) (σ : GSubst FV PV) : M := match k with
  | .newsroom => Certificates.Kind.record .newsroom σ
  | .fetching => Certificates.Kind.record .journalist σ
  | .ephemeral => pair (lit "j-sig-eph") (pair (pk (fr σ "j_epke_sk")) (pk (fr σ "j_eapke_sk")))

theorem signed {ex : PrivateKeys.Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (k : Check) {j τ} (issue : Execution.Fired T ex j k.signing.issue τ)
    {i σ} (send : Execution.Fired T ex i R[29] σ)
    (trusted : cls (pk (τ k.signing.key)) = cls (Certificates.Kind.checkKey k.signing σ))
    (quiet : SigningKeys.Quiet ex.trace k.signing (cls (pub τ "NR")) (cls (pk (τ k.signing.key))) i) :
    ∃ ν u, u < i ∧ Execution.Fired T ex u k.origin ν ∧
      cls (k.record ν) = cls (k.data σ) ∧ cls (pk (Certificates.Kind.signer k.signing ν)) = cls (Certificates.Kind.checkKey k.signing σ) := by
  have success : cls (.app "verify" [σ k.sig,k.data σ,Certificates.Kind.checkKey k.signing σ]) = cls (.app "true" []) := by
    cases k
    · exact SignatureChecks.checked adm valid send R[29].actions[0] (List.getElem_mem ..)
        R[29].actions[0].args[0] R[29].actions[0].args[1] (by decide) (by decide) rfl
    · exact SignatureChecks.checked adm valid send R[29].actions[1] (List.getElem_mem ..)
        R[29].actions[1].args[0] R[29].actions[1].args[1] (by decide) (by decide) rfl
    · exact SignatureChecks.checked adm valid send R[29].actions[2] (List.getElem_mem ..)
        R[29].actions[2].args[0] R[29].actions[2].args[1] (by decide) (by decide) rfl
  obtain ⟨ep,he,ρ,u,lt,step,hit⟩ := SignatureChecks.origin valid send R[29].premises[2] (List.getElem_mem ..)
    R[29].premises[2].args[0] (List.mem_singleton_self _) k.sig (by cases k <;> decide +kernel) success
  change ep ∈ [SignatureChecks.sites[0],SignatureChecks.sites[1],SignatureChecks.sites[2],SignatureChecks.sites[3]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  all_goals have matched := SignatureChecks.matched hit
  · cases k
    · exact ⟨ρ,u,lt,step,matched⟩
    · exact False.elim (SourceKeys.differentTags (s := "nr-sig") (t := "j-sig-ltk") (by decide) matched.1)
    · exact False.elim (SourceKeys.differentTags (s := "nr-sig") (t := "j-sig-eph") (by decide) matched.1)
  · cases k
    · exact False.elim (SourceKeys.differentTags (s := "j-sig-ltk") (t := "nr-sig") (by decide) matched.1)
    · exact ⟨ρ,u,lt,step,matched⟩
    · exact False.elim (SourceKeys.differentTags (s := "j-sig-ltk") (t := "j-sig-eph") (by decide) matched.1)
  · cases k
    · exact False.elim (SourceKeys.differentTags (s := "j-sig-eph") (t := "nr-sig") (by decide) matched.1)
    · exact False.elim (SourceKeys.differentTags (s := "j-sig-eph") (t := "j-sig-ltk") (by decide) matched.1)
    · exact ⟨ρ,u,lt,step,matched⟩
  · have eq := SignatureChecks.pkInj (matched.2.trans trusted.symm)
    have sorted := issue.sorted k.signing.key
    have sort : k.signing.key.sort = .fresh := by cases k <;> rfl
    rw [sort] at sorted
    obtain ⟨n,value⟩ := sorted
    have pre := (send.firingAt valid).action R[29].actions[11] (List.getElem_mem ..)
    have safe := SigningKeys.clearBefore adm valid k.signing issue value pre (value ▸ quiet) step (Nat.le_of_lt lt)
      rules[63].premises[1] (List.getElem_mem ..)
    have off := safe (cls (msg ρ "x2")) (by cases k <;> exact List.mem_singleton_self _)
    rw [show cls (msg ρ "x2") = cls (τ k.signing.key) from eq,value] at off
    have impossible := congrFun off []
    change decide (n = n) = false at impossible
    simp at impossible

/-- The two keys named by a source submission come from the journalist's
certified long-term fetching key and certified ephemeral decryption key. -/
theorem recipients {ex : PrivateKeys.Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (send : Execution.Fired T ex i R[29] σ) (nrSecret : Unrevealed ex.trace (cls (pub σ "NR")) i)
    (sigSecret : SignerUnrevealed ex.trace (cls (pub σ "NR")) i) :
    (∃ ν u, Execution.Fired T ex u R[22] ν ∧
        cls (Certificates.power (fr ν "j_fetching_sk")) = cls (Certificates.power (msg σ "k"))) ∧
    (∃ ν u, Execution.Fired T ex u R[26] ν ∧ cls (pk (fr ν "j_eapke_sk")) = cls (msg σ "j_eapke_pk")) := by
  obtain ⟨ep,he,τ,j,_,registered,eq⟩ := send.origin valid R[29].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[15],R[15].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have nr : cls (pub τ "NR") = cls (pub σ "NR") := Option.some.inj (col eq 0)
  have trust : cls (pk (fr τ "ltk")) = cls (msg σ "nr_pk") := Option.some.inj (col eq 1)
  have quiet : SigningKeys.Quiet ex.trace .newsroom (cls (pub τ "NR")) (cls (pk (fr τ "ltk"))) i := by
    intro u before release
    exact nrSecret _ before (nr ▸ release)
  obtain ⟨ρ,u,_,journalist,record,signer⟩ := signed adm valid .newsroom registered send trust quiet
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
  obtain ⟨ν,v,_,issued,record,_⟩ := signed adm valid .fetching journalist send sigKey sigQuiet
  obtain ⟨κ,w,_,fresh,record',_⟩ := signed adm valid .ephemeral journalist send sigKey sigQuiet
  exact ⟨⟨ν,v,issued,(parts (parts record).2).1⟩,⟨κ,w,fresh,(parts (parts record').2).2⟩⟩

end SecureDrop.SenderCertificates
