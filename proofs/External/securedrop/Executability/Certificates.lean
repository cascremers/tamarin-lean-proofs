import External.securedrop.Executability.SignatureChecks
import External.securedrop.Executability.SigningKeys

namespace SecureDrop.Certificates
open Tamarin.Semantics GroundExecution Exposure CipherFields SigningKeys
open SourceKeys (col parts)
set_option maxHeartbeats 1500000

abbrev power (x : M) : M := .app "exp" [lit "g",x]
def Kind.payload (k : SigningKeys.Kind) (σ : GSubst FV PV) : M := match k with
  | .newsroom => pair (lit "nr-sig") (msg σ "j_sig_pk")
  | .journalist => pair (lit "j-sig-ltk") (pair (msg σ "j_fetching_pk") (msg σ "j_apke_pk"))
def Kind.checkKey (k : SigningKeys.Kind) (σ : GSubst FV PV) : M := match k with
  | .newsroom => msg σ "nr_pk" | .journalist => msg σ "j_sig_pk"
def Kind.signatureVar (k : SigningKeys.Kind) : Var := match k with
  | .newsroom => ⟨"sig_j_sig_pk",.msg⟩ | .journalist => ⟨"sig_j_ltk",.msg⟩
def Kind.record (k : SigningKeys.Kind) (ρ : GSubst FV PV) : M := match k with
  | .newsroom => pair (lit "nr-sig") (pk (fr ρ "j_sig_sk"))
  | .journalist => pair (lit "j-sig-ltk") (pair (power (fr ρ "j_fetching_sk")) (pk (fr ρ "j_apke_sk")))
def Kind.signer (k : SigningKeys.Kind) (ρ : GSubst FV PV) : M := match k with
  | .newsroom => fr ρ "nr_sk" | .journalist => fr ρ "j_sig_sk"

private theorem success {ex : PrivateKeys.Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (k : SigningKeys.Kind) {i σ} (finish : Execution.Fired T ex i R[32] σ) :
    cls (.app "verify" [σ (Kind.signatureVar k),Kind.payload k σ,Kind.checkKey k σ]) = cls (.app "true" []) := by
  cases k
  · exact SignatureChecks.checked adm valid finish R[32].actions[2] (List.getElem_mem ..)
      R[32].actions[2].args[0] R[32].actions[2].args[1] (by decide +kernel) (by decide +kernel) rfl
  · exact SignatureChecks.checked adm valid finish R[32].actions[3] (List.getElem_mem ..)
      R[32].actions[3].args[0] R[32].actions[3].args[1] (by decide +kernel) (by decide +kernel) rfl

theorem enrollment {ex : PrivateKeys.Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (k : SigningKeys.Kind) {j τ} (issue : Execution.Fired T ex j k.issue τ)
    {i σ} (finish : Execution.Fired T ex i R[32] σ)
    (trusted : cls (pk (τ k.key)) = cls (Kind.checkKey k σ))
    (quiet : SigningKeys.Quiet ex.trace k (cls (pub τ "NR")) (cls (pk (τ k.key))) i) :
    ∃ ν u, u < i ∧ Execution.Fired T ex u R[22] ν ∧
      cls (Kind.record k ν) = cls (Kind.payload k σ) ∧ cls (pk (Kind.signer k ν)) = cls (Kind.checkKey k σ) := by
  let v := Kind.signatureVar k
  have seen := success adm valid k finish
  obtain ⟨ep,he,ρ,u,lt,step,hit⟩ := SignatureChecks.origin valid finish R[32].premises[2] (List.getElem_mem ..)
    R[32].premises[2].args[0] (List.mem_singleton_self _) v (by cases k <;> decide +kernel) seen
  change ep ∈ [SignatureChecks.sites[0],SignatureChecks.sites[1],SignatureChecks.sites[2],SignatureChecks.sites[3]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · have evidence := SignatureChecks.matched hit
    cases k
    · exact ⟨ρ,u,lt,step,evidence⟩
    · exact False.elim (SourceKeys.differentTags (s := "nr-sig") (t := "j-sig-ltk") (by decide) evidence.1)
  · have evidence := SignatureChecks.matched hit
    cases k
    · exact False.elim (SourceKeys.differentTags (s := "j-sig-ltk") (t := "nr-sig") (by decide) evidence.1)
    · exact ⟨ρ,u,lt,step,evidence⟩
  · have evidence := SignatureChecks.matched hit
    cases k
    · exact False.elim (SourceKeys.differentTags (s := "j-sig-eph") (t := "nr-sig") (by decide) evidence.1)
    · exact False.elim (SourceKeys.differentTags (s := "j-sig-eph") (t := "j-sig-ltk") (by decide) evidence.1)
  · have evidence := SignatureChecks.matched hit
    have same : cls (msg ρ "x2") = cls (τ k.key) := SignatureChecks.pkInj (evidence.2.trans trusted.symm)
    have sorted := issue.sorted k.key
    have sort : k.key.sort = .fresh := by cases k <;> rfl
    rw [sort] at sorted
    obtain ⟨n,value⟩ := sorted
    have pre := (finish.firingAt valid).action R[32].actions[5] (List.getElem_mem ..)
    have safe := SigningKeys.clearBefore adm valid k issue value pre (value ▸ quiet) step (Nat.le_of_lt lt)
      rules[63].premises[1] (List.getElem_mem ..)
    have off := safe (cls (msg ρ "x2")) (by cases k <;> exact List.mem_singleton_self _)
    rw [same,value] at off
    have impossible := congrFun off []
    change decide (n = n) = false at impossible
    simp at impossible

end SecureDrop.Certificates
