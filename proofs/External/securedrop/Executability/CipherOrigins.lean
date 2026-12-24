import External.securedrop.Executability.SourceKeys

namespace SecureDrop.CipherOrigins
open Tamarin.Semantics GroundExecution Exposure ConstructorOccurrence CipherFields
open PrivateKeys (sourceSecret)
set_option maxHeartbeats 1500000

abbrev power (x : M) : M := .app "exp" [lit "g",x]
abbrev body (fetch pke m : M) := pair (lit "submission") (pair fetch (pair pke m))
abbrev recvArgs (σ : GSubst FV PV) (secret : M) := [secret,pk (fr σ "j_eapke_sk"),
  body (power (msg σ "k")) (msg σ "s_pke_pk") (msg σ "m"),pub σ "NR",power (fr σ "j_fetching_sk")]
abbrev sendArgs (τ : GSubst FV PV) := [msg τ "s_apke_sk",msg τ "j_eapke_pk",
  body (power (msg τ "s_fetching_sk")) (pk (msg τ "s_pke_sk")) (fr τ "msg"),pub τ "NR",power (msg τ "k")]

def cols : Columns := ("LongTerm_Source_Key",[0,1,2]) :: SourceKeys.network
abbrev sym := target .ciphertext
abbrev sites := obligations sym cols rules

theorem fresh_ne_derived (n : FV) (x : M) : cls (.fresh n) ≠ cls (sourceSecret x) := by
  intro eq
  let g : Guard E := fun _ => true
  have observed := congrArg Prod.snd ((model (target .derivation) g).sound (respects .derivation g) (Msg.cls_eq_iff.mp eq))
  have impossible := congrFun observed [false]
  change false = true at impossible
  contradiction

/-- Identify the source send that introduced the ciphertext received by a
journalist, given the decryption restriction's five fields. -/
theorem submitted {ex : PrivateKeys.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {j τ tag} (issued : Execution.Fired T ex j R[17] τ) (value : fr τ "passphrase" = .fresh tag)
    {i σ} (finish : Execution.Fired T ex i R[35] σ)
    (quiet : PrivateKeys.Quiet ex.trace .passphrase (.fresh tag) i)
    (auth : cls (msg σ "ct1") = cls (.app "APKE_Enc" (recvArgs σ (sourceSecret (.fresh tag))))) :
    ∃ ν u, u < i ∧ Execution.Fired T ex u R[29] ν ∧
      (sendArgs ν).map cls = (recvArgs σ (sourceSecret (.fresh tag))).map cls := by
  classical
  let wanted := (recvArgs σ (sourceSecret (.fresh tag))).map cls
  let guard := exactArgs wanted
  have dirty := dirtyVariable (symbol := sym) (σ := σ) (respects .ciphertext guard) cols
    (p := R[35].premises[4]) (t := R[35].premises[4].args[2]) (List.mem_singleton_self _)
    (v := ⟨"ct1",.msg⟩) (by decide +kernel) auth (decide_eq_true rfl)
  obtain ⟨ep,he,ρ,u,lt,step,hit⟩ := earlier sym guard (respects .ciphertext guard) cols valid finish _ (List.getElem_mem ..) dirty
  change ep ∈ [sites[0],sites[1],sites[2],sites[3]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · obtain ⟨n,raw⟩ := (show ∃ n, fr ρ "y" = .fresh n from step.sorted ⟨"y",.fresh⟩)
    have same : cls (fr ρ "y") = cls (sourceSecret (.fresh tag)) := (List.cons.inj (arguments_of_hit hit)).1
    exact False.elim (fresh_ne_derived n _ (raw ▸ same))
  · exact ⟨ρ,u,lt,step,arguments_of_hit hit⟩
  · obtain ⟨n,raw⟩ := (show ∃ n, fr ρ "j_apke_sk" = .fresh n from step.sorted ⟨"j_apke_sk",.fresh⟩)
    have same : cls (fr ρ "j_apke_sk") = cls (sourceSecret (.fresh tag)) := (List.cons.inj (arguments_of_hit hit)).1
    exact False.elim (fresh_ne_derived n _ (raw ▸ same))
  · have same : cls (msg ρ "x1") = cls (sourceSecret (.fresh tag)) := (List.cons.inj (arguments_of_hit hit)).1
    let passArgs := [cls (pair (lit "apke") (.fresh tag))]
    have safe := SourceKeys.clearBefore valid issued value quiet step (Nat.le_of_lt lt) rules[55].premises[0] (List.getElem_mem ..)
    have off := safe (cls (msg ρ "x1")) (List.mem_singleton_self _)
    rw [same] at off
    have impossible := congrFun off [false]
    have on := applicationMark (target .derivation) (exactArgs passArgs) [pair (lit "apke") (.fresh tag)]
    change ((model (target .derivation) (exactArgs passArgs)).eval (sourceSecret (.fresh tag))).2 [false] = false at impossible
    have yes : exactArgs passArgs passArgs = true := decide_eq_true rfl
    exact False.elim (Bool.noConfusion (yes.symm.trans (on.symm.trans impossible)))

end SecureDrop.CipherOrigins
