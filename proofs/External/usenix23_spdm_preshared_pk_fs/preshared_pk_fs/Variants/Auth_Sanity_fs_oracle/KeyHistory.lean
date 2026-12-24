import External.usenix23_spdm_preshared_pk_fs.preshared_pk_fs.Variants.Auth_Sanity_fs_oracle.secretfirst

namespace spdm_pk_fs.KeyHistory
open Tamarin.Semantics GroundExecution spdm_pk_auth PeerCredentials SignedRecord HandshakeSecrets

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev fields : Exposure.Columns := [("AppDataKey",[7]),("Keys",[4]),("OwnKeyUpdate",[6])]
abbrev protectedField (ex : Exe) (x : Q) := DHObservation.marked (view ex x) = true
abbrev invariant (ex : Exe) := ColumnInvariant.Holds fields (protectedField ex)
abbrev old : TheoryTerm := .var ⟨"own_master_secret",.msg⟩
abbrev next : TheoryTerm := .app "hkdf" [old,.var ⟨"version",.msg⟩,.pub "binstr"]

/-- After the first derivation, a local traffic secret can only be
retained or updated by applying HKDF to the previous secret. -/
def carries (r : Rule) :=
  (ColumnInvariant.outputs fields r).all fun t =>
    (ColumnInvariant.inputs fields r).contains old && (t == old || t == next)

theorem preserves {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (adm : T.IsAdmissibleTrace ex.trace) (safe : compromised ex = false) {i r σ}
    (fire : Execution.Fired T ex i r σ) (member : r ∈ rules) (pre : ∀ p ∈ r.premises, invariant ex (p.inst E σ)) :
    ∀ p ∈ r.conclusions ++ r.actions, invariant ex (p.inst E σ) := by
  apply ColumnInvariant.outputHolds
  intro t ht
  by_cases copy : carries r = true
  · have ⟨input,form⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp copy t ht)
    have prior := ColumnInvariant.inputValues pre old (List.contains_iff_mem.mp input)
    rcases Bool.or_eq_true_iff.mp form with retain | update
    · rw [beq_iff_eq.mp retain]
      exact prior
    · rw [beq_iff_eq.mp update]
      change DHObservation.marked (if ((if compromised ex then DHObservation.zero else DHObservation.publicName) []).2 2 then
        DHObservation.combine (view ex (cls (v σ "own_master_secret"))) DHObservation.zero else DHObservation.zero) = true
      rw [safe]
      exact (Bool.or_eq_true_iff.mpr (Or.inl prior))
  have start : r ∈ rules.filter (fun r => !carries r) := List.mem_filter.mpr ⟨member,by simp [copy]⟩
  change r ∈ [R[18],R[19]] at start
  simp only [List.mem_cons,List.not_mem_nil,or_false] at start
  rcases start with rfl|rfl
  · let value := R[18].actions[11].args[5]
    change t ∈ [value,value] at ht
    have same : t = value := by simpa using ht
    rw [same]
    exact secretfirst.protectedFirst valid adm
      (tid := cls (fresh σ "tidR")) (sid := cls (fresh σ "sid")) (bsid := cls (v σ "bindSid"))
      (i := cls (fresh σ "oidI")) (r := cls (fresh σ "oidR"))
      ((fire.firingAt valid).action R[18].actions[11] (List.getElem_mem ..))
  · let value := R[19].actions[8].args[5]
    change t ∈ [value,value] at ht
    have same : t = value := by simpa using ht
    rw [same]
    exact secretfirst.protectedFirst valid adm
      (tid := cls (fresh σ "tid")) (sid := cls (fresh σ "sid")) (bsid := cls (v σ "bindSid"))
      (i := cls (fresh σ "oidI")) (r := cls (fresh σ "oidR"))
      ((fire.firingAt valid).action R[19].actions[8] (List.getElem_mem ..))

theorem clean {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (absent : ∀ (x y z a b : Msg FV PV) (t : Rat), x.Built T.sig → y.Built T.sig → z.Built T.sig →
      a.Built T.sig → b.Built T.sig →
      ¬ ex.trace.actionOccursAt (row "CompromisePartySecret" [cls x,cls y,cls z,cls a,cls b]) t) :
    compromised ex = false := by
  classical
  apply decide_eq_false
  rintro ⟨i,σ,fire⟩
  have act := (fire.firingAt valid).action R[31].actions[3] (List.getElem_mem ..)
  apply absent (R[31].actions[3].args[0].inst σ) (R[31].actions[3].args[1].inst σ)
    (R[31].actions[3].args[2].inst σ) (R[31].actions[3].args[3].inst σ)
    (R[31].actions[3].args[4].inst σ) ((i+1 : Nat) : Rat) _ _ _ _ _ act
  all_goals exact T.built_term (by intro h; contradiction) fire.sorted _ (by decide +kernel)

end spdm_pk_fs.KeyHistory
