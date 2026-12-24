import External.securedrop.Executability.PrivateKeys

namespace SecureDrop.SigningKeys
open Tamarin.Semantics GroundExecution Exposure CipherFields
open PrivateKeys (ops atoms laws)
set_option maxHeartbeats 1500000

inductive Kind where | newsroom | journalist
def Kind.issue : Kind → Rule | .newsroom => R[15] | .journalist => R[22]
def Kind.release : Kind → Rule | .newsroom => R[16] | .journalist => R[23]
def Kind.key : Kind → Var | .newsroom => ⟨"ltk",.fresh⟩ | .journalist => ⟨"j_sig_sk",.fresh⟩
def Kind.slot : Kind → Nat | .newsroom => 0 | .journalist => 1
theorem Kind.atSlot (k : Kind) : k.issue.premises[k.slot]? = some (Execution.freshSlot k.key) := by cases k <;> rfl

private def extra (k : Kind) (r : Rule) (v : Var) :=
  Execution.otherAllocation k.issue k.key r v ||
  (r.name == k.release.name && v == k.key) || r.name == R[14].name

def cols (k : Kind) : Columns :=
  [("Challenged",[4,5]),("Client",[2]),("Client_In",[2]),("Client_Out",[2]),("In",[0]),
   ("Journalist_Ephemeral_Key_Reveal",[1,2]),("Journalist_Recv",[2]),("K",[0]),
   ("LongTerm_Journalist_APKE_Key",[1]),("LongTerm_Journalist_FETCHING_Key",[1]),("LongTerm_Source_Key",[0,1,2]),
   ("Out",[0]),("Passphrase",[1]),("Server",[2]),("Server_Out",[2]),("Submission",[2])] ++
  (match k with | .newsroom => [("LongTerm_Journalist_SIG_Key",[2])] | .journalist => [("LongTerm_Newsroom_Key",[1])])

private theorem checked (k : Kind) : rules.all (ProjectionFlow.check ops (cols k) (extra k)) = true := by
  cases k <;> decide +kernel

abbrev Quiet (tr : Tr) (k : Kind) (nr key : C) (cutoff : Nat) :=
  ∀ t, t < ((cutoff+1 : Nat) : Rat) → ¬ tr.actionOccursAt (match k with
    | .newsroom => row "Reveal_Newsroom_Key" [nr]
    | .journalist => row "Reveal_Journalist_SIG_Key" [nr,key]) t

private abbrev field {a b : GFact FV PV E} (h : a = b) (i : Nat) :=
  congrArg (fun (f : GFact FV PV E) => f.args[i]?) h

/-- Equal allocated signing keys identify the newsroom in the allocating rule. -/
theorem sameOwner {ex : PrivateKeys.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (k : Kind)
    {i j σ τ} (one : Execution.Fired T ex i k.issue σ) (two : Execution.Fired T ex j k.issue τ)
    (key : cls (σ k.key) = cls (τ k.key)) : cls (pub σ "NR") = cls (pub τ "NR") := by
  have rule := one.sameAllocation two valid (by decide +kernel) key
    (List.mem_map_of_mem (f := Fact.inst E σ) (List.mem_of_getElem? k.atSlot))
    (List.mem_map_of_mem (f := Fact.inst E τ) (List.mem_of_getElem? k.atSlot))
  cases k
  · have h := congrArg (fun g : GroundRuleInstance FV PV E => g.conclusions[0]?.bind (fun (f : GFact FV PV E) => f.args[0]?)) rule
    exact Option.some.inj h
  · have h := congrArg (fun g : GroundRuleInstance FV PV E => g.actions[0]?.bind (fun (f : GFact FV PV E) => f.args[0]?)) rule
    exact Option.some.inj h

private theorem releaseOwner {ex : PrivateKeys.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (k : Kind)
    {i j σ τ} (release : Execution.Fired T ex i k.release σ) (issue : Execution.Fired T ex j k.issue τ)
    (key : cls (σ k.key) = cls (τ k.key)) : cls (pub σ "NR") = cls (pub τ "NR") := by
  obtain ⟨ep,he,ν,v,_,reg,eq⟩ := release.origin valid (k.release.premises[0]'(by cases k <;> decide)) (List.getElem_mem ..)
  cases k
  · change ep ∈ [(R[15],R[15].conclusions[1])] at he
    obtain rfl := List.mem_singleton.mp he
    have name : cls (pub ν "NR") = cls (pub σ "NR") := Option.some.inj (field eq 0)
    exact name.symm.trans (sameOwner valid .newsroom reg issue ((Option.some.inj (field eq 1)).trans key))
  · change ep ∈ [(R[22],R[22].conclusions[2])] at he
    obtain rfl := List.mem_singleton.mp he
    have name : cls (pub ν "NR") = cls (pub σ "NR") := Option.some.inj (field eq 0)
    exact name.symm.trans (sameOwner valid .journalist reg issue ((Option.some.inj (field eq 2)).trans key))

theorem noPostQuantum {ex : PrivateKeys.Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ cutoff} (fire : Execution.Fired T ex i R[14] σ) (before : i < cutoff)
    (pre : ex.trace.actionOccursAt (row "PrePQAttack" []) ((cutoff+1 : Nat) : Rat)) : False := by
  obtain ⟨ep,he,τ,j,lt,start,_⟩ := fire.origin valid R[14].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[13],R[13].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  let env : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨env.subst,fun _ => 0⟩
  have later := adm SecureDrop.PQAttacker.deep (List.getElem_mem (l := T.restrictions) (n := 5) (by decide))
    θ env.sorted _ _ ⟨(start.firingAt valid).action R[13].actions[0] (List.getElem_mem ..),pre⟩
  have back : cutoff + 1 < j + 1 := Rat.natCast_lt_natCast.mp later
  omega

/-- Before an honest pre-PQ event, knowledge of an allocated signing key
requires a reveal at its issuing newsroom. -/
theorem clearBefore {ex : PrivateKeys.Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (k : Kind) {j τ tag} (issue : Execution.Fired T ex j k.issue τ) (value : τ k.key = .fresh tag)
    {cutoff} (pre : ex.trace.actionOccursAt (row "PrePQAttack" []) ((cutoff+1 : Nat) : Rat))
    (quiet : Quiet ex.trace k (cls (pub τ "NR")) (cls (pk (.fresh tag))) cutoff)
    {i r σ} (fire : Execution.Fired T ex i r σ) (bound : i ≤ cutoff) (p : Fact TheoryTerm) (mem : p ∈ r.premises) :
    ProjectionFlow.Safe (laws tag) (cols k) (p.inst E σ) := by
  apply ProjectionFlow.safeBefore (laws tag) (cols k) (extra k) (checked k) valid _ fire bound p mem
  intro u s ρ before step member v allowed
  simp only [extra,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at allowed
  rcases allowed with other | pq
  · have sort : v.sort = .fresh := by
      rcases other with fresh | ⟨_,rfl⟩
      · exact Execution.otherAllocation_fresh fresh
      · cases k <;> rfl
    obtain ⟨n,raw⟩ := (show ∃ n : Nat, ρ v = .fresh n from by have h := step.sorted v; rw [sort] at h; exact h)
    change (ProjectionFlow.algebra ops (atoms tag)).eval (ρ v) = clear
    rw [raw]
    funext path
    apply decide_eq_false
    rintro rfl
    have eq := congrArg cls (raw.trans value.symm)
    rcases other with fresh | ⟨name,rfl⟩
    · exact step.otherAllocation_ne issue valid (by decide +kernel) (by cases k <;> rfl) k.atSlot member fresh eq
    · have h : s ∈ rules.filter (·.name == k.release.name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
      have unique : rules.filter (·.name == k.release.name) = [k.release] := by cases k <;> rfl
      obtain rfl := List.mem_singleton.mp (unique ▸ h)
      have nr := releaseOwner valid k step issue eq
      apply quiet _ (Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ before))
      rw [← nr,← raw]
      cases k
      · exact (step.firingAt valid).action R[16].actions[0] (List.getElem_mem ..)
      · exact (step.firingAt valid).action R[23].actions[0] (List.getElem_mem ..)
  · have h : s ∈ rules.filter (·.name == R[14].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr pq⟩
    change s ∈ [R[14]] at h
    obtain rfl := List.mem_singleton.mp h
    exact False.elim (noPostQuantum adm valid step before pre)

end SecureDrop.SigningKeys
