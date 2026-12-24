import External.securedrop.Executability.QuerySessions

namespace SecureDrop.FetchOrigin
open Tamarin.Semantics GroundExecution CipherFields
open SourceKeys (col parts)
open MessageProtection (Kind)
set_option maxHeartbeats 1500000

theorem challenge {ex : PrivateKeys.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (fetch : Execution.Fired T ex i R[38] σ) :
    ∃ ν u, u < i ∧ Execution.Fired T ex u R[37] ν ∧
      cls (pub ν "NR") = cls (pub σ "NR") ∧ cls (fr ν "id") = cls (fr σ "id") ∧
      cls (fr ν "chall") = cls (fr σ "chall") := by
  obtain ⟨ep,he,ν,u,lt,issue,eq⟩ := fetch.origin valid R[38].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[37],R[37].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨ν,u,lt,issue,Option.some.inj (col eq 0),Option.some.inj (col eq 2),Option.some.inj (col eq 3)⟩

/-- On a session known to the adversary the receiving server's response token
came through the network input rule, strictly before it accepted the fetch. -/
theorem networkAnswer {ex : PrivateKeys.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (fetch : Execution.Fired T ex i R[38] σ) (known : Mailbox.Known ex (cls (fr σ "sess"))) :
    ∃ ν u, u < i ∧ Execution.Fired T ex u R[7] ν ∧ cls (msg ν "msg") = cls (fr σ "chall") := by
  obtain ⟨ep,he,ρ,v,hv,server,eq⟩ := fetch.origin valid R[38].premises[2] (List.getElem_mem ..)
  change ep ∈ [(R[5],R[5].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have sess : cls (fr ρ "sess") = cls (fr σ "sess") := Option.some.inj (col eq 0)
  have token : cls (msg ρ "msg") = cls (fr σ "chall") := Option.some.inj (col eq 2)
  obtain ⟨ep,he,τ,j,hj,client,fields⟩ := server.origin valid R[5].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[3],R[3].conclusions[0]),(R[7],R[7].conclusions[0])] at he
  rcases List.mem_cons.mp he with rfl | one
  · have c : cls (fr τ "sess") = cls (fr σ "sess") := (Option.some.inj (col fields 0)).trans sess
    obtain ⟨ep,he,ν,u,_,reply,eq⟩ := client.origin valid R[3].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[30],R[30].conclusions[0]),(R[31],R[31].conclusions[0]),
      (R[33],R[33].conclusions[0]),(R[34],R[34].conclusions[0])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    all_goals
      have s : cls (fr ν "sess") = cls (fr σ "sess") := (Option.some.inj (col eq 0)).trans c
      rw [← s] at known
    · exact False.elim (QuerySessions.privateSession valid .source reply known)
    · exact False.elim (QuerySessions.responsePrivate valid .source reply known)
    · exact False.elim (QuerySessions.privateSession valid .journalist reply known)
    · exact False.elim (QuerySessions.responsePrivate valid .journalist reply known)
  · obtain rfl := List.mem_singleton.mp one
    exact ⟨τ,j,Nat.lt_trans hj hv,client,(Option.some.inj (col fields 2)).trans token⟩

abbrev power := CipherOrigins.power
abbrev dh (x y : M) : M := .app "exp" [x,y]
def peer (h : Kind) (τ : GSubst FV PV) : M := match h with
  | .source => power (msg τ "k") | .journalist => msg τ "s_fetching_pk"

theorem shares {ex : PrivateKeys.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {u ρ} (start : Execution.Fired T ex u R[37] ρ) (h : Kind) {j τ} (issue : Execution.Fired T ex j h.rule τ)
    (id : cls (fr ρ "id") = cls (fr τ "id")) :
    cls (power (msg ρ "k1")) = cls (power (fr τ "x")) ∧
    cls (power (msg ρ "k2")) = cls (dh (peer h τ) (fr τ "x")) := by
  obtain ⟨ep,he,ν,v,_,made,eq⟩ := start.origin valid R[37].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[29],R[29].conclusions[0]),(R[36],R[36].conclusions[0]),(R[39],R[39].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  have has (k : Kind) : Execution.freshSlot ⟨"id",.fresh⟩ ∈ k.rule.premises := by cases k <;> decide +kernel
  rcases he with rfl | rfl | rfl
  all_goals
    have same : cls (fr ν "id") = cls (fr τ "id") := (Option.some.inj (col eq 1)).trans id
    have ground := made.sameAllocation issue valid (by decide +kernel) same
      (List.mem_map_of_mem (f := Fact.inst E ν) (show Execution.freshSlot ⟨"id",.fresh⟩ ∈ _ from by decide +kernel))
      (List.mem_map_of_mem (f := Fact.inst E τ) (has h))
    have content := congrArg (fun g : GroundRuleInstance FV PV E => g.conclusions[0]?.bind fun f => f.args[2]?) ground
    have read := Option.some.inj (col eq 2)
    cases h <;> exact
      let record := parts (parts (parts (read.symm.trans (Option.some.inj content))).2).2
      ⟨record.2,record.1⟩

end SecureDrop.FetchOrigin
