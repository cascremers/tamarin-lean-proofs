import External.mpinspector_gcp.gcptamarin.Tokens
import TamarinDyLean.ProtocolProofs.ExecutionAgreement

namespace GCPIOT.Enrollment
open Tamarin.Semantics Credentials Tokens

private theorem parts {a b c d : M} (h : cls (pair a b) = cls (pair c d)) :
    cls a = cls c ∧ cls b = cls d := pairClassParts tags.fstEq tags.sndEq h

private theorem deviceOfClient {σ τ} (h : cls (clientId σ) = cls (clientId τ)) :
    cls (device σ) = cls (device τ) := (parts (parts (parts h).2).2).2

private theorem keyOfCred {σ τ} (h : cls (credentials σ) = cls (credentials τ)) :
    cls (secret σ) = cls (secret τ) := (parts (parts h).2).1

private theorem column {a b : GFact FV PV E} (eq : a = b) (i : Nat) :
    a.args[i]? = b.args[i]? := congrArg (fun f : GFact FV PV E => f.args[i]?) eq

variable {ex : Execution FV PV E}

private theorem sameServer {σ τ} (h : R[3].inst E σ = R[3].inst E τ) : cls (srv σ) = cls (srv τ) := by
  have data := congrArg (fun (g : GroundRuleInstance FV PV E) => g.conclusions[0]?.bind (fun f => f.args[2]?)) h
  change some (cls (srv σ)) = some (cls (srv τ)) at data
  exact Option.some.inj data

private theorem sameDevice {σ τ} (h : R[3].inst E σ = R[3].inst E τ) : cls (device σ) = cls (device τ) := by
  have data := congrArg (fun (g : GroundRuleInstance FV PV E) => g.actions[1]?.bind (fun f => f.args[1]?)) h
  change some (cls (device σ)) = some (cls (device τ)) at data
  exact Option.some.inj data

private theorem onDevice (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (a : Execution.Fired T ex i R[3] σ) (b : Execution.Fired T ex j R[3] τ)
    (id : cls (device σ) = cls (device τ)) : cls (srv σ) = cls (srv τ) := by
  have eq := a.sameAllocation b valid (by decide +kernel) id
    (List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := R[3].premises) (n := 1) (by decide)))
    (List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[3].premises) (n := 1) (by decide)))
  exact sameServer eq

theorem onKey (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (a : Execution.Fired T ex i R[3] σ) (b : Execution.Fired T ex j R[3] τ)
    (key : cls (secret σ) = cls (secret τ)) : cls (device σ) = cls (device τ) ∧ cls (srv σ) = cls (srv τ) := by
  have eq := a.sameAllocation b valid (by decide +kernel) key
    (List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := R[3].premises) (n := 0) (by decide)))
    (List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[3].premises) (n := 0) (by decide)))
  exact ⟨sameDevice eq,sameServer eq⟩

/-- Server-side provisioning and device-side negotiation share the freshly
enrolled device identity. Compare both records inside the same execution. -/
theorem server (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (accepted : Execution.Fired T ex i R[7] σ) :
    ∃ ρ k, Execution.Fired T ex k R[3] ρ ∧ cls (device ρ) = cls (device σ) ∧
      cls (srv ρ) = cls (srv σ) ∧ cls (pubKey (secret ρ)) = cls (verifier σ) := by
  obtain ⟨ep,he,τ,j,_,neg,link⟩ := accepted.origin valid R[7].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[5],R[5].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have srvEq : cls (srv τ) = cls (srv σ) := Option.some.inj (column link 0)
  have idEq := deviceOfClient (σ := τ) (τ := σ) (Option.some.inj (column link 1))
  have pkEq : cls (τ ⟨"pkDevInServer",.msg⟩) = cls (verifier σ) := Option.some.inj (column link 2)
  obtain ⟨ep,he,δ,l,_,install,provision⟩ := neg.origin valid R[5].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[4],R[4].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have id₁ := deviceOfClient (σ := δ) (τ := τ) (Option.some.inj (column provision 1))
  have pk₁ : cls (verifier δ) = cls (τ ⟨"pkDevInServer",.msg⟩) := Option.some.inj (column provision 2)
  obtain ⟨ep,he,ρ,k,_,factory,record⟩ := install.origin valid R[4].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[3],R[3].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have id₂ := deviceOfClient (σ := ρ) (τ := δ) (Option.some.inj (column record 0))
  have pk₂ : cls (pubKey (secret ρ)) = cls (verifier δ) := Option.some.inj (column record 1)
  obtain ⟨ep,he,κ,v,_,client,account⟩ := neg.origin valid R[5].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[3],R[3].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have id₃ := deviceOfClient (σ := κ) (τ := τ) (Option.some.inj (column account 0))
  have clientServer : cls (srv κ) = cls (srv τ) := Option.some.inj (column account 2)
  have sameServer := onDevice valid factory client (id₂.trans (id₁.trans id₃.symm))
  exact ⟨ρ,k,factory,id₂.trans (id₁.trans idEq),sameServer.trans (clientServer.trans srvEq),pk₂.trans (pk₁.trans pkEq)⟩

theorem client (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (sent : Execution.Fired T ex i R[6] σ) :
    ∃ ρ k, Execution.Fired T ex k R[3] ρ ∧ cls (device ρ) = cls (device σ) ∧
      cls (srv ρ) = cls (srv σ) ∧ cls (secret ρ) = cls (secret σ) := by
  obtain ⟨ep,he,τ,j,_,neg,link⟩ := sent.origin valid R[6].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[5],R[5].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have id₁ := deviceOfClient (σ := τ) (τ := σ) (Option.some.inj (column link 0))
  have key₁ := keyOfCred (σ := τ) (τ := σ) (Option.some.inj (column link 1))
  have srv₁ : cls (srv τ) = cls (srv σ) := Option.some.inj (column link 2)
  obtain ⟨ep,he,ρ,k,_,start,account⟩ := neg.origin valid R[5].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[3],R[3].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have id₂ := deviceOfClient (σ := ρ) (τ := τ) (Option.some.inj (column account 0))
  have key₂ := keyOfCred (σ := ρ) (τ := τ) (Option.some.inj (column account 1))
  have srv₂ : cls (srv ρ) = cls (srv τ) := Option.some.inj (column account 2)
  exact ⟨ρ,k,start,id₂.trans id₁,srv₂.trans srv₁,key₂.trans key₁⟩

end GCPIOT.Enrollment
