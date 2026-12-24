import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.Certificates
import TamarinDyLean.ProtocolProofs.FreshDetermines
import TamarinDyLean.ProtocolProofs.PublicKeyFields

namespace spdm_kex.PeerCredentials
open Tamarin.Semantics GroundExecution Certificates
open RootProtection (T E cls)
abbrev row (s : String) (xs : List (MsgE FV PV E)) : GFact FV PV E := ⟨s,false,xs⟩
variable {tr : Trace FV PV E}

theorem honestKey (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {oid secret pk i}
    (seen : tr.actionOccursAt (row "Honest" [oid,secret,pk]) i) :
    ∃ n, secret = cls (.fresh n) ∧ pk = cls (.app "pk" [.fresh n]) := by
  obtain ⟨ep,hm,σ,fire,eq⟩ := T.firing_of_action valid seen
  change ep ∈ [(R[4],R[4].actions[1])] at hm
  obtain rfl := List.mem_singleton.mp hm
  obtain ⟨n,value⟩ := fire.sorted ⟨"ltk",.fresh⟩
  change σ ⟨"ltk",.fresh⟩ = .fresh n at value
  have data := congrArg (fun f : GFact FV PV E => f.args) eq
  change [cls (σ ⟨"oid",.fresh⟩),cls (σ ⟨"ltk",.fresh⟩),cls (.app "pk" [σ ⟨"ltk",.fresh⟩])] = [oid,secret,pk] at data
  simp only [List.cons.injEq,and_true,value] at data
  exact ⟨n,data.2.1.symm,data.2.2.symm⟩

theorem certificateOwner (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {t r σ i owner pk n} (honest : tr.actionOccursAt (row "Honest" [owner,cls (.fresh n),pk]) i)
    (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "Cert")
    {device : MsgE FV PV E} {cert} (args : (p.inst E σ).args = [device,cls (.app "pk" [.fresh n]),cert]) :
    device = owner := by
  obtain ⟨ep,hm,τ,j,_,prior,eq⟩ := fire.origin p mem
  rw [name] at hm
  change ep ∈ [(R[4],R[4].conclusions[2])] at hm
  obtain rfl := List.mem_singleton.mp hm
  have data := (congrArg (fun f : GFact FV PV E => f.args) eq).trans args
  have who := Option.some.inj (congrArg (fun xs => xs[0]?) data)
  have publicEq := Option.some.inj (congrArg (fun xs => xs[1]?) data)
  have key := SignatureOccurrence.publicKey_injective (E := E) (by decide +kernel) publicEq
  change cls (τ ⟨"ltk",.fresh⟩) = cls (.fresh n) at key
  change cls (τ ⟨"oid",.fresh⟩) = device at who
  have here := prior.action R[4].actions[1] (List.getElem_mem ..)
  change tr.actionOccursAt (row "Honest" [cls (τ ⟨"oid",.fresh⟩),cls (τ ⟨"ltk",.fresh⟩),_]) j at here
  rw [key,who] at here
  obtain rfl : j = i := Theory.fresh_action_time valid (by decide +kernel) 1 1
    (by change rules.all (·.freshArgument "Honest" 1) = true; decide +kernel)
    (by change rules.all (·.freshArgument "Honest" 1) = true; decide +kernel) (x := cls (.fresh n)) rfl rfl here honest
  have same := Theory.sameTimeAction valid "Honest" (by decide +kernel) rfl rfl here honest
  exact Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) same)

open Exposure
def columns : Columns := [("AppDataKey",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), ("Cert",[0, 1, 2]), ("Device",[0, 1, 2, 3]), ("In",[0]), ("K",[0]), ("KeyExchangeInit",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]), ("KeyExchangeResp",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]), ("LTK",[0]), ("Measurement",[0, 1]), ("Out",[0]), ("PK",[0, 1]), ("PSK",[0, 1, 2]), ("RootCert",[0]), ("SharedPK",[0, 1, 2, 3]), ("StateInit",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]), ("StateResp",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]), ("TrustAnchor",[0])]

theorem excluded {t σ n i oid pk} (honest : tr.actionOccursAt (row "Honest" [oid,cls (.fresh n),pk]) i)
    (fire : FiringAt T tr t rules[48] σ) : cls (σ ⟨"x2",.msg⟩) ≠ cls (.fresh n) := by
  intro eq
  have ok := Exposure.respects (E := E) (by decide +kernel) n
  have safe := safePremiseUsing ok columns (independent "Honest")
    (by change rules.all (checked columns "Honest") = true; decide +kernel)
    (fun fire _ _ h => independent_clear fire (by decide +kernel)
      (by change rules.all (·.freshArgument "Honest" 1) = true; decide +kernel)
      (k := 1) rfl honest h) fire rules[48].premises[1] (List.getElem_mem ..)
  have no := safe (cls (σ ⟨"x2",.msg⟩)) (List.mem_singleton_self _)
  rw [eq] at no
  have bit := congrFun no []
  change decide (n = n) = false at bit
  simp at bit

end spdm_kex.PeerCredentials
