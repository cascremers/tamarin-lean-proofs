import External.imessage_pq3.model.PeerShares
import TamarinDyLean.ProtocolProofs.AllocationActions

namespace iMessagePQ3.DHDisclosures
open Tamarin.Semantics GroundExecution SessionIndex SignatureViews PeerShares
open SessionEvents (T R Q row)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

structure Issued (ex : Exe) where
  kind : Issuer
  index : Nat
  env : GSubst FV PV
  fire : Execution.Fired T ex index kind.rule env

abbrev Issued.key {ex} (a : Issued ex) := fr a.env a.kind.secret
def Issued.disclosure {ex} (a : Issued ex) : GFact FV PV E := match a.kind with
  | .registration => row "RevealECDHPreKey" [cls (pub a.env "A"),cls (share a.key)]
  | .ephemeral _ => row "RevealECDHKey" [cls (fr a.env "id"),cls (pub a.env "Me"),cls (share a.key)]

def Issued.leaked {ex} (a : Issued ex) := ∃ t, ex.trace.actionOccursAt a.disclosure t

theorem slot (h : Issuer) : h.rule.premises[h.slot]? = some (Execution.freshSlot ⟨h.secret,.fresh⟩) := by
  cases h with | registration => rfl | ephemeral k => cases k <;> rfl

private def record (g : GroundRuleInstance FV PV E) := g.actions.findSome? fun a =>
  if a.name == "ECDHPreKeyGen" then some (row "RevealECDHPreKey" a.args)
  else if a.name == "ECDHKeyGen" then some (row "RevealECDHKey" [a.args[0]?.getD (cls SessionIndex.one),
    a.args[1]?.getD (cls SessionIndex.one),a.args[3]?.getD (cls SessionIndex.one)]) else none

private theorem recorded {ex} (a : Issued ex) : record (a.kind.rule.inst E a.env) = some a.disclosure := by
  cases a with | mk h i σ fire =>
  cases h with | registration => rfl | ephemeral k => cases k <;> rfl

theorem Issued.same {ex} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (a b : Issued ex)
    (key : cls a.key = cls b.key) : a.disclosure = b.disclosure := by
  have eq := a.fire.sameAllocation b.fire valid (by decide +kernel) key
    (List.mem_map_of_mem (f := Fact.inst E a.env) (List.mem_of_getElem? (slot a.kind)))
    (List.mem_map_of_mem (f := Fact.inst E b.env) (List.mem_of_getElem? (slot b.kind)))
  exact Option.some.inj ((recorded a).symm.trans ((congrArg record eq).trans (recorded b)))

theorem Issued.other {ex} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (a : Issued ex)
    {i r σ v} (current : Execution.Fired T ex i r σ) (member : r ∈ rules)
    (oth : Execution.otherByActions a.kind.rule ⟨a.kind.secret,.fresh⟩ r v = true) : cls (σ v) ≠ cls a.key := by
  apply current.otherByActions_ne a.fire valid (by decide +kernel) _ (slot a.kind) member oth
  generalize a.kind = h
  cases h with | registration => rfl | ephemeral k => cases k <;> rfl

theorem shareCong {x y : M} (h : cls x = cls y) : cls (share x) = cls (share y) :=
  Msg.cls_eq_iff.mpr (EqE.cong "exp" [lit "g"] [] (Msg.cls_eq_iff.mp h))

theorem prekey {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[4] σ) : ∃ a : Issued ex, cls a.key = cls (fr σ "preKey") ∧ a.leaked := by
  obtain ⟨ep,he,τ,j,_,gen,fields⟩ := fire.origin valid R[4].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[2],R[2].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  let a : Issued ex := ⟨.registration,j,τ,gen⟩
  have who : cls (pub τ "A") = cls (pub σ "A") := Option.some.inj (field fields 0)
  have key : cls (fr τ "preKey") = cls (fr σ "preKey") := Option.some.inj (field fields 1)
  have shareEq := shareCong key
  refine ⟨a,key,((i+1 : Nat) : Rat),?_⟩
  change ex.trace.actionOccursAt (row "RevealECDHPreKey" [cls (pub τ "A"),cls (share (fr τ "preKey"))]) _
  rw [who,shareEq]
  exact (fire.firingAt valid).action R[4].actions[1] (List.getElem_mem ..)

theorem ephemeral {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[5] σ) : ∃ a : Issued ex, cls a.key = cls (fr σ "ecdhSk") ∧ a.leaked := by
  obtain ⟨ep,he,τ,j,_,gen,fields⟩ := fire.origin valid R[5].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[12],R[12].conclusions[7]),(R[18],R[18].conclusions[7]),(R[19],R[19].conclusions[7])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  all_goals
    have id : cls (fr τ "id") = cls (fr σ "id") := Option.some.inj (field fields 0)
    have who : cls (pub τ "Me") = cls (pub σ "A") := Option.some.inj (field fields 1)
    have key : cls (fr τ "ecdhSk") = cls (fr σ "ecdhSk") := Option.some.inj (field fields 2)
    have shareEq := shareCong key
    have logged : ex.trace.actionOccursAt (row "RevealECDHKey" [cls (fr τ "id"),cls (pub τ "Me"),cls (share (fr τ "ecdhSk"))]) ((i+1 : Nat) : Rat) := by
      rw [id,who,shareEq]
      exact (fire.firingAt valid).action R[5].actions[1] (List.getElem_mem ..)
  · exact ⟨⟨.ephemeral .initial,j,τ,gen⟩,key,_,logged⟩
  · exact ⟨⟨.ephemeral .withKem,j,τ,gen⟩,key,_,logged⟩
  · exact ⟨⟨.ephemeral .withoutKem,j,τ,gen⟩,key,_,logged⟩

end iMessagePQ3.DHDisclosures
