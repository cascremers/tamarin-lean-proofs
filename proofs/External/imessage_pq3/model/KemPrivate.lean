import External.imessage_pq3.model.KemProtection
import External.imessage_pq3.model.AuthenticatedPacket
import TamarinDyLean.ProtocolProofs.AllocationCheck

namespace iMessagePQ3.KemPrivate
open Tamarin.Semantics GroundExecution Exposure BranchingViews SessionIndex SignatureViews
open SessionEvents (T R Q row)
open ConstructorOccurrence (Site Guard)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

inductive Issuer where | registration | ephemeral
def Issuer.rule : Issuer → Rule | .registration => R[2] | .ephemeral => R[16]
def Issuer.secret : Issuer → String | .registration => "kemPreKey" | .ephemeral => "newKemSk"
def Issuer.slot : Issuer → Nat | .registration => 2 | .ephemeral => 0
def Issuer.owner : Issuer → String | .registration => "A" | .ephemeral => "Me"
def Issuer.event : Issuer → String | .registration => "RevealKemPreKey" | .ephemeral => "RevealKemKey"

structure Issued (ex : Exe) where
  kind : Issuer
  index : Nat
  env : GSubst FV PV
  fire : Execution.Fired T ex index kind.rule env

abbrev Issued.key {ex} (a : Issued ex) := fr a.env a.kind.secret
abbrev Issued.who {ex} (a : Issued ex) := cls (pub a.env a.kind.owner)
abbrev Issued.pk {ex} (a : Issued ex) := cls (KemSeal.publicKey a.key)
def Issued.leaked {ex} (a : Issued ex) := ∃ t, ex.trace.actionOccursAt (row a.kind.event [a.who,a.pk]) t

private theorem slot (h : Issuer) : h.rule.premises[h.slot]? = some (Execution.freshSlot ⟨h.secret,.fresh⟩) := by cases h <;> rfl
private def record (g : GroundRuleInstance FV PV E) := g.conclusions.findSome? fun a =>
  if a.name == "KemPreKey" then some ("RevealKemPreKey",a.args[0]?)
  else if a.name == "KemKey" then some ("RevealKemKey",a.args[0]?) else none
private theorem recorded {ex} (a : Issued ex) : record (a.kind.rule.inst E a.env) = some (a.kind.event,some a.who) := by
  cases a with | mk h i σ fire => cases h <;> rfl

theorem pkCong {x y : M} (h : cls x = cls y) : cls (KemSeal.publicKey x) = cls (KemSeal.publicKey y) :=
  Msg.cls_eq_iff.mpr (.cong "pqpk" [] [] (Msg.cls_eq_iff.mp h))

private theorem transfer {ex} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (a b : Issued ex)
    (key : cls a.key = cls b.key) (leak : a.leaked) : b.leaked := by
  have eq := a.fire.sameAllocation b.fire valid (by decide +kernel) key
    (List.mem_map_of_mem (f := Fact.inst E a.env) (List.mem_of_getElem? (slot a.kind)))
    (List.mem_map_of_mem (f := Fact.inst E b.env) (List.mem_of_getElem? (slot b.kind)))
  have data := Prod.mk.inj (Option.some.inj ((recorded a).symm.trans ((congrArg record eq).trans (recorded b))))
  unfold Issued.leaked at *
  rw [← data.1,← Option.some.inj data.2,← show a.pk = b.pk from pkCong key]
  exact leak

private def columns := IdentityKeys.cols.filter (fun x => x.1 != "KemPreKey" && x.1 != "KemKey" && x.1 != "NewKemKey") ++
  [("NewKemKey",[3]),("NonPQSecKey",[0]),("IdentityKey",[1])]
private def ignore (h : Issuer) (r : Rule) : Site → Bool
  | .variable v => v.sort == .pub || v.sort == .nat || Execution.otherAllocation h.rule ⟨h.secret,.fresh⟩ r v
  | _ => false
private abbrev atoms (n : Nat) (x : FV) : Bits := fun _ => decide (x = n)
private abbrev silent : Guard E := fun _ => false

/-- An application of decapsulation under a registered or rotated PQ3 public key
requires the matching private-key disclosure, even after quantum compromise. -/
theorem disclosed {ex} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (a : Issued ex) {u ρ}
    (used : Execution.Fired T ex u rules[47] ρ) (pk : cls (KemSeal.publicKey (msg ρ "x2")) = a.pk) : a.leaked := by
  have key := TamarinDyLean.free_application_argument AuthenticatedPacket.ok (f := "pqpk") (xs := [msg ρ "x2"]) (ys := [a.key])
    (by decide) (by decide : T.sig.hasSym "pqpk" 1 = true) (by decide : T.sig.hasSym "pqpk" 1 = true) pk 0 rfl rfl
    (used.sorted ⟨"x2",.msg⟩) (T.built_term AuthenticatedPacket.ok.natsyms a.fire.sorted (.var ⟨a.kind.secret,.fresh⟩) rfl)
  change cls (msg ρ "x2") = cls a.key at key
  obtain ⟨tag,raw⟩ := (show ∃ n, a.key = .fresh n from a.fire.sorted ⟨a.kind.secret,.fresh⟩)
  have law := laws .identity silent (atoms tag)
  have dirty : ¬ Clear ops none silent (atoms tag) law columns (rules[47].premises[1].inst E ρ) := by
    intro clean
    have off := clean (cls (msg ρ "x2")) (List.mem_singleton_self _)
    rw [key,raw] at off
    have bit := congrFun off []
    change decide (tag = tag) = false at bit
    simp at bit
  obtain ⟨ep,he,σ,i,_,step,hit⟩ := earlier ops none silent (atoms tag) law columns (ignore a.kind) valid
    (cutoff := u) (by
      intro i r σ _ step member s skip
      cases s with
      | application xs => contradiction
      | «variable» v =>
        simp only [ignore,Bool.or_eq_true,beq_iff_eq] at skip
        change ((BranchingViews.model ops none silent (atoms tag)).eval (σ v)).2 = clear
        have typed := step.sorted v
        rcases skip with (p | n) | other
        · rw [p] at typed
          obtain ⟨x,h⟩ := typed
          rw [h]; rfl
        · rw [n] at typed
          exact naturalClear .identity _ _ _ typed
        · rw [Execution.otherAllocation_fresh other] at typed
          obtain ⟨n,h⟩ := typed
          rw [h]
          funext path
          apply decide_eq_false
          rintro rfl
          apply step.otherAllocation_ne a.fire valid (by decide +kernel) _ (slot a.kind) member other (congrArg cls (h.trans raw.symm))
          generalize a.kind = k
          cases k <;> rfl) used (Nat.le_refl _) rules[47].premises[1] (List.getElem_mem ..) dirty
  have found : sites ops none columns (ignore a.kind) rules =
      [(R[6],Site.variable ⟨"sk",.fresh⟩),(R[7],Site.variable ⟨"kemKey",.fresh⟩)] := by
    generalize a.kind = h
    cases h <;> rfl
  rw [found] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨src,mem,τ,j,_,issue,fields⟩ := step.origin valid R[6].premises[0] (List.getElem_mem ..)
    change src ∈ [(R[2],R[2].conclusions[2])] at mem
    obtain rfl := List.mem_singleton.mp mem
    let b : Issued ex := ⟨.registration,j,τ,issue⟩
    have who : b.who = cls (pub σ "A") := Option.some.inj (field fields 0)
    have val : cls b.key = cls (fr σ "sk") := Option.some.inj (field fields 1)
    have leak : b.leaked := by
      refine ⟨((i+1 : Nat) : Rat),?_⟩
      change ex.trace.actionOccursAt (row "RevealKemPreKey" [b.who,b.pk]) _
      rw [who,show b.pk = cls (KemSeal.publicKey (fr σ "sk")) from pkCong val]
      exact (step.firingAt valid).action R[6].actions[1] (List.getElem_mem ..)
    obtain ⟨n,h⟩ := (show ∃ n, fr σ "sk" = .fresh n from step.sorted ⟨"sk",.fresh⟩)
    have same : n = tag := by
      apply Classical.byContradiction
      intro ne
      apply hit
      change ((BranchingViews.model ops none silent (atoms tag)).eval (fr σ "sk")).2 = clear
      rw [h]
      exact funext (fun _ => decide_eq_false ne)
    exact transfer valid b a (val.trans (congrArg cls (h.trans (same ▸ raw.symm)))) leak
  · obtain ⟨src,mem,τ,j,_,issue,fields⟩ := step.origin valid R[7].premises[0] (List.getElem_mem ..)
    change src ∈ [(R[16],R[16].conclusions[1])] at mem
    obtain rfl := List.mem_singleton.mp mem
    let b : Issued ex := ⟨.ephemeral,j,τ,issue⟩
    have who : b.who = cls (pub σ "A") := Option.some.inj (field fields 0)
    have val : cls b.key = cls (fr σ "kemKey") := Option.some.inj (field fields 1)
    have leak : b.leaked := by
      refine ⟨((i+1 : Nat) : Rat),?_⟩
      change ex.trace.actionOccursAt (row "RevealKemKey" [b.who,b.pk]) _
      rw [who,show b.pk = cls (KemSeal.publicKey (fr σ "kemKey")) from pkCong val]
      exact (step.firingAt valid).action R[7].actions[1] (List.getElem_mem ..)
    obtain ⟨n,h⟩ := (show ∃ n, fr σ "kemKey" = .fresh n from step.sorted ⟨"kemKey",.fresh⟩)
    have same : n = tag := by
      apply Classical.byContradiction
      intro ne
      apply hit
      change ((BranchingViews.model ops none silent (atoms tag)).eval (fr σ "kemKey")).2 = clear
      rw [h]
      exact funext (fun _ => decide_eq_false ne)
    exact transfer valid b a (val.trans (congrArg cls (h.trans (same ▸ raw.symm)))) leak
end iMessagePQ3.KemPrivate
