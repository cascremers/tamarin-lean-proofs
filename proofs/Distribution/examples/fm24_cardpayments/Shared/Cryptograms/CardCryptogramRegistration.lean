import Distribution.examples.fm24_cardpayments.Shared.Issuer.CardOnlineIssuerFlow
import TamarinDyLean.ProtocolProofs.AllocationSeparation
import TamarinDyLean.ProtocolProofs.ConstructorFields

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev Pub (σ : GS) (s : String) := σ ⟨s,.pub⟩
abbrev tick (i : Nat) := ((i+1 : Nat) : Rat)
abbrev row (s : String) (xs : List C) : GFact FV PV E := ⟨s,false,xs⟩
abbrev Seen (ex : Exe) (s : String) (xs : List C) := ∃ u, ex.trace.actionOccursAt (row s xs) u
abbrev cleanFresh : allRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by decide +kernel

structure Registration (ex : Exe) where
  index : Nat
  subst : GS
  fire : Fire ex index R[12] subst

abbrev Registration.pan {ex} (a : Registration ex) := cls (F a.subst "PAN")
abbrev Registration.master {ex} (a : Registration ex) := cls (F a.subst "MK")
abbrev Registration.bank {ex} (a : Registration ex) := cls (Pub a.subst "Issuer")

private theorem uniqueAt {ex} (valid : Valid ex) (a b : Registration ex) (slot : Nat) (key : C)
    (pa : (R[12].premises[slot]?.map (Fact.inst E a.subst)) = some ⟨"Fr",false,[key]⟩)
    (pb : (R[12].premises[slot]?.map (Fact.inst E b.subst)) = some ⟨"Fr",false,[key]⟩) :
    (R[12].inst E a.subst) = (R[12].inst E b.subst) := by
  have allocated (x : Registration ex) (h : R[12].premises[slot]?.map (Fact.inst E x.subst) =
      some ⟨"Fr",false,[key]⟩) : ⟨"Fr",false,[key]⟩ ∈ (ex.seq[x.index]'x.fire.within).1.premises := by
    rw [x.fire.same]
    exact List.mem_of_getElem? (by simpa only [Rule.inst,List.getElem?_map] using h)
  have eq := freshUnique valid key a.fire.within b.fire.within (allocated a pa) (allocated b pb)
  exact a.fire.same.symm.trans (by simpa only [eq] using b.fire.same)

theorem agreeByMaster {ex} (valid : Valid ex) {a b : Registration ex} (same : a.master = b.master) :
    a.pan = b.pan ∧ a.bank = b.bank := by
  have eq := uniqueAt valid a b 2 b.master (congrArg (fun x => some (row "Fr" [x])) same) rfl
  have field (n : Nat) := congrArg (fun s : GroundRuleInstance FV PV E =>
    (s.conclusions[3]?.map Fact.args).getD [] |>.getD n (cls (lit ""))) eq
  exact ⟨field 0,field 1⟩

theorem agreeByPan {ex} (valid : Valid ex) {a b : Registration ex} (same : a.pan = b.pan) : a.bank = b.bank := by
  have eq := uniqueAt valid a b 0 b.pan (congrArg (fun x => some (row "Fr" [x])) same) rfl
  exact congrArg (fun s : GroundRuleInstance FV PV E =>
    (s.conclusions[3]?.map Fact.args).getD [] |>.getD 1 (cls (lit ""))) eq

theorem registeredKey {ex i r σ} (valid : Valid ex) (f : Fire ex i r σ) (p : Fact TheoryTerm)
    (mem : p ∈ r.premises) (pan mk : C) (name : p.name = "Shk")
    (args : (p.inst E σ).args = [pan,mk]) : ∃ a : Registration ex, a.pan = pan ∧ a.master = mk := by
  obtain ⟨ep,he,τ,j,_,g,h⟩ := f.origin valid p mem
  rw [name] at he
  change ep ∈ [(R[12],R[12].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq := (congrArg Fact.args h).trans args
  exact ⟨⟨j,τ,g⟩,(List.cons.inj eq).1,(List.cons.inj (List.cons.inj eq).2).1⟩

theorem issuingBank {ex i r σ} (valid : Valid ex) (f : Fire ex i r σ) (a : Registration ex)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (bank : C) (name : p.name = "IssuingIssuer")
    (args : (p.inst E σ).args = [a.pan,bank]) : a.bank = bank := by
  obtain ⟨ep,he,τ,j,_,g,h⟩ := f.origin valid p mem
  rw [name] at he
  change ep ∈ [(R[12],R[12].conclusions[3])] at he
  obtain rfl := List.mem_singleton.mp he
  let b : Registration ex := ⟨j,τ,g⟩
  have eq := (congrArg Fact.args h).trans args
  exact (agreeByPan valid (a := a) (b := b) (List.cons.inj eq).1.symm).trans (List.cons.inj (List.cons.inj eq).2).1

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
