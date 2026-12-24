import Distribution.examples.fm24_cardpayments.Shared.KeyProtection.CardLocalPointModel
import TamarinDyLean.ProtocolProofs.AllocationConclusion

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication.Point
open Tamarin.Semantics Exposure ConstructorOccurrence IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def fields : Columns := [("AIP",[1]),
  ("ATC",[0]),
  ("Card_Ready_For_Cryptogram_C8",[1]),
  ("Card_Responded_To_ERRD_C8",[1]),
  ("Card_Responded_To_GPO_C8",[1]),
  ("CertIssuer",[1]),
  ("In",[0]),
  ("K",[0]),
  ("Out",[0]),
  ("Protected_Records",[1]),
  ("Set_Records_C8",[3]),
  ("Terminal_Ready_For_Cryptogram_C8",[6]),
  ("Terminal_Sent_ERRD_C8",[7]),
  ("Terminal_Sent_ReadRecord_C8",[7]),
  ("Unprotected_Records",[1])]

def ClearFact (s : Tags) (p : GFact FV PV E) := ∀ q ∈ select fields p, Safe s q

private theorem relevant {s : Tags} {σ : GS} (typed : σ.RespectsSorts deep.sig) (a : Site)
    (dirty : siteValue s σ a ≠ clear) : a.relevant = true := by
  cases a with
  | application => rfl
  | «variable» v =>
    have dom := typed v
    cases h : v.sort <;> rw [h] at dom
    case msg => simp [Site.relevant,h]
    case nat => simp [Site.relevant,h]
    all_goals
      obtain ⟨_,eq⟩ := dom
      apply False.elim
      apply dirty
      change visible s (cls (σ v)) = clear
      rw [eq]; rfl

abbrev obligations := ConstructorOccurrence.obligations symbol fields (allRules ++ [freshRule])

theorem publicPremise {ex s} (valid : Valid ex)
    (checked : ∀ {i r σ}, Fire ex i r σ → (∀ p ∈ r.premises, ClearFact s (p.inst E σ)) →
      ∀ a, (r,a) ∈ obligations → siteValue s σ a = clear) {i r σ}
    (fire : Fire ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) : ClearFact s (p.inst E σ) := by
  induction i using Nat.strongRecOn generalizing r σ p with
  | ind i ih =>
    obtain ⟨ep,found,τ,j,lt,made,eq⟩ := fire.origin valid p mem
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp found
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
    have produced := (List.mem_filter.mp hc).1
    have pre (q : Fact TheoryTerm) (hq : q ∈ r.premises) := ih j lt made q hq
    rw [← eq]
    intro x hx
    rw [select_inst] at hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    change visible s (cls (t.inst τ)) = clear
    rw [← encoded]
    apply Expr.clear_of_needs
    intro a needed
    by_cases held : a ∈ inputs symbol fields r
    · obtain ⟨input,fromQ,site⟩ := List.mem_flatMap.mp held
      obtain ⟨q,hq,arg⟩ := List.mem_flatMap.mp fromQ
      have m := List.mem_map_of_mem (f := fun t : TheoryTerm => (t.inst τ).cls E) arg
      rw [← select_inst] at m
      exact (ConstructorOccurrence.encode symbol input).clear_fields _ ((encoded s τ input).trans (pre q hq _ m)) a site
    · apply Classical.byContradiction
      intro hit
      apply hit
      apply checked made pre
      exact List.mem_flatMap.mpr ⟨r,hr,List.mem_flatMap.mpr ⟨t,List.mem_flatMap.mpr ⟨c,produced,ht⟩,
        List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨needed,by simp [relevant made.sorted a hit,held]⟩,rfl⟩⟩⟩

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication.Point
