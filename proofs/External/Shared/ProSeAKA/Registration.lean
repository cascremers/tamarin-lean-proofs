import External.Shared.ProSeAKA.CryptoFields

namespace CorpusLarge.Prose
open Tamarin.Semantics
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev rule (m : Variant) (i : Nat) (h : i < m.theory.rules.length) := m.theory.rules[i]
abbrev homeChallenge (m : Variant) := rule m 21 (by cases m <;> decide +kernel)
abbrev clientResponse (m : Variant) := rule m 24 (by cases m <;> decide +kernel)
abbrev clientStart (m : Variant) := rule m 18 (by cases m <;> decide +kernel)

private abbrev startState (m : Variant) := (clientStart m).conclusions[0]'(by cases m <;> decide +kernel)

structure Identity (m : Variant) (σ τ : GSubst FV PV) : Prop where
  key : m.cls (fr σ "k") = m.cls (fr τ "k")
  sub : m.cls (fr σ "supi") = m.cls (fr τ "supi")
  home : m.cls (fr σ "idHN") = m.cls (fr τ "idHN")

theorem Identity.trans {m σ τ π} (a : Identity m σ τ) (b : Identity m τ π) : Identity m σ π :=
  ⟨a.key.trans b.key,a.sub.trans b.sub,a.home.trans b.home⟩
theorem Identity.symm {m σ τ} (a : Identity m σ τ) : Identity m τ σ := ⟨a.key.symm,a.sub.symm,a.home.symm⟩

abbrev Record (m : Variant) (ex : m.Exe) (σ : GSubst FV PV) := ∃ j τ, Execution.Fired m.theory ex j register τ ∧ Identity m τ σ

variable {m : Variant} {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)

include valid in
private theorem recordOfPremise {i r σ} (f : Execution.Fired m.theory ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (shape : p = register.conclusions[0]) : Record m ex σ := by
  subst p
  obtain ⟨ep,he,τ,j,_,registered,eq⟩ := f.origin valid register.conclusions[0] mem
  have ids : m.theory.producers "Ltk_Sym" = [(register,register.conclusions[0])] := by cases m <;> rfl
  obtain rfl := List.mem_singleton.mp (ids ▸ he)
  have a := congrArg (fun f : GFact FV PV m.equations => f.args) eq
  exact ⟨j,τ,registered,Option.some.inj (col a 2),Option.some.inj (col a 0),Option.some.inj (col a 1)⟩

include valid in
theorem homeRecord {i σ} (fire : Execution.Fired m.theory ex i (homeChallenge m) σ) : Record m ex σ := by
  cases m <;> exact recordOfPremise valid fire _ (List.getElem_mem (n := 2) (by decide)) rfl

include valid in
theorem clientRecord {i σ} (fire : Execution.Fired m.theory ex i (clientResponse m) σ) : Record m ex σ := by
  let r := clientResponse m
  let p := r.premises[0]'(by cases m <;> decide +kernel)
  obtain ⟨ep,he,τ,j,_,start,eq⟩ := fire.origin valid p (List.getElem_mem ..)
  have ids : m.theory.producers p.name = [(clientStart m,startState m)] := by cases m <;> rfl
  obtain rfl := List.mem_singleton.mp (ids ▸ he)
  have a := congrArg (fun f : GFact FV PV m.equations => f.args) eq
  obtain ⟨l,ρ,registered,h⟩ : Record m ex τ := by
    cases m <;> exact recordOfPremise valid start _ (List.getElem_mem (n := 0) (by decide)) rfl
  refine ⟨l,ρ,registered,h.trans ?_⟩
  cases m
  · exact ⟨Option.some.inj (col a 5),Option.some.inj (col a 0),Option.some.inj (col a 4)⟩
  · exact ⟨Option.some.inj (col a 5),Option.some.inj (col a 1),Option.some.inj (col a 4)⟩

include valid in
theorem matchingRecords {σ τ} (one : Record m ex σ) (two : Record m ex τ)
    (key : m.cls (fr σ "k") = m.cls (fr τ "k")) : Identity m σ τ := by
  obtain ⟨_,π,a,h⟩ := one
  obtain ⟨_,ρ,b,g⟩ := two
  obtain ⟨sub,home⟩ := sameRegistration valid a b (h.key.trans (key.trans g.key.symm))
  exact ⟨key,h.sub.symm.trans (sub.trans g.sub),h.home.symm.trans (home.trans g.home)⟩

abbrev Uncompromised (m : Variant) (ex : m.Exe) (σ : GSubst FV PV) := ¬ KeyLeaked m ex (fr σ "supi") (fr σ "k")

theorem Identity.transport {m : Variant} {ex : m.Exe} {σ τ} (id : Identity m σ τ) (clean : Uncompromised m ex τ) :
    Uncompromised m ex σ := by
  rintro ⟨t,leak⟩
  have payload : m.cls (pair (lit "k") (fr σ "k")) = m.cls (pair (lit "k") (fr τ "k")) := pairClassCong rfl id.key
  rw [id.sub,payload] at leak
  exact clean ⟨t,leak⟩

include valid in
theorem unavailable {τ i r σ} (known : Record m ex τ) (quiet : Uncompromised m ex τ)
    (fire : Execution.Fired m.theory ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "K")
    (same : (p.inst m.equations σ).args[0]? = some (m.cls (fr τ "k"))) : False := by
  obtain ⟨_,ρ,registered,h⟩ := known
  exact h.transport quiet (keyPrivate valid registered fire p mem name (same.trans (congrArg some h.key.symm)))

end CorpusLarge.Prose
