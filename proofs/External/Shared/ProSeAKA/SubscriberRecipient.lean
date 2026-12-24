import External.Shared.ProSeAKA.HomeDecryptionKey

namespace CorpusLarge.Prose.PrivateIdentifiers
open Tamarin.Semantics ConstructorOccurrence Derivation
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

abbrev pk (k : M) : M := .app "pk" [k]

theorem publicKeyInjective (m : Variant) {x y : M} (eq : m.cls (pk x) = m.cls (pk y)) : m.cls x = m.cls y :=
  Option.some.inj (col (application_fields (observe "pk") [x] [y] (cryptoLawsWithPk m "pk" (by decide) _) eq) 0)

variable {m : Variant} {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)

include valid in
theorem subscriberHome {j σ} (reg : Execution.Fired m.theory ex j register σ) :
    ∃ i τ, Execution.Fired m.theory ex i homeSetup τ ∧ m.cls (fr τ "idHN") = m.cls (fr σ "idHN") := by
  obtain ⟨ep,he,τ,i,_,fire,eq⟩ := reg.origin valid register.premises[4] (List.getElem_mem ..)
  have sites : m.theory.producers "HN" = [(homeSetup,homeSetup.conclusions[0])] := by cases m <;> rfl
  obtain rfl := List.mem_singleton.mp (sites ▸ he)
  exact ⟨i,τ,fire,Option.some.inj (col (congrArg (fun f : GFact FV PV m.equations => f.args) eq) 0)⟩

include valid in
theorem recipient {j σ i ρ u owner} (reg : Execution.Fired m.theory ex j register σ)
    (setup : Execution.Fired m.theory ex u homeSetup owner) (home : m.cls (fr owner "idHN") = m.cls (fr σ "idHN"))
    (start : Execution.Fired m.theory ex i (clientStart m) ρ) (same : m.cls (fr ρ "supi") = m.cls (fr σ "supi")) :
    m.cls (v ρ "pk_HN") = m.cls (pk (fr owner "sk_HN")) := by
  have credential : Record m ex ρ := by
    obtain ⟨ep,he,τ,i,_,issue,eq⟩ := start.origin valid (register.conclusions[0]) (by cases m <;> exact List.getElem_mem (n := 0) (by decide))
    have sites : m.theory.producers "Ltk_Sym" = [(register,register.conclusions[0])] := by cases m <;> rfl
    obtain rfl := List.mem_singleton.mp (sites ▸ he)
    have a := congrArg (fun f : GFact FV PV m.equations => f.args) eq
    exact ⟨i,τ,issue,Option.some.inj (col a 2),Option.some.inj (col a 0),Option.some.inj (col a 1)⟩
  obtain ⟨_,τ,issue,fields⟩ := credential
  have first := issue.sameAllocation reg valid (cleanFresh m) (fields.sub.trans same)
    (List.getElem_mem (n := 0) (by change 0 < 5; decide)) (List.getElem_mem (n := 0) (by change 0 < 5; decide))
  have homeId := congrArg (fun g : GroundRuleInstance FV PV m.equations => g.actions[0]?.bind fun a => a.args[1]?) first
  let p := (clientStart m).premises[2]'(by cases m <;> decide +kernel)
  obtain ⟨ep,he,π,l,_,site,eq⟩ := start.origin valid p (List.getElem_mem ..)
  have sites : m.theory.producers p.name = [(homeSetup,homeSetup.conclusions[1])] := by cases m <;> rfl
  obtain rfl := List.mem_singleton.mp (sites ▸ he)
  have a := congrArg (fun f : GFact FV PV m.equations => f.args) eq
  have addr : m.cls (fr π "idHN") = m.cls (fr ρ "idHN") := by cases m <;> exact Option.some.inj (col a 0)
  have key : m.cls (pk (fr π "sk_HN")) = m.cls (v ρ "pk_HN") := by cases m <;> exact Option.some.inj (col a 1)
  have addrEq := addr.trans (fields.home.symm.trans ((Option.some.inj homeId).trans home.symm))
  have second := site.sameAllocation setup valid (cleanFresh m) addrEq
    (List.getElem_mem (n := 1) (by change 1 < 2; decide)) (List.getElem_mem (n := 1) (by change 1 < 2; decide))
  have pkEq := congrArg (fun g : GroundRuleInstance FV PV m.equations => g.conclusions[1]?.bind fun a => a.args[1]?) second
  exact key.symm.trans (Option.some.inj pkEq)

end CorpusLarge.Prose.PrivateIdentifiers
