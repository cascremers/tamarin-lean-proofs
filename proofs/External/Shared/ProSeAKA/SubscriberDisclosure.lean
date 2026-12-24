import External.Shared.ProSeAKA.TrafficPolicy

namespace CorpusLarge.Prose
open Tamarin.Semantics TupleTags Derivation AgreementEvents
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private abbrev tagsK : List Tag := [⟨1,[.left],"k"⟩]
private abbrev site (m : Variant) := (m.theory.emitters "Rev").filter fun ep => tagsK.all fun a => a.fits ep.2

/-- Registration-key disclosure emits both a subscriber and a home-network
event. A downstream role can therefore use its authenticated home-network
identity when applying the source's honest-party exception. -/
theorem homeQuiet {m : Variant} {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)
    {σ t} (record : Record m ex σ) (honest : ex.trace.actionOccursAt (row "Honest" [m.cls (fr σ "idHN")]) t)
    (clean : ¬ Compromised m ex t) : Uncompromised m ex σ := by
  rintro ⟨u,rev⟩
  let sig := signature m
  obtain ⟨ep,he,τ,j,fire,_,args⟩ := Execution.firedTagged valid sig rev tagsK (by
    intro tag mem
    obtain rfl := List.mem_singleton.mp mem
    exact congrArg some (left_pair sig.fstEq (lit "k") (fr σ "k")))
  have sources : site m = [(Variant.cp.theory.rules[2],Variant.cp.theory.rules[2].actions[0]),
      (Variant.cp.theory.rules[3],Variant.cp.theory.rules[3].actions[0]),(release,release.actions[0]),(release,release.actions[1])] := by cases m <;> rfl
  change ep ∈ site m at he
  rw [sources] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  all_goals first
    | exact ((packetLaws m).separate "secureChannel" "k" (fr σ "k") (Option.some.inj (col args 1))).elim
    | skip
  all_goals
    obtain ⟨ep,hp,ρ,k,_,reg,eq⟩ := fire.origin valid release.premises[0] (List.getElem_mem ..)
    have producers : m.theory.producers "Ltk_Sym" = [(register,register.conclusions[0])] := by cases m <;> rfl
    obtain rfl := List.mem_singleton.mp (producers ▸ hp)
    have fields := congrArg (fun f : GFact FV PV m.equations => f.args) eq
    have ids : Identity m ρ τ := ⟨Option.some.inj (col fields 2),Option.some.inj (col fields 0),Option.some.inj (col fields 1)⟩
    have p : m.cls (pair (lit "k") (fr τ "k")) = m.cls (pair (lit "k") (fr σ "k")) := Option.some.inj (col args 1)
    have link := matchingRecords valid (show Record m ex τ from ⟨k,ρ,reg,ids⟩) record (parts m p).2
    have event := (fire.firingAt valid).action release.actions[1] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "Rev" [m.cls (fr τ "idHN"),m.cls (pair (lit "k") (fr τ "k"))]) _ at event
    have cert (x : String) : (fr τ x).Built m.theory.sig := m.theory.built_term (by cases m <;> intro h <;> contradiction)
      fire.sorted (.var ⟨x,.fresh⟩) (by cases m <;> rfl)
    exact clean ⟨_,cert "idHN",_,cert "k",_,event,link.home ▸ honest⟩

end CorpusLarge.Prose
