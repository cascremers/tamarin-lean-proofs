import External.Shared.ProSeAKA.Registration

namespace CP_5G_Prose_authentication_protocol.AuthenticationResponse
open Tamarin.Semantics ConstructorOccurrence Exposure
open CorpusLarge.Prose
abbrev m := Variant.cp
abbrev T := m.theory
abbrev R := T.rules
abbrev E := m.equations
abbrev cls := m.cls
abbrev Exe := m.Exe
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev response (k rand : M) : M := .app "f2" [k,rand]
abbrev columns : Columns := ((allRules m).flatMap (fun r => r.premises ++ r.conclusions)).map fun p =>
  (p.name,(List.range p.args.length).filter fun i => !(["St_1_HN","St_2_HN"].contains p.name && i == 6))
private abbrev sites := obligations (observe "f2") columns (allRules m)

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem challenge {i0 σ0} (f0 : Execution.Fired T ex i0 R[30] σ0) :
    ∃ j τ, j < i0 ∧ Execution.Fired T ex j R[21] τ ∧ Identity m τ σ0 ∧ cls (fr τ "RAND") = cls (fr σ0 "RAND") ∧
      cls (response (fr τ "k") (fr τ "RAND")) = cls (v σ0 "XRES") := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[30].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[21],R[21].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  exact ⟨i1,σ1,lt1,f1,⟨Option.some.inj (col a1 4),Option.some.inj (col a1 1),Option.some.inj (col a1 0)⟩,
    Option.some.inj (col a1 7),Option.some.inj (col a1 6)⟩

include valid in
/-- The expected response remains in a private home-network state. Its use on
the return channel requires a handset computation with the registered key. -/
theorem sender {i σ} (recv : Execution.Fired T ex i R[30] σ) (quiet : Uncompromised m ex σ) :
    ∃ j τ, j < i ∧ Execution.Fired T ex j R[24] τ ∧ Identity m τ σ ∧ cls (v τ "RAND") = cls (fr σ "RAND") := by
  classical
  obtain ⟨_,ρ,_,sent,home,rand,expected⟩ := challenge valid recv
  let want := [cls (fr ρ "k"),cls (fr ρ "RAND")]
  let g := exactArgs want
  have law := cryptoLaws m "f2" (by decide) g
  have dirty := dirtyVariable law columns (p := R[30].premises[1]) (t := R[30].premises[1].args[3])
    (v := ⟨"XRES",.msg⟩) (by decide +kernel) (by decide +kernel) expected.symm (decide_eq_true rfl)
  obtain ⟨ep,he,τ,j,lt,made,hit⟩ := earlier _ g law columns valid recv R[30].premises[1] (List.getElem_mem ..) dirty
  change ep ∈ [sites[0],sites[1]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · have key : cls (fr τ "k") = cls (fr ρ "k") := Option.some.inj (col (arguments_of_hit hit) 0)
    have nonce : cls (v τ "RAND") = cls (fr ρ "RAND") := Option.some.inj (col (arguments_of_hit hit) 1)
    have id := matchingRecords valid (clientRecord (m := m) valid made) (homeRecord (m := m) valid sent) key
    exact ⟨j,τ,lt,made,id.trans home,nonce.trans rand⟩
  · exact (unavailable valid (homeRecord (m := m) valid sent) (home.transport quiet) made (allRules m)[55].premises[0]
      (List.getElem_mem ..) rfl (col (arguments_of_hit hit) 0)).elim

end CP_5G_Prose_authentication_protocol.AuthenticationResponse
