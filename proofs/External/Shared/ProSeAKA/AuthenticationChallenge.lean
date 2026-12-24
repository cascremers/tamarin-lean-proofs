import External.Shared.ProSeAKA.Registration

namespace CorpusLarge.Prose.AuthenticationChallenge
open Tamarin.Semantics ConstructorOccurrence Exposure
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev counter (a b : M) : M := .app "union" [a,b]
abbrev clientCount (σ : GSubst FV PV) := counter (v σ "SqnUE") (v σ "dif")
abbrev homeCount (σ : GSubst FV PV) := counter (v σ "SqnHN") (lit "1")
private abbrev ts (x : Var) : TheoryTerm := .var x
private abbrev message (s : String) := ts ⟨s,.msg⟩
private abbrev inputArgs : List TheoryTerm := [ts ⟨"k",.fresh⟩,.app "pair" [.app "union" [message "SqnUE",message "dif"],message "RAND"]]
private def columns (m : Variant) : Columns := ((allRules m).flatMap (fun r => r.premises ++ r.conclusions)).map fun p =>
  (p.name,List.range p.args.length)
private abbrev sites (m : Variant) := obligations (observe "f1") (columns m) (allRules m)

variable {m : Variant} {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)

include valid in
/-- The MAC checked by the handset binds the home network's challenge and its
sequence counter to the same registered subscriber in both ProSe variants. -/
theorem sender {i σ} (recv : Execution.Fired m.theory ex i (clientResponse m) σ) (quiet : Uncompromised m ex σ) :
    ∃ j τ, j < i ∧ Execution.Fired m.theory ex j (homeChallenge m) τ ∧ Identity m τ σ ∧
      m.cls (fr τ "RAND") = m.cls (v σ "RAND") ∧ m.cls (homeCount τ) = m.cls (clientCount σ) := by
  classical
  let want := [m.cls (fr σ "k"),m.cls (pair (clientCount σ) (v σ "RAND"))]
  let g := exactArgs want
  have law := cryptoLaws m "f1" (by decide) g
  have enrolled := clientRecord valid recv
  cases m
  · let r := clientResponse .cp
    have dirty := dirtyAt law (columns .cp) (σ := σ) (p := r.premises[2]) (t := r.premises[2].args[0])
      (by decide +kernel) (args := inputArgs) (by decide +kernel) (decide_eq_true rfl)
    obtain ⟨ep,he,τ,j,lt,made,hit⟩ := earlier _ g law _ valid recv r.premises[2] (List.getElem_mem ..) dirty
    change ep ∈ [(sites .cp)[0],(sites .cp)[1]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · have key : Variant.cp.cls (fr τ "k") = Variant.cp.cls (fr σ "k") := Option.some.inj (col (arguments_of_hit hit) 0)
      have body : Variant.cp.cls (pair (homeCount τ) (fr τ "RAND")) = Variant.cp.cls (pair (clientCount σ) (v σ "RAND")) :=
        Option.some.inj (col (arguments_of_hit hit) 1)
      have pieces := CP_5G_Prose_authentication_protocol.Path.parts body
      exact ⟨j,τ,lt,made,matchingRecords valid (homeRecord (m := .cp) valid made) enrolled key,pieces.2,pieces.1⟩
    · exact (unavailable valid enrolled quiet made (allRules .cp)[54].premises[0] (List.getElem_mem ..) rfl (col (arguments_of_hit hit) 0)).elim
  · let r := clientResponse .up
    have dirty := dirtyAt law (columns .up) (σ := σ) (p := r.premises[3]) (t := r.premises[3].args[0])
      (by decide +kernel) (args := inputArgs) (by decide +kernel) (decide_eq_true rfl)
    obtain ⟨ep,he,τ,j,lt,made,hit⟩ := earlier _ g law _ valid recv r.premises[3] (List.getElem_mem ..) dirty
    change ep ∈ [(sites .up)[0],(sites .up)[1]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · have key : Variant.up.cls (fr τ "k") = Variant.up.cls (fr σ "k") := Option.some.inj (col (arguments_of_hit hit) 0)
      have body : Variant.up.cls (pair (homeCount τ) (fr τ "RAND")) = Variant.up.cls (pair (clientCount σ) (v σ "RAND")) :=
        Option.some.inj (col (arguments_of_hit hit) 1)
      have pieces := UP_5G_Prose_authentication_protocol.Path.parts body
      exact ⟨j,τ,lt,made,matchingRecords valid (homeRecord (m := .up) valid made) enrolled key,pieces.2,pieces.1⟩
    · exact (unavailable valid enrolled quiet made (allRules .up)[48].premises[0] (List.getElem_mem ..) rfl (col (arguments_of_hit hit) 0)).elim

end CorpusLarge.Prose.AuthenticationChallenge
