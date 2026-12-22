import Tamarin.Proofs.Formulas
import Tamarin.Proofs.Rules
import TamarinDyLean.DyLeanProof
import TamarinDyLean.Correspondence.Subterm
import TamarinDyLean.Correspondence.FragmentCheck
import TamarinDyLean.Equations.ConfluenceCheck

set_option autoImplicit false

/-! Reversing the ground equation preserves message equality. The same observation and
closed subterm query have opposite verdicts in the two generated models. -/

open Tamarin.DSL

theory FoldedSubterm begin
functions: seed/0, box/1, tag/0
equations: box(seed()) = tag()
rule Observe: [] --[ Seen(seed(), tag()) ]-> []
lemma part: exists-trace "Ex x y #i. Seen(x,y)@i & x << y"
end

theory ExpandedSubterm begin
functions: seed/0, box/1, tag/0
equations: tag() = box(seed())
rule Observe: [] --[ Seen(seed(), tag()) ]-> []
lemma part: exists-trace "Ex x y #i. Seen(x,y)@i & x << y"
end

#tamarin_dylean FoldedSubterm.deep as FoldedSubterm.Model
namespace FoldedSubterm.Model
#tamarin_model_correspondence
#tamarin_model_lemmas FoldedSubterm.deep
end FoldedSubterm.Model

#tamarin_dylean ExpandedSubterm.deep as ExpandedSubterm.Model
namespace ExpandedSubterm.Model
#tamarin_model_correspondence
#tamarin_model_lemmas ExpandedSubterm.deep
end ExpandedSubterm.Model

namespace EquationOrientationTests
open Tamarin.Semantics
open TamarinDyLean

/-- The previous definition of a representative, expressed using the two rule lists. -/
private def representativeByRules {FN PN : Type} (sig : Signature) (m n : Msg FN PN) : Prop :=
  n.Built sig ∧ EqE (sig.rewriteRules ++ sig.acEquations) m n ∧
    ∀ n', EqE sig.acEquations n n' → ∀ u, (u = n' ∨ SubSynt u n') →
      ∀ e ∈ sig.rewriteRules, ∀ θ : Nat → Msg FN PN, u ≠ e.lhs.inst θ

example {FN PN : Type} (sig : Signature) (s t : Msg FN PN) :
    Subterm sig s t ↔ ∃ u v, representativeByRules sig s u ∧ representativeByRules sig t v ∧
      SubAC sig.acEquations u v := by
  simp [Subterm, IsNormalFormOf, representativeByRules, eqE_parts, NormalForm, Signature.redexPatterns]

abbrev M := Msg FV PV
def seed : M := .app "seed" []
def tag : M := .app "tag" []
def boxed : M := .app "box" [seed]

private theorem transport {E F : List Equation}
    (gens : ∀ r ∈ E, r ∈ F ∨ (⟨r.rhs, r.lhs⟩ : Equation) ∈ F) {a b : M}
    (h : EqE E a b) : EqE F a b := by
  apply (eqE_iff F).mpr
  apply Tamarin.EqE.of_rules (he := (eqE_iff E).mp h)
  intro r hr θ
  rcases gens r hr with hr | hr
  · exact .step (.root hr θ)
  · exact (Tamarin.EqE.step (.root hr θ)).symm

/-- All ground messages have the same equality in the two theories. -/
example (a b : M) : EqE FoldedSubterm.sig.equations a b ↔ EqE ExpandedSubterm.sig.equations a b := by
  constructor <;> apply transport <;> decide +kernel

abbrev below (sig : Signature) := Subterm sig seed tag

private theorem builtConst {sig : Signature} {f : FunctionSymbolName} (h : sig.hasSym f 0 = true) :
    Msg.Built sig (Term.app f [] : M) :=
  .app _ [] h (by simp)

/-- Specialize the no-AC characterization of strict subterms to the two observed messages. -/
private theorem subterm_iff_nf (sig : Signature) (hAC : sig.acEquations = [])
    (hR : sig.rewriteRules = sig.rules) (sc : sig.subtermConvergentK = true)
    (ck : Tamarin.equationsCheck sig.rules = true)
    (hs : (Tamarin.nf sig.rules seed).Built sig) (ht : (Tamarin.nf sig.rules tag).Built sig) :
    below sig ↔ SubSynt (Tamarin.nf sig.rules seed) (Tamarin.nf sig.rules tag) :=
  sub_iff_nf hAC hR ((Signature.subtermConvergent_eq sig).trans sc)
    (Tamarin.confluent_of_check ck) hs ht

private theorem folded : ¬ below FoldedSubterm.sig := by
  intro h
  have hs : Tamarin.nf FoldedSubterm.sig.rules seed = seed := by
    simp only [seed, Tamarin.nf, List.map_nil]
    rfl
  have ht : Tamarin.nf FoldedSubterm.sig.rules tag = tag := by
    simp only [tag, Tamarin.nf, List.map_nil]
    rfl
  have bs : seed.Built FoldedSubterm.sig := builtConst (sig := FoldedSubterm.sig) (f := "seed") rfl
  have bt : tag.Built FoldedSubterm.sig := builtConst (sig := FoldedSubterm.sig) (f := "tag") rfl
  have h' := (subterm_iff_nf FoldedSubterm.sig rfl rfl (by decide +kernel) (by decide +kernel)
    (hs.symm ▸ bs) (ht.symm ▸ bt)).mp h
  rw [hs, ht] at h'
  exact (by simp [seed, tag, Term.nodes] : ¬ seed.nodes < tag.nodes) h'.nodes_lt

private theorem expanded : below ExpandedSubterm.sig := by
  have hs : Tamarin.nf ExpandedSubterm.sig.rules seed = seed := by
    simp only [seed, Tamarin.nf, List.map_nil]
    rfl
  have ht : Tamarin.nf ExpandedSubterm.sig.rules tag = boxed := by
    simp only [seed, tag, boxed, Tamarin.nf, List.map_nil]
    rfl
  have bs : seed.Built ExpandedSubterm.sig := builtConst (sig := ExpandedSubterm.sig) (f := "seed") rfl
  have bt : boxed.Built ExpandedSubterm.sig := .app _ [seed] rfl (by simpa using bs)
  apply (subterm_iff_nf ExpandedSubterm.sig rfl rfl (by decide +kernel) (by decide +kernel)
    (hs.symm ▸ bs) (ht.symm ▸ bt)).mpr
  rw [hs, ht]
  exact .arg (by simp)

private def valuation : Valuation FV PV := ⟨fun x => match x.sort with
  | .fresh => .fresh 0
  | .nat => .app "%1" []
  | _ => .pub ByteArray.empty, fun _ => 0⟩

private theorem valuationSorts (sig : Signature) : valuation.RespectsSorts sig := by
  intro x
  simp only [valuation]
  cases x.sort <;> simp [InDomain]
  · exact .pub _
  · exact .one

/-- Any event witnessing the query came from Observe, whose two arguments have the folded classes. -/
theorem folded_query : ¬ FoldedSubterm.part := by
  intro h
  obtain ⟨seq, S, hr, _, hmod⟩ := (holds_existsTrace_iff _ _ _ _ rfl).mp h
  have hsat := hmod valuation (valuationSorts _)
  simp only [FoldedSubterm.part.deep] at hsat
  tamarin_sat at hsat
  obtain ⟨x, _, y, _, _, ⟨k, g, S', _, hk, hseen⟩, hxy⟩ := hsat
  have hg := Theory.isGroundInstance_of_action (hr.step_at hk).2.1 hseen (by simp)
  have hrules : FoldedSubterm.deep.rules = [FoldedSubterm.Observe.deep] := rfl
  simp only [hrules, isGroundInstance_cons, isGroundInstance_nil, or_false] at hg
  obtain ⟨σ, _, rfl⟩ := hg
  simp [FoldedSubterm.Observe.deep, Rule.inst, Fact.inst, Term.inst_app] at hseen
  obtain ⟨hx, hy⟩ := hseen
  obtain ⟨u, v, ⟨bu, eu, nu⟩, ⟨bv, ev, nv⟩, sub⟩ := hxy
  apply folded
  exact ⟨u, v, ⟨bu, (Quotient.exact hx.symm).trans eu, nu⟩,
    ⟨bv, (Quotient.exact hy.symm).trans ev, nv⟩, sub⟩

/-- One step of Observe from the empty state witnesses the same query in the expanded theory. -/
theorem expanded_query : ExpandedSubterm.part := by
  apply (holds_existsTrace_iff _ _ _ _ rfl).mpr
  let g := ExpandedSubterm.Observe.deep.inst ExpandedSubterm.sig.equations valuation.msg
  let S : State FV PV ExpandedSubterm.sig.equations := Multiset.empty
  have step : Steps ExpandedSubterm.sig ExpandedSubterm.deep.protocolAndDeductionRules S g S := by
    refine ⟨⟨ExpandedSubterm.Observe.deep, ?_, valuation.msg, valuationSorts _, rfl⟩, ?_, ?_, ?_⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (.head _))
    · funext f
      simp [S, g, ExpandedSubterm.Observe.deep, Rule.inst, lfacts, Multiset.empty, Multiset.union,
        Multiset.diff, Multiset.ofList]
    · intro f
      simp [S, g, ExpandedSubterm.Observe.deep, Rule.inst, lfacts, Multiset.empty, Multiset.ofList]
    · intro f
      simp [S, g, ExpandedSubterm.Observe.deep, Rule.inst, pfacts, Multiset.empty, Multiset.ofList, Multiset.toSet]
  have hr := Reachable.step Reachable.empty step (fun _ _ => by simp [FreshOf])
  refine ⟨[(g, S)], S, hr, ?_, ?_⟩
  · intro _ h
    cases h
  · intro θ _
    simp only [ExpandedSubterm.part.deep]
    tamarin_sat
    refine ⟨seed, builtConst rfl, tag, builtConst rfl, _, ⟨0, g, S, rfl, rfl, ?_⟩, expanded⟩
    exact .head _

theorem model_queries :
    (¬ FoldedSubterm.Model.Holds FoldedSubterm.part.deep) ∧ ExpandedSubterm.Model.Holds ExpandedSubterm.part.deep :=
  ⟨fun h => folded_query (FoldedSubterm.part.semantics_iff_dsl.mpr h),
   ExpandedSubterm.part.semantics_iff_dsl.mp expanded_query⟩

end EquationOrientationTests
