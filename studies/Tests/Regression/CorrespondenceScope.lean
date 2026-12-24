import TamarinDyLean.DyLeanProof
import TamarinDyLean.Traces.Events
import TamarinStandaloneTests.SemanticsDSLStandalone

set_option autoImplicit false

open Tamarin.DSL

-- Both the semantics and the derived model store the persistence flag and argument list
-- in each fact. Only the archived interface generates one constructor per name.
theory MixedFacts begin
rule Setup: [ ] --[ Seen(), Seen('a') ]-> [ F('a'), !F('a'), F() ]
rule Use: [ F('a'), !F('a'), F() ] --[ Used() ]-> [ ]
lemma observed: "All #i. Used() @ i ==> Ex #j. Seen() @ j"
lemma openQuery: "x = x"
lemma unguarded: "All #i. Ex #j. #j < #i"
lemma projection: "fst(<'a','b'>) = 'a'"
end

#tamarin_dylean MixedFacts.deep as MixedFacts.Model
namespace MixedFacts.Model
#tamarin_model_correspondence
/--
info: @@SEMANTICSIFF@@ 1 of 4 lemmas (standard axioms only)
proven MixedFacts.observed.semantics_iff_dsl
outside MixedFacts.openQuery
outside MixedFacts.unguarded
outside MixedFacts.projection
-/
#guard_msgs in
#tamarin_model_lemmas MixedFacts.deep
end MixedFacts.Model

example : MixedFacts.observed ↔ MixedFacts.Model.Holds MixedFacts.observed.deep :=
  MixedFacts.observed.semantics_iff_dsl

-- Guardedness has mathematical content. Every rational has a smaller rational.
-- DyLean timepoints have a least index, zero.
example : MixedFacts.unguarded := by
  intro tr _ θ _ i
  refine ⟨i - 1, ?_⟩
  change i - 1 < i
  apply Rat.sub_lt_iff.mpr
  simpa only [Rat.add_zero] using
    (Rat.add_lt_add_left (c := i)).mpr (show (0 : Rat) < 1 by decide)

namespace MixedFacts.Model
example : ¬ Holds MixedFacts.unguarded.deep := by
  intro h
  have ht := h DY.Trace.empty .base (Tamarin.linear_of_nodup _ (by decide)) (by intro ρ hρ; cases hρ)
  obtain ⟨j, hj⟩ := ht 0
  exact Nat.not_lt_zero j hj
end MixedFacts.Model

#tamarin_dylean Standalone.NonConfluentEqs.deep as ConflictingModel
namespace ConflictingModel
/-- error: could not prove confluence with `equationsCheckC`. The trace semantics is still available -/
#guard_msgs in
#tamarin_model_correspondence

-- The model computes two distinct constants, although the standalone proof
-- identifies them by symmetry and transitivity of the stated equations.
example : ¬ Holds Standalone.NonConfluentEqs.Same.deep := by
  intro h
  have ht := h DY.Trace.empty .base (Tamarin.linear_of_nodup _ (by decide)) (by intro ρ hρ; cases hρ)
  change Tamarin.node "a" [] = Tamarin.node "b" [] at ht
  exact (by decide : "a" ≠ "b") (Tamarin.node_inj ht).1
end ConflictingModel

#tamarin_dylean Standalone.UnguardedRestriction.deep as UnguardedModel
namespace UnguardedModel
/-- error: theory outside the DyLean fragment. Inspect `UnguardedModel.theoryData.fragmentReport.1` -/
#guard_msgs in
#tamarin_model_correspondence
end UnguardedModel

run_cmd do
  for n in [`ConflictingModel.fragment, `ConflictingModel.confluent, `ConflictingModel.semantics_iff,
            `UnguardedModel.fragment, `UnguardedModel.semantics_iff,
            `MixedFacts.openQuery.semantics_iff_dsl, `MixedFacts.unguarded.semantics_iff_dsl,
            `MixedFacts.projection.semantics_iff_dsl] do
    if (← Lean.getEnv).contains n then throwError "unexpected declaration {n}"
