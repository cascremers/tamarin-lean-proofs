/-
  Design document §14 items 31 and 34, §16 (D70): `value_preserved` of
  `examples/regression/trace/sapic-lookup-destructor-progress.spthy`, on Tamarin's translation of
  the process `insert 'cell','value'; lookup 'cell' as v in let <a, b> = unbox(box(<v, v>)) in
  event Seen(a, b)`, without hypotheses.

  `Seen(a, b)` follows the step that matches `<a, b>` against the stored `Let_1101(<x, y>, …)`,
  which the step of the equation `unbox(box(<x, y>)) = <x, y>` stored from `Let_111(box(<x, y>), …)`.
  The `lookup` step stored that fact as `box(<v, v>)` (`box` and pairs are injective) and logged
  `IsIn('cell', v)`; by `set_in`, `Insert('cell', v)` was logged, and the only `insert` stores
  `'value'`. So `a = b = v = 'value'`.
-/
import Distribution.examples.regression.trace.sapic_lookup_destructor_progress.Theory
import Distribution.Shared.SAPIC.TraceLemmas
import Distribution.Shared.SAPIC.FeatureTests

set_option linter.unusedSimpArgs false

open DY Tamarin Tamarin.SapicR

namespace SapicLookupDestructorProgress

#tamarin_disjointness

#sapic_origin_kit

attribute [local simp] Init insertcellvalue_0_ lookupcellasv_0_1 letabunboxboxvv_1_11 letabunboxboxvv_3_11 eventSeenab_0_111 letabunboxboxvv_2_11 letabunboxboxvv_4_11 lookupcellasv_1_1

/-- `box` and `pair` are at the root of no equation: they build nodes. -/
theorem box_node (args : List Bytes) : app sig "box" args = node "box" args := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem pair_node' (args : List Bytes) : app sig "pair" args = node "pair" args := TamarinDyLean.app_of_freeSym sig (by decide) _

/-- Nodes are equal iff their symbols and arguments are. -/
theorem node_eq_iff {f g : String} {as bs : List Bytes} : node f as = node g bs ↔ f = g ∧ as = bs :=
  ⟨node_inj, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

theorem value_preserved_proof : value_preserved := by
  intro tr h _ hr a b i hi
  obtain ⟨-, -, rin, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rule_cases mem_rules hst.mem at hm
  simp at hm
  obtain ⟨rfl, rfl⟩ := hm
  -- `State_111(prog, a, b, v)` is stored by the step that matches `<a, b>`
  obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  obtain ⟨p1, σ1, hs1, h1, -, -, ea, eb, -⟩ := origin_State_111 hes hu
  -- which consumed `Let_1101(<a, b>, …)`, stored by the step of the equation of `unbox`
  obtain ⟨u1, -, hu1, -⟩ := prem0_linear h1 rfl
  obtain ⟨p2, σ2, hs2, h2, -, e2, -⟩ := origin_Let_1101 hes hu1
  -- which consumed `Let_111(box(<x, y>), …)`, stored by the `lookup` step as `box(<v, v>)`
  obtain ⟨u2, -, hu2, -⟩ := prem0_linear h2 rfl
  obtain ⟨p3, σ3, hs3, h3, -, e3, -⟩ := origin_Let_111 hes hu2
  simp [tuple, box_node, pair_node', node_eq_iff] at e2 e3
  -- the `lookup` step logs `IsIn('cell', v)`, so `Insert('cell', v)` was logged: `v = 'value'`
  obtain ⟨t2, ⟨hins, -⟩, -⟩ := rin _ _ _ (act_of_step trace_disjoint h3 (by simp; exact ⟨rfl, rfl⟩))
  obtain ⟨p4, r4, σ4, hs4, hst4, -, hm4⟩ := step_of trace_disjoint hes hins
  rule_cases mem_rules hst4.mem at hm4
  simp at hm4
  rw [← ea, ← eb, ← e2.1, ← e2.2, ← e3.1, ← e3.2, hm4]
  exact ⟨rfl, rfl⟩

end SapicLookupDestructorProgress
