/-
  Design document §14 item 31 (D99): `second_process_covered` of
  `examples/sapic/fast/basic/operator-precedence-5.spthy`, on Tamarin's translation of the process
  `let pat_x = '1' in in(=pat_x); event E(pat_x) | in(=pat_x); event E(pat_x) |
  in(=pat_x); event E(pat_x)`.

  Tamarin substitutes the `let` into the three processes: the three rules that log `E` log `E('1')`.
-/
import Distribution.examples.sapic.fast.basic.operator_precedence_5.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace OperatorPrecedenceLetTriple

#tamarin_disjointness

attribute [local simp] Init p_0_ p_0_1 in_0_11 eventE_0_111 p_0_1111 in_0_12 eventE_0_121 p_0_1211 in_0_2 eventE_0_21 p_0_211

theorem second_process_covered_proof : second_process_covered := by
  intro tr hr _ _ e x he
  obtain ⟨r, σ, b, hr, -, ha, -⟩ := action_siblings trace_disjoint hr he
  rule_cases mem_rules hr at ha
  all_goals simpa using ha

end OperatorPrecedenceLetTriple
