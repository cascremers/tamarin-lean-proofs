/-
  Design document §14 item 31 (D99): `first` and `first2` of `examples/sapic/fast/basic/let_pattern.spthy`,
  on Tamarin's translation of the process
  `let <x, y> = <'1', '2'> in in(pat_x); event E(x) else in(pat_x); event Fail(pat_x)`.

  `first`: `E(x)` is logged by `eventEx_0_11`; along the state facts, `x` is the first component of
  the `Let_1(<x, y>)` that `letxy_1_` consumed, which `letxy_0_` stored as `Let_1(<'1', '2'>)`, and
  pairs are injective (no equation has `pair` at its root).
  `first2`: `Fail` is logged after the else branch `letxy_2_`, which logs `Restr_letxy_2__1()`, whose
  restriction says that no `x`, `y` have `<x, y> = <'1', '2'>`: false for `x = '1'`, `y = '2'`.
-/
import Distribution.examples.sapic.fast.basic.let_pattern.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace PatternMatchLet

#tamarin_disjointness

#sapicf_origin_kit

attribute [local simp] Init letxy_0_ letxy_1_ letxy_2_ inpatx_0_1 eventEx_0_11 p_0_111 inpatx_0_2 eventFailpatx_0_21 p_0_211

/-- The roles of the theory's constructors (as `#tamarin_proof_traces` declares them). -/
instance : AppRoles := { role := rolesOf sig, priv := privOf sig }

/-- The theory's equations are known to the label theory (the builtins'). -/
theorem sig_known : KnownEqs sig := KnownEqs.of_check (by decide) (fun _ => rfl) (by decide)

theorem first_proof : first := by
  intro tr hr _ _ e x he
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  obtain ⟨pE, rE, σE, hsE, hE, rfl, haE⟩ := act_step trace_disjoint hes he
  rule_cases mem_rules hE.mem at haE
  simp only [eventEx_0_11, List.mem_singleton, Action.E.injEq] at haE
  subst haE
  obtain ⟨u, -, hu, -⟩ := step_prem hE 0 rfl
  obtain ⟨pI, σI, hsI, hI, rfl, -, hx, -⟩ := origin_State_11 hes hu
  obtain ⟨v, -, hv, -⟩ := step_prem hI 0 rfl
  obtain ⟨pL, σL, hsL, hL, rfl, hxL, -⟩ := origin_State_1 hes hv
  obtain ⟨w, -, hw, -⟩ := step_prem hL 0 rfl
  rcases origin_Let_1 hes hw with ⟨pS, σS, hsS, hS, rfl, hpair⟩
  rw [pair_node sig_known rfl, pair_node sig_known rfl] at hpair
  have := (node_inj hpair).2
  simp only [List.cons.injEq] at this
  rw [← hx, ← hxL, ← this.1]

theorem first2_proof : first2 := by
  intro tr hr _ hres ⟨e, x, he⟩
  obtain ⟨hlet, -⟩ := hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  obtain ⟨pF, rF, σF, hsF, hF, rfl, haF⟩ := act_step trace_disjoint hes he
  rule_cases mem_rules hF.mem at haF
  obtain ⟨u, -, hu, -⟩ := step_prem hF 0 rfl
  obtain ⟨pI, σI, hsI, hI, rfl, -⟩ := origin_State_21 hes hu
  obtain ⟨v, -, hv, -⟩ := step_prem hI 0 rfl
  obtain ⟨pL, σL, hsL, hL, rfl⟩ := origin_State_2 hes hv
  exact hlet _ (step_act trace_disjoint hL 0 rfl) _ _ rfl

end PatternMatchLet
