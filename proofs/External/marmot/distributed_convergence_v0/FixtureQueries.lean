import External.marmot.distributed_convergence_v0.FixtureInvariant

namespace distributed_convergence_v0.Fixtures
open Tamarin.Semantics FiniteRows

abbrev runVar : Var := ⟨"run", .msg⟩

def queryChecks (ps : List (Fact TheoryTerm)) : Bool :=
  !ps.isEmpty && uniform runVar ps && ps.all fun p => tracked.contains p.name && p.args.tail.all flat

theorem matchObserved {tr : Trace FV PV E}
    (valid : IsTrace distributed_convergence_v0.deep.sig distributed_convergence_v0.deep.protocolAndDeductionRules tr)
    (θ : GSubst FV PV) (ps : List (Fact TheoryTerm)) (checks : queryChecks ps = true)
    (events : ∀ p ∈ ps, ∃ t, tr.actionOccursAt (p.inst E θ) t) :
    ∃ c ∈ cases, c.Realized tr ((θ runVar).cls E) ∧ ∃ b ∈ join c.rows ps [], Agrees θ E b := by
  simp only [queryChecks, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at checks
  obtain ⟨⟨nonempty, heads⟩, checks⟩ := checks
  have observed : ∀ p ∈ ps, Covered cases tr ((θ runVar).cls E) (p.inst E θ) := by
    intro p hp
    obtain ⟨t, seen⟩ := events p hp
    exact covered valid seen (List.contains_iff_mem.mp (checks p hp).1) (uniform_head θ heads hp)
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (List.isEmpty_eq_false_iff.mp nonempty)
  obtain ⟨c, hc, init, _⟩ := observed a ha
  refine ⟨c, hc, init, join_complete lit_inj θ c.rows ((θ runVar).cls E) ps [] (fun p hp => List.all_eq_true.mpr (checks p hp).2) (by simp [Agrees]) ?_⟩
  intro p hp
  obtain ⟨d, hd, other, row⟩ := observed p hp
  obtain rfl := unique valid _ c hc d hd init other
  exact row

def allMatches (ps : List (Fact TheoryTerm)) (test : Fixture → Bindings → Bool) : Bool :=
  cases.all fun c => (join c.rows ps []).all (test c)

theorem ofMatches {ps test} (checked : allMatches ps test = true) {c : Fixture} (hc : c ∈ cases)
    {b : Bindings} (hb : b ∈ join c.rows ps []) : test c b = true :=
  List.all_eq_true.mp (List.all_eq_true.mp checked c hc) b hb

def sameLabel (x y : TheoryTerm) (b : Bindings) : Bool :=
  (read b x).any fun s => read b y == some s

theorem sameLabel_sound {θ : GSubst FV PV} {b : Bindings} (agree : Agrees θ E b) (x y : TheoryTerm)
    (h : sameLabel x y b = true) : EqE E (x.inst θ) (y.inst θ) := by
  cases hx : read b x with
  | none => simp [sameLabel, hx] at h
  | some s =>
    have hy : read b y = some s := by simpa [sameLabel, hx] using h
    exact Quotient.exact ((read_sound agree x s hx).trans (read_sound agree y s hy).symm)

def label (b : Bindings) (v : Var) : String := (b.lookup v).getD ""

def witnessRow (b : Bindings) (p : Fact TheoryTerm) : Row :=
  ⟨p.name, p.persistent, p.args.tail.map (fun x => (read b x).getD "")⟩

def hasWitness (shared : List Var) (ps : List (Fact TheoryTerm)) (c : Fixture) (b : Bindings) : Bool :=
  (join c.initial ps b).any fun w =>
    (shared.all fun v => b.lookup v == some (label w v)) &&
    ps.all fun p => c.initial.contains (witnessRow w p)

theorem witness_sound {θ : GSubst FV PV} {b : Bindings} {tr : Trace FV PV E} {c : Fixture}
    (init : c.Realized tr ((θ runVar).cls E)) (agree : Agrees θ E b) {shared ps}
    (checked : hasWitness shared ps c b = true) :
    ∃ w, (∀ v ∈ shared, (θ v).cls E = lit (label w v)) ∧
      ∀ p ∈ ps, ∃ t, tr.actionOccursAt ((witnessRow w p).atRun ((θ runVar).cls E)) t := by
  obtain ⟨w, _, good⟩ := List.any_eq_true.mp checked
  simp only [Bool.and_eq_true] at good
  obtain ⟨vars, rows⟩ := good
  refine ⟨w, fun v hv => agree v _ (eq_of_beq (List.all_eq_true.mp vars v hv)), ?_⟩
  exact fun p hp => init _ (List.contains_iff_mem.mp (List.all_eq_true.mp rows p hp))

end distributed_convergence_v0.Fixtures
