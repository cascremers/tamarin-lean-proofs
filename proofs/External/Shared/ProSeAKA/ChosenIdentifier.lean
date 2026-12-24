import External.Shared.ProSeAKA.PrivateIdentifiers

namespace CorpusLarge.Prose.PrivateIdentifiers
open Tamarin.Semantics SealedExposure Derivation Exposure
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

noncomputable def observer (m : Variant) (c : Cipher) (target : m.Q) (lock : m.Q → Bool) : Observer m.equations := by
  classical
  exact ⟨c,lock,fun n => decide (m.cls (.fresh n) = target),
    SealedExposure.respects (by cases m <;> decide +kernel) _ _ _⟩

theorem cleanFresh (m : Variant) : m.theory.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by
  cases m <;> decide +kernel

theorem freshClear {m : Variant} {c target lock} {ex : m.Exe} {i r σ} (fire : Execution.Fired m.theory ex i r σ)
    (x : Var) (sort : x.sort = .fresh) (dis : m.cls (σ x) ≠ target) : (observer m c target lock).term (σ x) = clear := by
  classical
  have dom := fire.sorted x
  rw [sort] at dom
  obtain ⟨n,value⟩ := dom
  rw [value] at dis ⊢
  funext p
  exact decide_eq_false dis

theorem allocationValue {m : Variant} {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)
    {i r σ} (fire : Execution.Fired m.theory ex i r σ) (x : TheoryTerm) (slot : (⟨"Fr",false,[x]⟩ : Fact TheoryTerm) ∈ r.premises) :
    ∃ n : FV, m.cls (x.inst σ) = m.cls (.fresh n) := by
  obtain ⟨ep,he,τ,_,_,fresh,eq⟩ := fire.origin valid _ slot
  have sources : m.theory.producers "Fr" = [(freshRule,freshRule.conclusions[0])] := by cases m <;> rfl
  obtain rfl := List.mem_singleton.mp (sources ▸ he)
  obtain ⟨n,name⟩ := fresh.sorted ⟨"x",.fresh⟩
  have val : m.cls (fr τ "x") = m.cls (x.inst σ) := Option.some.inj (col (congrArg (fun f : GFact FV PV m.equations => f.args) eq) 0)
  exact ⟨n,val.symm.trans (congrArg m.cls name)⟩

theorem allocatedClear {m : Variant} {c target lock} {x : M} (allocated : ∃ n : FV, m.cls x = m.cls (.fresh n))
    (different : m.cls x ≠ target) : (observer m c target lock).term x = clear := by
  classical
  obtain ⟨n,eq⟩ := allocated
  change (observer m c target lock).view (m.cls x) = clear
  rw [eq]
  funext p
  exact decide_eq_false (fun h => different (eq.trans h))

theorem allocatedMarked {m : Variant} {c lock} {x : M} (allocated : ∃ n : FV, m.cls x = m.cls (.fresh n)) :
    ¬ (observer m c (m.cls x) lock).term x = clear := by
  classical
  obtain ⟨n,eq⟩ := allocated
  change ¬ (observer m c (m.cls x) lock).view (m.cls x) = clear
  generalize targetEq : m.cls x = target at *
  rw [eq]
  intro clearAt
  have bad := congrFun clearAt []
  change decide (m.cls (.fresh n) = m.cls (.fresh n)) = false at bad
  rw [decide_eq_true rfl] at bad
  contradiction

theorem independentClear {m : Variant} {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)
    {c target lock} {label : String} (allocation : ex.AllocatedAt label target)
    {i r σ} (fire : Execution.Fired m.theory ex i r σ) {x : Var} (ok : independent label r x = true) :
    (observer m c target lock).value σ (.variable x) = clear := by
  simp only [independent,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at ok
  obtain ⟨⟨sort,has⟩,absent⟩ := ok
  apply freshClear fire x sort
  intro same
  have used : row "Fr" [m.cls (σ x)] ∈ (r.inst m.equations σ).premises :=
    List.mem_map_of_mem (f := Fact.inst m.equations σ) has
  obtain ⟨a,ha,seen⟩ := (fire.allocated_iff valid (cleanFresh m) used label).mp (same ▸ allocation)
  exact bne_iff_ne.mp (List.all_eq_true.mp absent a ha) seen

theorem publicColumn {m : Variant} {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)
    (C : Observer m.equations) (P : ConstructorOccurrence.PacketPolicy) (column : P.columns.lookup "K" = some [0])
    (inv : ∀ {i r σ}, Execution.Fired m.theory ex i r σ → ∀ p ∈ r.premises, P.Safe C.view (p.inst m.equations σ))
    {x : M} {t} (seen : ex.trace.actionOccursAt (row "K" [m.cls x]) t) : C.term x = clear := by
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid seen
  have take {p : Fact TheoryTerm} (mem : p ∈ ep.1.premises) (name : p.name = "K") (args : (p.inst m.equations σ).args = [m.cls x]) :
      C.term x = clear := by
    apply (inv fire p mem).fields (m.cls x)
    change _ ∈ ((P.columns.lookup p.name).getD []).filterMap (fun n => (p.inst m.equations σ).args[n]?)
    rw [name,column,args]
    exact List.mem_singleton_self _
  cases m with
  | cp =>
    let r := (allRules .cp)[40]
    change ep ∈ [(r,r.actions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact take (p := r.premises[0]) (List.getElem_mem ..) rfl (congrArg Fact.args eq)
  | up =>
    let r := (allRules .up)[34]
    change ep ∈ [(r,r.actions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact take (p := r.premises[0]) (List.getElem_mem ..) rfl (congrArg Fact.args eq)

end CorpusLarge.Prose.PrivateIdentifiers
