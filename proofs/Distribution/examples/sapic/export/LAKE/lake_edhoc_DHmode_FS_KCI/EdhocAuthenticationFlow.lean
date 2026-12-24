import Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.EdhocAuthenticationMacs

namespace edhoc.Authentication
open Tamarin.Semantics
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

/-- A control step carries a variable when the same slot of its producer and
consumer facts contains that variable. -/
def carries (p q : Fact TheoryTerm) (v : Var) := (List.range p.args.length).any fun i =>
  p.args[i]? == some (.var v) && q.args[i]? == some (.var v)

theorem carriesValue {p q : Fact TheoryTerm} {τ σ : GS} (same : p.inst E τ = q.inst E σ) {v : Var}
    (h : carries p q v = true) : Q (τ v) = Q (σ v) := by
  obtain ⟨i,_,hit⟩ := List.any_eq_true.mp h
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp hit
  have eq := congrArg (fun (f : GFact FV PV E) => f.args[i]?) same
  simpa only [Fact.inst,List.getElem?_map,beq_iff_eq.mp l,beq_iff_eq.mp r,Option.map_some,Option.some.injEq,Term.inst_var] using eq

theorem carriesTerm {p q : Fact TheoryTerm} {τ σ : GS} (same : p.inst E τ = q.inst E σ) (t : TheoryTerm)
    (h : t.vars.all (carries p q) = true) : Q (t.inst τ) = Q (t.inst σ) := by
  induction t using Term.ind' with
  | hvar v => exact carriesValue same (List.all_eq_true.mp h _ (by simp [Term.vars_var]))
  | hconst => rfl
  | happ f args ih =>
    simp only [Term.inst_app,Msg.cls_app,List.map_map]
    apply congrArg (MsgE.applySym f)
    apply List.map_congr_left
    exact fun a ha => ih a ha (List.all_eq_true.mpr (fun x hx => List.all_eq_true.mp h x (by
      simp only [Term.vars_app,List.mem_flatMap]; exact ⟨a,ha,hx⟩)))

theorem previous {ex i σ} (start stop : Nat) (valid : Valid ex) (fire : Fire ex i (ruleAt stop) σ)
    (first : arg0 stop ∈ (ruleAt stop).premises) (unique : deep.producers (arg0 stop).name = [(ruleAt start,conc0 start)]) :
    ∃ j τ, j < i ∧ Fire ex j (ruleAt start) τ ∧ (conc0 start).inst E τ = (arg0 stop).inst E σ := by
  obtain ⟨ep,found,τ,j,lt,made,same⟩ := fire.origin valid (arg0 stop) first
  rw [unique] at found
  obtain rfl := List.mem_singleton.mp found
  exact ⟨j,τ,lt,made,same⟩

abbrev PriorDerived (ex : Exe) (i : Nat) (p k : C) := ∃ j, j < i ∧ ex.trace.actionOccursAt (row "DerivedR" [p,k]) (tick j)
abbrev PriorInitiator (ex : Exe) (i : Nat) (p r k : C) := ∃ j, j < i ∧ ∃ x : M, x.Built deep.sig ∧
  ex.trace.actionOccursAt (row "AcceptI" [p,r,Q x,k]) (tick j)

theorem signedSessionKey {resp : Bool} {τ σ : GS} (eq : Q ((signedData resp).inst τ) = Q ((wanted resp).inst σ)) :
    ground (if resp then 74 else 34) (if resp then 1 else 3) τ = ground (if resp then 34 else 84) 2 σ := by
  cases resp <;> exact (expandParts (encParts (pairParts (pairParts (pairParts eq).2).2).2).2).1

theorem derived {ex j τ} (valid : Valid ex) (fire : Fire ex j (ruleAt 75) τ) :
    PriorDerived ex j (ground 74 0 τ) (ground 74 1 τ) := by
  obtain ⟨u,ρ,lt,made,same⟩ := previous 74 75 valid fire (.head _) rfl
  have a : ground 74 0 ρ = ground 74 0 τ := carriesTerm same (eventArg 74 0) (by decide +kernel)
  have b : ground 74 1 ρ = ground 74 1 τ := carriesTerm same (eventArg 74 1) (by decide +kernel)
  refine ⟨u,lt,?_⟩
  rw [← a,← b]
  exact (made.firingAt valid).action (act0 74) (.head _)

theorem initiator {ex j τ} (valid : Valid ex) (fire : Fire ex j (ruleAt 35) τ) :
    PriorInitiator ex j (ground 34 0 τ) (ground 34 1 τ) (ground 34 3 τ) := by
  obtain ⟨u,ρ,lt,made,same⟩ := previous 34 35 valid fire (.head _) rfl
  have a : ground 34 0 ρ = ground 34 0 τ := carriesTerm same (eventArg 34 0) (by decide +kernel)
  have b : ground 34 1 ρ = ground 34 1 τ := carriesTerm same (eventArg 34 1) (by decide +kernel)
  have k : ground 34 3 ρ = ground 34 3 τ := carriesTerm same (eventArg 34 3) (by decide +kernel)
  refine ⟨u,lt,(eventArg 34 2).inst ρ,deep.built_term (by intro h; contradiction) made.sorted _ (by decide +kernel),?_⟩
  rw [← a,← b,← k]
  exact (made.firingAt valid).action (act0 34) (.head _)

end
end edhoc.Authentication
