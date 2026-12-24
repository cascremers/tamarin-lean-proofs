import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.ResourceChannel

namespace SAML_signed_norelaystate_weakid.ResourceChannel
open Tamarin.Semantics GroundExecution Envelope TLS
open AssertionChannel (rules cols)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {tr : Trace FV PV E}

private theorem consumesTimestamp {ρ : GSubst FV PV} {g : GroundRuleInstance FV PV E}
    (inst : IsGroundInstance T.sig rules g) (act : R[20].actions[0].inst E ρ ∈ g.actions) :
    row "Fr" [cls (ρ ⟨"ts_res",.fresh⟩)] ∈ g.premises := by
  obtain ⟨ep,he,τ,rfl,same⟩ := T.emitter_of_instance inst act
  change ep ∈ [(R[20],R[20].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have data := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) same)
  have timestamp := subEq data [1,1] (x := τ ⟨"ts_res",.fresh⟩) (y := ρ ⟨"ts_res",.fresh⟩) rfl rfl
  rw [← timestamp]
  exact List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[20].premises) (n := 3) (by decide))

private theorem extraClear (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {t r σ t₀ ρ tag} (src : FiringAt T tr t₀ R[20] ρ)
    (allocated : ρ ⟨"ts_res",.fresh⟩ = .fresh tag)
    (fire : FiringAt T tr t r σ) (member : r ∈ rules) (v : Var)
    (allowed : extra r (GuardedResponse.chosen r (GuardedResponse.actual (guard (cls (ρ ⟨"client_ID_TLS_C_SP",.fresh⟩))) σ)) v = true) :
    GuardedResponse.env tag (guard (cls (ρ ⟨"client_ID_TLS_C_SP",.fresh⟩))) σ v = Exposure.clear := by
  classical
  have made := src.action R[20].actions[0] (List.getElem_mem ..)
  have consumes : ∀ {g}, IsGroundInstance T.sig rules g → R[20].actions[0].inst E ρ ∈ g.actions →
      row "Fr" [cls (.fresh tag)] ∈ g.premises := fun inst act => allocated ▸ consumesTimestamp inst act
  simp only [extra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at allowed
  rcases allowed with ind | ⟨⟨name,empty⟩,rfl⟩
  · have sort := ind
    simp only [Exposure.independent,Bool.and_eq_true,beq_iff_eq] at sort
    apply GuardedResponse.clear_of_fresh fire v sort.1.1
    exact Exposure.independent_clear_of_consumption fire (by decide +kernel) consumes made ind
  · have filtered : r ∈ rules.filter (fun x => x.name == R[20].name) :=
      List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
    change r ∈ [R[20]] at filtered
    obtain rfl := List.mem_singleton.mp filtered
    apply GuardedResponse.clear_of_fresh fire _ rfl
    apply Exposure.clear_of_separate_fresh fire _ rfl tag
    intro same
    have consumed := List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := R[20].premises) (n := 3) (by decide))
    change ⟨"Fr",false,[cls (σ ⟨"ts_res",.fresh⟩)]⟩ ∈ (R[20].inst E σ).premises at consumed
    change cls (σ ⟨"ts_res",.fresh⟩) = cls (.fresh tag) at same
    rw [same] at consumed
    have time := fire.timeOfObservedConsumption (by decide +kernel) consumed consumes made
    have now := fire.action R[20].actions[4] (List.getElem_mem ..)
    have orig := src.action R[20].actions[4] (List.getElem_mem ..)
    rw [time] at orig
    have eq := Theory.sameTimeAction valid "Https_Response" (by decide +kernel) rfl rfl now orig
    have msg := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
    have session := TLS.subEq msg [0] (x := σ ⟨"client_ID_TLS_C_SP",.fresh⟩)
      (y := ρ ⟨"client_ID_TLS_C_SP",.fresh⟩) rfl rfl
    let policy := GuardedResponse.actual (guard (cls (ρ ⟨"client_ID_TLS_C_SP",.fresh⟩))) σ
    have selected : policy R[20].conclusions[0].args[0] = true := by
      obtain ⟨n,value⟩ := fire.sorted ⟨"res",.fresh⟩
      change σ ⟨"res",.fresh⟩ = .fresh n at value
      change decide (cls (σ ⟨"client_ID_TLS_C_SP",.fresh⟩) = cls (ρ ⟨"client_ID_TLS_C_SP",.fresh⟩)) &&
        resource (.app "pair" [signingAlgebra.eval (σ ⟨"res",.fresh⟩),_]) = true
      rw [value]
      change decide (cls (σ ⟨"client_ID_TLS_C_SP",.fresh⟩) = cls (ρ ⟨"client_ID_TLS_C_SP",.fresh⟩)) && true = true
      simp [session]
    have mem : R[20].conclusions[0].args[0] ∈ GuardedResponse.chosen R[20] policy :=
      List.mem_filter.mpr ⟨by decide +kernel,selected⟩
    have included := List.contains_iff_mem.mpr mem
    change (!((GuardedResponse.chosen R[20] policy).contains R[20].conclusions[0].args[0])) = true at empty
    rw [included] at empty
    contradiction

theorem secretOnSession (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {i ρ} (src : FiringAt T tr i R[20] ρ)
    {c s} (honest : ¬ Comp (tr := tr) c)
    (start : Start (tr := tr) c s (cls (ρ ⟨"client_ID_TLS_C_SP",.fresh⟩))) {u} :
    ¬ tr.actionOccursAt (row "K" [cls (ρ ⟨"ts_res",.fresh⟩)]) u := by
  intro known
  obtain ⟨tag,hTag⟩ := src.sorted ⟨"ts_res",.fresh⟩
  change ρ ⟨"ts_res",.fresh⟩ = .fresh tag at hTag
  let g := guard (cls (ρ ⟨"client_ID_TLS_C_SP",.fresh⟩))
  have ok := GuardedResponse.respects tag g (by decide +kernel)
  obtain ⟨ex,run,rfl⟩ := valid
  have good := Execution.valid_action_invariant run (GuardedResponse.Safe tag g ok cols) (by
    intro k r σ fired member pre p hp
    have here := fired.firingAt run
    exact GuardedResponse.preserves ok cols extra here (permissible ⟨ex,run,rfl⟩ honest start here member)
      (extraClear ⟨ex,run,rfl⟩ src hTag here member) pre p hp) known
  have bit := congrFun (good _ (List.mem_singleton_self _)) []
  rw [hTag] at bit
  change decide (tag = tag) = false at bit
  simp at bit

end SAML_signed_norelaystate_weakid.ResourceChannel
