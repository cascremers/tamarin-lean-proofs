import External.saml_sso.Shared.AssertionChannel

namespace SAML_signed_norelaystate_weakid.AssertionChannel
open Tamarin.Semantics GroundExecution Envelope TLS
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {tr : Trace FV PV E}

private theorem extraClear (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {t r σ t₀ ρ tag} (src : FiringAt T tr t₀ R[23] ρ)
    (allocated : ρ ⟨"assertion_secret",.fresh⟩ = .fresh tag)
    (fire : FiringAt T tr t r σ) (member : r ∈ rules) (v : Var)
    (allowed : extra r (GuardedResponse.chosen r (GuardedResponse.actual (guard (cls (ρ ⟨"client_ID_TLS_SP_IdP",.fresh⟩))) σ)) v = true) :
    GuardedResponse.env tag (guard (cls (ρ ⟨"client_ID_TLS_SP_IdP",.fresh⟩))) σ v = Exposure.clear := by
  classical
  have made := src.action R[23].actions[2] (List.getElem_mem ..)
  change tr.actionOccursAt (row "IdP_Assertion_Secret" [cls (ρ ⟨"IdP",.pub⟩),cls (ρ ⟨"SP",.pub⟩),
    cls (ρ ⟨"assertion_secret",.fresh⟩)]) t₀ at made
  rw [allocated] at made
  simp only [extra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at allowed
  rcases allowed with ind | ⟨⟨name,empty⟩,rfl⟩
  · have sort := ind
    simp only [Exposure.independent,Bool.and_eq_true,beq_iff_eq] at sort
    apply GuardedResponse.clear_of_fresh fire v sort.1.1
    exact Exposure.independent_clear fire (by decide +kernel) (k := 2)
      (by change rules.all (·.freshArgument "IdP_Assertion_Secret" 2) = true; decide +kernel) rfl made ind
  · have filtered : r ∈ rules.filter (fun x => x.name == R[23].name) :=
      List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
    change r ∈ [R[23]] at filtered
    obtain rfl := List.mem_singleton.mp filtered
    apply GuardedResponse.clear_of_fresh fire _ rfl
    apply Exposure.clear_of_separate_fresh fire _ rfl tag
    intro same
    have consumed := List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := R[23].premises) (n := 6) (by decide))
    change ⟨"Fr",false,[cls (σ ⟨"assertion_secret",.fresh⟩)]⟩ ∈ (R[23].inst E σ).premises at consumed
    change cls (σ ⟨"assertion_secret",.fresh⟩) = cls (.fresh tag) at same
    rw [same] at consumed
    have time := fire.timeOfFreshAction (by decide +kernel) consumed 2
      (by change rules.all (·.freshArgument "IdP_Assertion_Secret" 2) = true; decide +kernel) rfl made
    have now := fire.action R[23].actions[3] (List.getElem_mem ..)
    have orig := src.action R[23].actions[3] (List.getElem_mem ..)
    rw [time] at orig
    have eq := Theory.sameTimeAction valid "Https_Response" (by decide +kernel) rfl rfl now orig
    have msg := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
    have session := TLS.subEq msg [0] (x := σ ⟨"client_ID_TLS_SP_IdP",.fresh⟩)
      (y := ρ ⟨"client_ID_TLS_SP_IdP",.fresh⟩) rfl rfl
    let policy := GuardedResponse.actual (guard (cls (ρ ⟨"client_ID_TLS_SP_IdP",.fresh⟩))) σ
    have selected : policy R[23].conclusions[0].args[0] = true := by
      change decide (cls (σ ⟨"client_ID_TLS_SP_IdP",.fresh⟩) = cls (ρ ⟨"client_ID_TLS_SP_IdP",.fresh⟩)) && true = true
      simp [session]
    have mem : R[23].conclusions[0].args[0] ∈ GuardedResponse.chosen R[23] policy :=
      List.mem_filter.mpr ⟨by decide +kernel,selected⟩
    rw [show GuardedResponse.chosen R[23] policy = [] from empty] at mem
    contradiction

theorem secretOnSession (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {i ρ} (src : FiringAt T tr i R[23] ρ)
    {c s} (honest : ¬ Comp (tr := tr) c)
    (start : Start (tr := tr) c s (cls (ρ ⟨"client_ID_TLS_SP_IdP",.fresh⟩))) {u} :
    ¬ tr.actionOccursAt (row "K" [cls (ρ ⟨"assertion_secret",.fresh⟩)]) u := by
  intro known
  obtain ⟨tag,hTag⟩ := src.sorted ⟨"assertion_secret",.fresh⟩
  change ρ ⟨"assertion_secret",.fresh⟩ = .fresh tag at hTag
  let g := guard (cls (ρ ⟨"client_ID_TLS_SP_IdP",.fresh⟩))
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

end SAML_signed_norelaystate_weakid.AssertionChannel
