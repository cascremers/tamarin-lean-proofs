import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.ResourceRegistration

namespace SAML_signed_norelaystate_weakid.RegisteredResource
open Tamarin.Semantics GroundExecution Envelope TLS Identity
open AssertionChannel (rules)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {tr : Trace FV PV E}

private theorem eligible (adm : SamlClientSP.commonTheory.IsAdmissibleTrace tr) {i ρ tag} (src : FiringAt T tr i R[8] ρ)
    (registrars : ¬ CorruptRegistrar tr (cls (ρ ⟨"SP",.pub⟩))) (allocated : ρ ⟨"res",.fresh⟩ = .fresh tag)
    {t r σ} (fire : FiringAt T tr t r σ) (member : r ∈ rules) (v : Var)
    (allowed : extra r (GuardedResponse.chosen r (GuardedResponse.actual (guard tr (cls (ρ ⟨"C",.pub⟩))) σ)) v = true) :
    GuardedResponse.env tag (guard tr (cls (ρ ⟨"C",.pub⟩))) σ v = Exposure.clear := by
  classical
  have made := src.action R[8].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "Register_Resource_at_SP" [cls (ρ ⟨"C",.pub⟩),cls (ρ ⟨"SP",.pub⟩),
    cls (ρ ⟨"clientID",.fresh⟩),cls (ρ ⟨"res",.fresh⟩),cls (ρ ⟨"url",.pub⟩)]) i at made
  rw [allocated] at made
  simp only [extra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at allowed
  rcases allowed with ind | ⟨⟨name,visible⟩,rfl⟩
  · have sort := ind
    simp only [Exposure.independent,Bool.and_eq_true,beq_iff_eq] at sort
    apply GuardedResponse.clear_of_fresh fire v sort.1.1
    exact Exposure.independent_clear fire (by decide +kernel) (k := 3)
      (by change rules.all (·.freshArgument "Register_Resource_at_SP" 3) = true; decide +kernel) rfl made ind
  · have mem : r ∈ rules.filter (fun x => x.name == R[20].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
    change r ∈ [R[20]] at mem
    obtain rfl := List.mem_singleton.mp mem
    apply GuardedResponse.clear_of_fresh fire _ rfl
    apply Exposure.clear_of_separate_fresh fire _ rfl tag
    intro same
    change cls (σ ⟨"res",.fresh⟩) = cls (.fresh tag) at same
    rw [← allocated] at same
    have target := delivery adm src registrars fire same
    let policy := GuardedResponse.actual (guard tr (cls (ρ ⟨"C",.pub⟩))) σ
    have selected : policy R[20].conclusions[0].args[0] = true := by
      obtain ⟨n,value⟩ := fire.sorted ⟨"res",.fresh⟩
      change σ ⟨"res",.fresh⟩ = .fresh n at value
      change decide (∃ sp, Start (tr := tr) (cls (ρ ⟨"C",.pub⟩)) sp (cls (σ ⟨"client_ID_TLS_C_SP",.fresh⟩))) &&
        ResourceChannel.resource (.app "pair" [signingAlgebra.eval (σ ⟨"res",.fresh⟩),_]) = true
      rw [value]
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true target,rfl⟩
    have noted : R[20].conclusions[0].args[0] ∈ GuardedResponse.chosen R[20] policy :=
      List.mem_filter.mpr ⟨by decide +kernel,selected⟩
    change (!((GuardedResponse.chosen R[20] policy).contains R[20].conclusions[0].args[0])) = true at visible
    rw [List.contains_iff_mem.mpr noted] at visible
    contradiction

theorem secret (adm : SamlClientSP.commonTheory.IsAdmissibleTrace tr) {i ρ} (src : FiringAt T tr i R[8] ρ)
    (registrars : ¬ CorruptRegistrar tr (cls (ρ ⟨"SP",.pub⟩))) {u} :
    ¬ tr.actionOccursAt (row "K" [cls (ρ ⟨"res",.fresh⟩)]) u := by
  intro known
  obtain ⟨tag,fresh⟩ := src.sorted ⟨"res",.fresh⟩
  change ρ ⟨"res",.fresh⟩ = .fresh tag at fresh
  let g := guard tr (cls (ρ ⟨"C",.pub⟩))
  have ok := GuardedResponse.respects tag g (by decide +kernel)
  obtain ⟨ex,run,eq⟩ := adm.1
  subst tr
  have good := Execution.valid_action_invariant (T := T) run (GuardedResponse.Safe tag g ok cols) (by
    intro k r σ fired member pre p hp
    have here := fired.firingAt run
    exact GuardedResponse.preserves ok cols extra here (permissible adm.1 (honestClient adm src) here member)
      (eligible adm src registrars fresh here member) pre p hp) known
  have bit := congrFun (good _ (List.mem_singleton_self _)) []
  rw [fresh] at bit
  change decide (tag = tag) = false at bit
  simp at bit

end SAML_signed_norelaystate_weakid.RegisteredResource
