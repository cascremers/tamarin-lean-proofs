import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.RegisteredResourceChannel

namespace SAML_signed_norelaystate_weakid.RegisteredResource
open Tamarin.Semantics GroundExecution Envelope TLS Identity
open AssertionChannel (rules)
variable {tr : Trace FV PV E}
set_option maxHeartbeats 1500000

theorem fields (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {i ρ}
    (src : FiringAt T tr i R[8] ρ) {t σ} (fire : FiringAt T tr t R[20] σ)
    (same : cls (σ ⟨"res",.fresh⟩) = cls (ρ ⟨"res",.fresh⟩)) :
    cls (σ ⟨"SP",.pub⟩) = cls (ρ ⟨"SP",.pub⟩) ∧ cls (σ ⟨"clientID",.fresh⟩) = cls (ρ ⟨"clientID",.fresh⟩) := by
  obtain ⟨ep,he,τ,u,_,before,eq⟩ := fire.origin R[20].premises[2] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[0]),(R[9],R[9].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  all_goals
    have parts := congrArg (fun f : GFact FV PV E => f.args) eq
    change [cls (τ ⟨"SP",.pub⟩),cls (τ ⟨"clientID",.fresh⟩),cls (τ ⟨"url",.pub⟩),cls (τ ⟨"res",.fresh⟩)] =
      [cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"clientID",.fresh⟩),cls (σ ⟨"url",.pub⟩),cls (σ ⟨"res",.fresh⟩)] at parts
    simp only [List.cons.injEq,and_true] at parts
    have made := src.action R[8].actions[0] (List.getElem_mem ..)
    have time : i = u := by
      apply before.timeOfFreshAction (by decide +kernel) (x := cls (ρ ⟨"res",.fresh⟩)) _ 3
        (by change rules.all (·.freshArgument "Register_Resource_at_SP" 3) = true; decide +kernel) rfl made
      rw [← same,← parts.2.2.2]
      exact List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (n := 3) (by decide))
    rw [time] at made
  · have eq := Theory.sameTimeAction valid "Register_Resource_at_SP" (by decide +kernel) rfl rfl
      (before.action R[8].actions[0] (List.getElem_mem ..)) made
    have sp := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) eq)
    have id := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) eq)
    exact ⟨parts.1.symm.trans sp,parts.2.1.symm.trans id⟩
  · have mem := before.actionsAt made
    change R[8].actions[0].inst E ρ ∈ [R[9].actions[0].inst E τ] at mem
    exact False.elim ((by decide : "Register_Resource_at_SP" ≠ "Adversary_Register_Resource_at_SP")
      (congrArg Fact.name (List.mem_singleton.mp mem)))

def CorruptRegistrar (tr : Trace FV PV E) (sp : Q) :=
  ∃ idp : Value T.sig, Comp (tr := tr) (cls idp.term) ∧ ClientRegistration.Registered tr sp (cls idp.term)

theorem honestClient (adm : SamlClientSP.commonTheory.IsAdmissibleTrace tr) {i ρ} (src : FiringAt T tr i R[8] ρ) :
    ¬ Comp (tr := tr) (cls (ρ ⟨"C",.pub⟩)) := by
  obtain ⟨ep,he,τ,t,_,before,eq⟩ := src.origin R[8].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[4],R[4].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have name := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
  change cls (τ ⟨"C",.pub⟩) = cls (ρ ⟨"C",.pub⟩) at name
  have honest := before.action R[4].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "Initialize_Client" [cls (τ ⟨"C",.pub⟩)]) t at honest
  rw [name] at honest
  rintro ⟨u,bad⟩
  let names : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨names.subst,fun _ => 0⟩
  exact SAML_signed_norelaystate_weakid_ClientSP.helper_Either_Honest_or_Compromised_Client.proof tr adm θ names.sorted (ρ ⟨"C",.pub⟩)
    (T.built_term (by intro h; contradiction) src.sorted (.var ⟨"C",.pub⟩) (by decide +kernel)) u t ⟨bad,honest⟩

theorem delivery (adm : SamlClientSP.commonTheory.IsAdmissibleTrace tr) {i ρ} (src : FiringAt T tr i R[8] ρ)
    (registrars : ¬ CorruptRegistrar tr (cls (ρ ⟨"SP",.pub⟩))) {t σ} (fire : FiringAt T tr t R[20] σ)
    (same : cls (σ ⟨"res",.fresh⟩) = cls (ρ ⟨"res",.fresh⟩)) :
    ∃ sp, Start (tr := tr) (cls (ρ ⟨"C",.pub⟩)) sp (cls (σ ⟨"client_ID_TLS_C_SP",.fresh⟩)) := by
  obtain ⟨sp,id⟩ := fields adm.1 src fire same
  have owner := assigned src R[8].premises[2] (List.getElem_mem ..) rfl rfl
  change Assigned tr (cls (ρ ⟨"C",.pub⟩)) (cls (ρ ⟨"clientID",.fresh⟩)) at owner
  rw [← id] at owner
  have honest : ¬ Comp (tr := tr) (cls (σ ⟨"IdP",.pub⟩)) := by
    intro corrupt
    have reg := (ServiceProviderSession.session adm fire).1
    rw [sp] at reg
    exact registrars ⟨⟨σ ⟨"IdP",.pub⟩,T.built_term (by intro h; contradiction) fire.sorted (.var ⟨"IdP",.pub⟩) (by decide +kernel)⟩,corrupt,reg⟩
  obtain ⟨τ,_,before,name,_,_,_,tls,_⟩ := ServiceResource.redirectOnClientSP adm fire owner (honestClient adm src) honest
  have start := client before R[27].premises[2] (List.getElem_mem ..) rfl rfl
  change Start (tr := tr) (cls (τ ⟨"C",.pub⟩)) (cls (τ ⟨"SP",.pub⟩)) (cls (τ ⟨"tls_session_id_C_SP",.fresh⟩)) at start
  rw [name,tls] at start
  exact ⟨_,start⟩

end SAML_signed_norelaystate_weakid.RegisteredResource
