import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.HandleChannel

namespace SAML_signed_norelaystate_weakid.Handles
open Tamarin.Semantics GroundExecution Envelope TLS Identity
open AssertionChannel (rules)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {tr : Trace FV PV E}

private theorem selectedResponse (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {i ρ} (src : FiringAt T tr i R[22] ρ) {t σ} (fire : FiringAt T tr t R[22] σ)
    (same : handle σ = handle ρ) :
    GuardedEnvelope.actual true (guard ρ) σ R[22].conclusions[1].args[0] = true := by
  have fr : row "Fr" [handle σ] ∈ (R[22].inst E σ).premises :=
    List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := R[22].premises) (n := 2) (by decide))
  rw [same] at fr
  have time := allocationTime src fire fr
  have witness := src.action R[22].actions[1] (List.getElem_mem ..)
  rw [time] at witness
  have eq := Theory.sameTimeAction valid "Https_Response" (by decide +kernel) rfl rfl
    (fire.action R[22].actions[1] (List.getElem_mem ..)) witness
  have msg := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
  have tls : session σ = session ρ := subEq msg [0] rfl rfl
  have idp : issuer σ = issuer ρ := subEq msg [1,0,1,0] rfl rfl
  change guard ρ (session σ) (contents R[22].conclusions[1].args[0] σ) = true
  apply (artifact (idp := σ ⟨"IdP",.pub⟩) rfl).mpr
  simpa only [session,isSession fire "client_ID_TLS_C_IdP",ite_true] using And.intro idp tls

private theorem eligible (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {i ρ tag}
    (src : FiringAt T tr i R[22] ρ) (allocated : ρ ⟨"messageHandle",.fresh⟩ = .fresh tag)
    {t r σ} (fire : FiringAt T tr t r σ) (member : r ∈ rules) (v : Var)
    (allowed : extra r (GuardedEnvelope.chosen true r (GuardedEnvelope.actual true (guard ρ) σ)) v = true) :
    GuardedEnvelope.env true tag (guard ρ) σ v = Exposure.clear := by
  classical
  let policy := GuardedEnvelope.actual true (guard ρ) σ
  simp only [extra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at allowed
  rcases allowed with (ind | ⟨⟨name,visible⟩,rfl⟩) | ⟨⟨name,hidden⟩,rfl⟩
  · have sort := ind
    simp only [Exposure.independent,Bool.and_eq_true,beq_iff_eq] at sort
    apply GuardedEnvelope.clear_of_fresh true fire v sort.1.1
    have made := src.action R[22].actions[0] (List.getElem_mem ..)
    apply Exposure.independent_clear_at fire _ made ind
    intro fr
    rw [← allocated] at fr
    exact allocationTime src fire fr
  · have mem : r ∈ rules.filter (fun x => x.name == R[22].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
    change r ∈ [R[22]] at mem
    obtain rfl := List.mem_singleton.mp mem
    apply GuardedEnvelope.clear_of_fresh true fire _ rfl
    apply Exposure.clear_of_separate_fresh fire _ rfl tag
    intro eq
    change handle σ = cls (.fresh tag) at eq
    rw [← allocated] at eq
    have noted : R[22].conclusions[1].args[0] ∈ GuardedEnvelope.chosen true R[22] policy :=
      List.mem_filter.mpr ⟨by decide +kernel,selectedResponse valid src fire eq⟩
    change (!((GuardedEnvelope.chosen true R[22] policy).contains R[22].conclusions[1].args[0])) = true at visible
    rw [List.contains_iff_mem.mpr noted] at visible
    contradiction
  · have mem : r ∈ rules.filter (fun x => x.name == R[23].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
    change r ∈ [R[23]] at mem
    obtain rfl := List.mem_singleton.mp mem
    have included := List.contains_iff_mem.mp hidden
    have hit := (List.mem_filter.mp included).2
    change guard ρ (cls (σ ⟨"IdP",.pub⟩)) (contents R[23].premises[5].args[0] σ) = true at hit
    have sep := ((resolution (rid := σ ⟨"id_artifactresolve",.fresh⟩) rfl (isPublic fire _)).mp hit).2
    change cls (σ ⟨"id_artifactresolve",.fresh⟩) ≠ cls (ρ ⟨"messageHandle",.fresh⟩) at sep
    rw [allocated] at sep
    exact GuardedEnvelope.clear_of_fresh true fire _ rfl (Exposure.clear_of_separate_fresh fire _ rfl tag sep)

theorem privateInput (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {i ρ} (src : FiringAt T tr i R[22] ρ)
    {agent} (owner : Assigned tr agent (cls (ρ ⟨"clientID",.fresh⟩))) (clientHonest : ¬ Comp (tr := tr) agent)
    (spHonest : ¬ Comp (tr := tr) (service ρ)) (idpHonest : ¬ Comp (tr := tr) (issuer ρ))
    {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    {tag} (allocated : ρ ⟨"messageHandle",.fresh⟩ = .fresh tag) :
    GuardedEnvelope.Safe true tag (guard ρ) (GuardedEnvelope.respects true _ _ (by decide +kernel)) cols
      (p.inst E σ) := by
  obtain ⟨τ,u,sender,clientEq,sp,_,tls⟩ := Credentials.sender valid src owner clientHonest idpHonest
  exact GuardedEnvelope.safePremise true _ cols extra
    (fun f m => permissible valid src sender (clientEq ▸ clientHonest) sp spHonest tls idpHonest f m)
    (fun f m => eligible valid src allocated f m) fire p hp

end SAML_signed_norelaystate_weakid.Handles
