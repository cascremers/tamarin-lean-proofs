import External.saml_sso.Shared.AssertionChannel

namespace SAML_signed_norelaystate_weakid.Handles
open Tamarin.Semantics GroundExecution Envelope TLS
open AssertionChannel (rules)
variable {tr : Trace FV PV E}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- The authentication label identifies the issuing rule. The accompanying
HTTPS response identifies the handle it allocated in that same step. -/
theorem allocationTime {i ρ} (src : FiringAt T tr i R[22] ρ) {t r σ}
    (fire : FiringAt T tr t r σ)
    (fr : row "Fr" [cls (ρ ⟨"messageHandle",.fresh⟩)] ∈ (r.inst E σ).premises) : i = t := by
  have auth := src.action R[22].actions[0] (List.getElem_mem ..)
  have response := src.action R[22].actions[1] (List.getElem_mem ..)
  apply fire.timeOfObservedActions (by decide +kernel) fr _ auth
  intro g inst labels
  obtain ⟨ep,he,τ,rfl,_⟩ := T.emitter_of_instance inst (labels _ auth)
  change ep ∈ [(R[22],R[22].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have present := labels _ response
  change R[22].actions[1].inst E ρ ∈ [R[22].actions[0].inst E τ,R[22].actions[1].inst E τ] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with wrong | same
  · exact False.elim ((by decide : "Https_Response" ≠ "IdP_Client_Authentication") (congrArg Fact.name wrong))
  · have body := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) same)
    have handle := subEq body [1,0,1,1] (x := ρ ⟨"messageHandle",.fresh⟩) (y := τ ⟨"messageHandle",.fresh⟩) rfl rfl
    rw [handle]
    exact List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[22].premises) (n := 2) (by decide))

theorem resolveDistinct {i ρ t σ} (src : FiringAt T tr i R[22] ρ) (resolve : FiringAt T tr t R[19] σ) :
    cls (σ ⟨"id_artifactresolve",.fresh⟩) ≠ cls (ρ ⟨"messageHandle",.fresh⟩) := by
  intro same
  obtain ⟨ep,he,τ,u,_,before,eq⟩ := resolve.origin R[19].premises[3] (List.getElem_mem ..)
  change ep ∈ [(R[17],R[17].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have issued := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
  change cls (τ ⟨"id",.fresh⟩) = cls (σ ⟨"id_artifactresolve",.fresh⟩) at issued
  have fr : row "Fr" [cls (τ ⟨"id",.fresh⟩)] ∈ (R[17].inst E τ).premises :=
    List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[17].premises) (n := 0) (by decide))
  rw [issued,same] at fr
  have time := allocationTime src before fr
  have observed := src.action R[22].actions[0] (List.getElem_mem ..)
  rw [time] at observed
  have present := before.actionsAt observed
  change R[22].actions[0].inst E ρ ∈ [R[17].actions[0].inst E τ] at present
  exact (by decide : "IdP_Client_Authentication" ≠ "Generate_New_Id") (congrArg Fact.name (List.mem_singleton.mp present))

end SAML_signed_norelaystate_weakid.Handles
