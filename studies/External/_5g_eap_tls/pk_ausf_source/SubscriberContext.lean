import External._5g_eap_tls.pk_ausf_source.Registration
import TamarinDyLean.ProtocolProofs.ExecutionInvariant
import TamarinDyLean.ProtocolProofs.Coaction
import TamarinDyLean.ProtocolProofs.SealedMessages

namespace «5G_EAP_TLS».Subscriber
open Tamarin.Semantics SealedMessages «5G_EAP_TLS».Channel

abbrev T := sourceTheory
abbrev rules := T.protocolAndDeductionRules ++ [freshRule]
abbrev Exe := Execution FV PV E
abbrev R := T.rules
abbrev row (s : String) (xs : List Q) : GFact FV PV E := ⟨s,false,xs⟩

/-- Fix one registered subscriber and one execution in which that subscriber
was never revealed. UDM keys can be recognized by their allocating step. -/
structure Context (ex : Exe) where
  valid : ex.Valid T.sig T.protocolAndDeductionRules
  target : M
  registered : «5G_EAP_TLS».Registration.Registered ex.trace target
  hidden : ∀ t, ¬ ex.trace.actionOccursAt (row "Reveal" [cls (pair (lit "UE") target)]) t

namespace Context
variable {ex : Exe} (C : Context ex)

noncomputable def classify (n : FV) : View := by
  classical
  exact if cls (.fresh n) = cls C.target then .secret
    else if ex.AllocatedAt "UDM_ID" (cls (.fresh n)) then .key else .ordinary

theorem equationsOK : (model C.classify).Respects E :=
  respects (by decide +kernel) C.classify

noncomputable abbrev view (x : Q) : View := (model C.classify).onClass C.equationsOK x
noncomputable abbrev term (m : M) : View := (model C.classify).eval m

theorem clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by decide +kernel
theorem alloc : rules.all (·.freshArgument "UE_Init" 1) = true := by decide +kernel

theorem targetSecret : C.view (cls C.target) = .secret := by
  obtain ⟨id,u,seen⟩ := C.registered
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action ⟨ex,C.valid,rfl⟩ seen
  change ep ∈ [(R[4],R[4].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have xs := congrArg (fun f : GFact FV PV E => f.args) eq
  have same := (List.cons.inj (List.cons.inj xs).2).1
  change cls (σ ⟨"supi",.fresh⟩) = cls C.target at same
  obtain ⟨n,value⟩ := fire.sorted ⟨"supi",.fresh⟩
  rw [value] at same
  rw [← same]
  change C.classify n = _
  simp [classify,same]

theorem separate {i r σ} (fire : Execution.Fired T ex i r σ) {x : Q}
    (prem : ⟨"Fr",false,[x]⟩ ∈ (r.inst E σ).premises)
    (other : r.actions.all (·.name != "UE_Init") = true) : x ≠ cls C.target := by
  rintro rfl
  obtain ⟨id,u,seen⟩ := C.registered
  have f := fire.firingAt C.valid
  have tm := f.timeOfFreshAction clean prem 1 alloc rfl seen
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp (f.actionsAt (tm ▸ seen))
  exact bne_iff_ne.mp (List.all_eq_true.mp other p hp) (congrArg Fact.name eq)

theorem publicVar {i r σ} (fire : Execution.Fired T ex i r σ) (v : Var) (pub : v.sort = .pub) :
    (C.term (σ v)).Public := by
  have dom := fire.sorted v
  rw [pub] at dom
  obtain ⟨n,h⟩ := dom
  rw [h]
  trivial

theorem freshPublicOfNe {i r σ} (fire : Execution.Fired T ex i r σ) (v : Var) (sort : v.sort = .fresh)
    (prem : ⟨"Fr",false,[cls (σ v)]⟩ ∈ (r.inst E σ).premises)
    (other : r.actions.all (·.name != "UDM_ID") = true) (different : cls (σ v) ≠ cls C.target) :
    (C.term (σ v)).Public := by
  have dom := fire.sorted v
  rw [sort] at dom
  obtain ⟨n,h⟩ := dom
  have unused : ¬ex.AllocatedAt "UDM_ID" (cls (σ v)) := by
    intro used
    obtain ⟨a,ha,eq⟩ := (fire.allocated_iff C.valid clean prem _).mp used
    exact bne_iff_ne.mp (List.all_eq_true.mp other a ha) eq
  rw [h] at different unused ⊢
  change (C.classify n).Public
  simp [classify,different,unused,View.Public]

theorem freshPublic {i r σ} (fire : Execution.Fired T ex i r σ) (v : Var) (sort : v.sort = .fresh)
    (prem : ⟨"Fr",false,[cls (σ v)]⟩ ∈ (r.inst E σ).premises)
    (network : r.actions.all (·.name != "UDM_ID") = true)
    (subscriber : r.actions.all (·.name != "UE_Init") = true) : (C.term (σ v)).Public :=
  C.freshPublicOfNe fire v sort prem network (C.separate fire prem subscriber)

theorem udmKey {i σ} (fire : Execution.Fired T ex i R[8] σ) :
    C.term (σ ⟨"sk_UDM",.fresh⟩) = .key := by
  let v : Var := ⟨"sk_UDM",.fresh⟩
  have prem : ⟨"Fr",false,[cls (σ v)]⟩ ∈ (R[8].inst E σ).premises :=
    List.getElem_mem (l := (R[8].inst E σ).premises) (n := 0) (by change 0 < 1; decide)
  have ne := C.separate fire prem (by decide +kernel)
  have used := (fire.allocated_iff C.valid clean prem "UDM_ID").mpr ⟨R[8].actions[0],List.getElem_mem ..,rfl⟩
  obtain ⟨n,h⟩ := fire.sorted v
  change σ v = .fresh n at h
  change C.term (σ v) = _
  rw [h] at used ne ⊢
  change C.classify n = _
  simp [classify,ne,used]

theorem handsetKey {i σ} (fire : Execution.Fired T ex i R[4] σ) :
    (C.term (σ ⟨"sk_UE",.fresh⟩)).Public := by
  let v : Var := ⟨"sk_UE",.fresh⟩
  have prem : ⟨"Fr",false,[cls (σ v)]⟩ ∈ (R[4].inst E σ).premises :=
    List.getElem_mem (l := (R[4].inst E σ).premises) (n := 1) (by change 1 < 3; decide)
  apply C.freshPublicOfNe fire v rfl prem (by decide +kernel)
  intro same
  obtain ⟨id,u,seen⟩ := C.registered
  have f := fire.firingAt C.valid
  have tm := f.timeOfFreshAction clean prem (f := row "UE_Init" [cls id,cls C.target]) 1 alloc (congrArg some same.symm) seen
  have eq := f.identify_action "UE_Init" rfl R[4].actions[0] rfl (tm ▸ seen)
  have xs := congrArg (fun a : GFact FV PV E => a.args) eq
  have pin := (List.cons.inj (List.cons.inj xs).2).1
  exact f.distinctFreshPremises clean (.cons_cons _ (.cons_cons _ (List.nil_sublist _))) (pin.trans same.symm)

theorem registeredField {i σ} (fire : Execution.Fired T ex i R[4] σ) :
    (C.term (σ ⟨"supi",.fresh⟩)).Public ∨ cls (σ ⟨"supi",.fresh⟩) = cls C.target := by
  by_cases same : cls (σ ⟨"supi",.fresh⟩) = cls C.target
  · exact Or.inr same
  · exact Or.inl (C.freshPublicOfNe fire _ rfl (List.getElem_mem (l := (R[4].inst E σ).premises)
      (n := 0) (by change 0 < 3; decide)) (by decide +kernel) same)

theorem revealedField {i σ} (fire : Execution.Fired T ex i R[2] σ)
    (field : (C.term (σ ⟨"supi",.msg⟩)).Public ∨ cls (σ ⟨"supi",.msg⟩) = cls C.target) :
    (C.term (σ ⟨"supi",.msg⟩)).Public := by
  rcases field with good | same
  · exact good
  · have act := (fire.firingAt C.valid).action R[2].actions[0] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "Reveal" [cls (pair (lit "UE") (σ ⟨"supi",.msg⟩))]) _ at act
    have eq : cls (pair (lit "UE") (σ ⟨"supi",.msg⟩)) = cls (pair (lit "UE") C.target) := pairClassCong rfl same
    rw [eq] at act
    exact (C.hidden _ act).elim

end Context
end «5G_EAP_TLS».Subscriber
