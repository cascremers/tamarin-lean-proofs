import External.saml_sso.Shared.Resource
import TamarinDyLean.ProtocolProofs.FiringFresh

namespace SAML_signed_norelaystate_weakid.ClientFinishUniqueness
open Tamarin.Semantics GroundExecution Envelope TLS Resource
variable {tr : Trace FV PV E}

private theorem timestampTime {t u σ τ} (first : FiringAt T tr t R[20] σ) (second : FiringAt T tr u R[20] τ)
    (same : cls (σ ⟨"ts_res",.fresh⟩) = cls (τ ⟨"ts_res",.fresh⟩)) : t = u := by
  apply second.timeOfObservedConsumption (x := cls (σ ⟨"ts_res",.fresh⟩)) (by decide +kernel) _ _ (first.action R[20].actions[0] (List.getElem_mem ..))
  · rw [same]
    exact List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[20].premises) (n := 3) (by decide))
  · intro g inst act
    obtain ⟨ep,mem,ρ,rfl,eq⟩ := T.emitter_of_instance inst act
    change ep ∈ [(R[20],R[20].actions[0])] at mem
    obtain rfl := List.mem_singleton.mp mem
    have data := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) eq)
    have ts := subEq data [1,1] (x := ρ ⟨"ts_res",.fresh⟩) (y := σ ⟨"ts_res",.fresh⟩) rfl rfl
    rw [← ts]
    exact List.mem_map_of_mem (f := Fact.inst E ρ) (List.getElem_mem (l := R[20].premises) (n := 3) (by decide))

private theorem redirectOfFinish {t σ} (fire : FiringAt T tr t R[28] σ) :
    ∃ τ u, FiringAt T tr u R[27] τ ∧
      cls (τ ⟨"tls_session_id_C_SP",.fresh⟩) = cls (σ ⟨"tls_session_id_C_SP",.fresh⟩) ∧
      cls (τ ⟨"client_session_id",.fresh⟩) = cls (σ ⟨"client_session_id",.fresh⟩) := by
  obtain ⟨ep,mem,τ,u,_,before,eq⟩ := fire.origin R[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[27],R[27].conclusions[0])] at mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨τ,u,before,Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) eq),
    Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) eq)⟩

/-- A fresh server timestamp selects the TLS response. The corresponding browser redirect
consumes one TLS endpoint, and the final receive consumes one browser session state. -/
theorem time (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {t v σ w}
    (first : FiringAt T tr t R[28] σ) (second : FiringAt T tr v R[28] w)
    (honest : ¬ Comp (tr := tr) (cls (σ ⟨"SP",.pub⟩)))
    (serverEq : cls (σ ⟨"SP",.pub⟩) = cls (w ⟨"SP",.pub⟩))
    (stampEq : cls (σ ⟨"ts_res",.fresh⟩) = cls (w ⟨"ts_res",.fresh⟩)) : t = v := by
  rcases resourceResponse valid first with bad | ⟨a,i,_,af,_,atls,_,_,ats⟩
  · exact (honest bad).elim
  rcases resourceResponse valid second with bad | ⟨b,j,_,bf,_,btls,_,_,bts⟩
  · exact (honest (serverEq ▸ bad)).elim
  have serverTime := timestampTime af bf (ats.trans (stampEq.trans bts.symm))
  subst j
  have response := Theory.sameTimeAction valid "Https_Response" (by decide +kernel) rfl rfl
    (af.action R[20].actions[4] (List.getElem_mem ..)) (bf.action R[20].actions[4] (List.getElem_mem ..))
  have packets := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) response)
  have tls := subEq packets [0] (x := a ⟨"client_ID_TLS_C_SP",.fresh⟩) (y := b ⟨"client_ID_TLS_C_SP",.fresh⟩) rfl rfl
  obtain ⟨x,xt,xf,xtls,xsid⟩ := redirectOfFinish first
  obtain ⟨y,yt,yf,ytls,ysid⟩ := redirectOfFinish second
  have redirect := RedirectSession.unique valid xf yf (xtls.trans (atls.symm.trans (tls.trans (btls.trans ytls.symm))))
  subst yt
  have actions := Theory.sameTimeAction valid "Client_Artifact_Redirect" (by decide +kernel) rfl rfl
    (xf.action R[27].actions[0] (List.getElem_mem ..)) (yf.action R[27].actions[0] (List.getElem_mem ..))
  have sid : cls (x ⟨"client_session_id",.fresh⟩) = cls (y ⟨"client_session_id",.fresh⟩) :=
    Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) actions)
  apply IndexedBudget.uniqueTime (T := T) [("Client_State_1",2),("Client_State_2",3),("Client_State_3",3),("Client_State_4",3)]
    [("Client_Params",4)] (by decide +kernel) (by decide +kernel) valid (cls (σ ⟨"client_session_id",.fresh⟩))
    _ _ (first.action R[28].actions[1] (List.getElem_mem ..)) (second.action R[28].actions[1] (List.getElem_mem ..))
  · rfl
  · exact congrArg some (ysid.symm.trans (sid.symm.trans xsid))

end SAML_signed_norelaystate_weakid.ClientFinishUniqueness
