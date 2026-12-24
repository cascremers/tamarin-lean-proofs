import External.saml_sso.Shared.TLS
import TamarinDyLean.ProtocolProofs.LinearStages

namespace SAML_signed_norelaystate_weakid.RedirectSession
open Tamarin.Semantics GroundExecution Envelope TLS

private abbrev session (σ : GSubst FV PV) := cls (σ ⟨"tls_session_id_C_SP",.fresh⟩)

private theorem oneClientUse {ex : Execution FV PV E} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (id : Q) :
    LinearStages.Single (T := T) ex "New_Client_TLS_Session" (fun xs => xs[2]? = some id) := by
  apply LinearStages.transfer valid (LinearStages.fresh valid (by decide +kernel) id)
  intro ep member i σ _ same
  change ep ∈ [(R[12],R[12].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have tls := Option.some.inj same
  exact ⟨by decide +kernel,R[12].premises[0],List.getElem_mem ..,rfl,rfl,congrArg (fun x => [x]) tls⟩

private theorem requestIn {ex : Execution FV PV E} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {t packet id} (event : ex.trace.actionOccursAt (row "Https_Request" [cls packet]) t)
    (position : sub [1] (signingAlgebra.eval packet) = some (signingAlgebra.eval id)) :
    ∃ i r σ, ∃ p : Fact TheoryTerm, Execution.Fired T ex i r σ ∧ t = ((i+1 : Nat) : Rat) ∧
      p ∈ r.premises ∧ p.persistent = false ∧ p.name = "New_Client_TLS_Session" ∧
      (p.inst E σ).args[2]? = some (cls id) := by
  obtain ⟨ep,mem,τ,i,actual,time,same⟩ := Execution.fired_of_action valid event
  change ep ∈ [(R[19],R[19].actions[2]),(R[24],R[24].actions[2]),(R[25],R[25].actions[0]),(R[26],R[26].actions[0]),(R[27],R[27].actions[1])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  all_goals have data := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) same)
  · exact ⟨i,_,τ,R[19].premises[6],actual,time,List.getElem_mem ..,rfl,rfl,
      congrArg some (subEq data [1] (x := τ ⟨"client_ID_TLS_SP_IdP",.fresh⟩) rfl position)⟩
  · exact ⟨i,_,τ,R[24].premises[3],actual,time,List.getElem_mem ..,rfl,rfl,
      congrArg some (subEq data [1] (x := τ ⟨"tls_session_id_C_SP",.fresh⟩) rfl position)⟩
  · exact ⟨i,_,τ,R[25].premises[3],actual,time,List.getElem_mem ..,rfl,rfl,
      congrArg some (subEq data [1] (x := τ ⟨"tls_session_id_C_IdP",.fresh⟩) rfl position)⟩
  · exact ⟨i,_,τ,R[26].premises[4],actual,time,List.getElem_mem ..,rfl,rfl,
      congrArg some (subEq data [1] (x := τ ⟨"tls_session_id_C_IdP_1",.fresh⟩) rfl position)⟩
  · exact ⟨i,_,τ,R[27].premises[2],actual,time,List.getElem_mem ..,rfl,rfl,
      congrArg some (subEq data [1] (x := τ ⟨"tls_session_id_C_SP",.fresh⟩) rfl position)⟩

/-- All five rules that emit a traced HTTPS request must spend the unique
client endpoint for the TLS identifier in that request. -/
theorem requestsOnSameSession {tr : Trace FV PV E} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {u v a b x y} (first : tr.actionOccursAt (row "Https_Request" [cls a]) u)
    (second : tr.actionOccursAt (row "Https_Request" [cls b]) v)
    (left : sub [1] (signingAlgebra.eval a) = some (signingAlgebra.eval x))
    (right : sub [1] (signingAlgebra.eval b) = some (signingAlgebra.eval y))
    (same : cls x = cls y) : u = v := by
  obtain ⟨ex,valid,rfl⟩ := valid
  obtain ⟨i,_,_,p,f,rfl,hp,lp,np,a⟩ := requestIn valid first left
  obtain ⟨j,_,_,q,g,rfl,hq,lq,nq,b⟩ := requestIn valid second right
  have eq := LinearStages.unique (oneClientUse valid (cls x)) f g hp hq lp lq np nq a (b.trans (congrArg some same.symm))
  rw [eq]

theorem sameRequest {tr : Trace FV PV E} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {u v a b x y} (first : tr.actionOccursAt (row "Https_Request" [cls a]) u)
    (second : tr.actionOccursAt (row "Https_Request" [cls b]) v)
    (left : sub [1] (signingAlgebra.eval a) = some (signingAlgebra.eval x))
    (right : sub [1] (signingAlgebra.eval b) = some (signingAlgebra.eval y))
    (same : cls x = cls y) : cls a = cls b := by
  have time := requestsOnSameSession valid first second left right same
  subst v
  have eq := Theory.sameTimeAction valid "Https_Request" (by decide +kernel) rfl rfl first second
  exact Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)

theorem unique {tr : Trace FV PV E} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {u v σ τ} (first : FiringAt T tr u R[27] σ) (second : FiringAt T tr v R[27] τ)
    (same : session σ = session τ) : u = v :=
  requestsOnSameSession valid (a := R[27].actions[1].args[0].inst σ) (b := R[27].actions[1].args[0].inst τ)
    (first.action R[27].actions[1] (List.getElem_mem ..)) (second.action R[27].actions[1] (List.getElem_mem ..))
    rfl rfl same

end SAML_signed_norelaystate_weakid.RedirectSession
