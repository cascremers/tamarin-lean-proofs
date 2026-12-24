import Distribution.examples.asiaccs20_POIDC.OIDC_CodeFlow_no_ClientSecret.ReplayModel
import Distribution.Shared.POIDC.CodeFlow.Invariant

namespace OIDC_CodeFlow_no_ClientSecret
open Tamarin.Semantics Login
set_option maxHeartbeats 4000000

/-- A token for this user on the RP's authenticated connection requires the same
browser to give consent at the IdP and deliver the authorization code to the RP. -/
theorem Intent_Consent_and_Correct_Browser_proof : Intent_Consent_and_Correct_Browser := by
  intro tr adm θ ht rp _ uid _ idp _ finish ⟨⟨seen,noIdp,noRp⟩,noRegister⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,f,rfl,matchEvent⟩ := Execution.fired_of_action (T := deep) valid
    (time := finish) (f := ⟨"RP_gets_IDToken",false,[Q rp,Q uid,Q idp]⟩) seen
  change ep ∈ [(R[31],R[31].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq : [Q (pub σ "RP"),Q (msg σ "userID"),Q (pub σ "IdP")] = [Q rp,Q uid,Q idp] :=
    congrArg Fact.args matchEvent
  simp only [List.cons.injEq] at eq
  have rpOK : ¬ ∃ t, event ex "Is_Compromised" [P σ "RP"] t := by
    simp only [event,List.map_cons,List.map_nil,rawP f,eq.1]
    exact noRp
  have idpOK : ¬ ∃ t, event ex "Is_Compromised" [P σ "IdP"] t := by
    simp only [event,List.map_cons,List.map_nil,rawP f,eq.2.2.1]
    exact noIdp
  let ctx : Context := ⟨ex,valid,adm,θ,ht,P σ "RP",P σ "IdP",uid,i,rpOK,idpOK,
    fun t ev => noRegister ⟨t,ev⟩⟩
  have back : Back ctx ctx.rp ctx.idp (F σ "client_ID_TLS_IdP") := finalPremise ctx f _ (.tail _ (.head _))
  have reply : Server ctx (tick i) ctx.idp (F σ "client_ID_TLS_IdP")
      (answer ctx.idp (v (msg σ "userID")) (P σ "client_id") (v (msg σ "id_token_sig"))) :=
    finalPremise ctx f _ (.head _)
  have userEq : v (msg σ "userID") = v ctx.uid := congrArg view eq.2.1
  rw [userEq] at reply
  obtain ⟨b,s,t,⟨u,⟨c,consent,lt,a,start,earlier⟩,⟨k,account⟩,br⟩,session,gotCode,finishAfter⟩ :=
    accepted reply back
  obtain ⟨m,linked⟩ := sessionEvent session
  obtain ⟨n,browser⟩ := browserEvent br
  refine ⟨raw u,built u,raw s,built s,raw b,built b,k,a,c,t,m,n,?_⟩
  simp only [event,ctx,List.map_cons,List.map_nil,rawP f,eq.1,eq.2.2.1]
    at consent start gotCode linked browser account
  exact ⟨consent,start,account,gotCode,browser,linked,lt,finishAfter,earlier⟩

end OIDC_CodeFlow_no_ClientSecret
