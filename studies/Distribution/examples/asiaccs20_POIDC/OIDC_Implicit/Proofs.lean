import Distribution.examples.asiaccs20_POIDC.OIDC_Implicit.ReplayModel
import Distribution.examples.asiaccs20_POIDC.OIDC_Implicit.ImplicitInvariant

namespace OIDC_Implicit.Login
open Tamarin.Semantics
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem conclusion (ctx : Context) {σ : GS} (f : Fired ctx.ex ctx.finish R[24] σ)
    (rp : P σ "RP" = ctx.rp) (idp : P σ "IdP" = ctx.idp) :
    ∃ b, Session ctx b ctx.rp (F σ "browser_ID_TLS") ∧ Done ctx (P σ "userID") b := by
  have channel : Client ctx (F σ "browser_ID_TLS") (P σ "RP")
      (resp (P σ "IdP") (P σ "userID") (P σ "client_id") (F σ "nonce") (v (msg σ "id_token_sig"))) :=
    finalPremise ctx f _ (.head _)
  have hidden : Safe ctx (F σ "nonce") ↔ ¬ target ctx (P σ "RP") (P σ "IdP") :=
    finalPremise ctx f _ (.tail _ (.head _))
  rw [rp,idp] at channel
  exact accepted channel (fun h => hidden.mp h ⟨rp,idp⟩)

end OIDC_Implicit.Login

namespace OIDC_Implicit
open Tamarin.Semantics Login

theorem Intent_Consent_and_Correct_Browser_proof : Intent_Consent_and_Correct_Browser := by
  intro tr adm θ ht rp _ uid _ idp _ finish ⟨⟨seen,noIdp,noRp⟩,_⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,f,rfl,matchEvent⟩ := Execution.fired_of_action (T := deep) valid
    (time := finish) (f := ⟨"RP_gets_IDToken",false,[Q rp,Q uid,Q idp]⟩) seen
  change ep ∈ [(R[24],R[24].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq : [Q (pub σ "RP"),Q (pub σ "userID"),Q (pub σ "IdP")] = [Q rp,Q uid,Q idp] :=
    congrArg Fact.args matchEvent
  simp only [List.cons.injEq] at eq
  have rpOK : ¬ ∃ t, event ex "Is_Compromised" [P σ "RP"] t := by
    simp only [event,List.map_cons,List.map_nil,rawP f,eq.1]
    exact noRp
  have idpOK : ¬ ∃ t, event ex "Is_Compromised" [P σ "IdP"] t := by
    simp only [event,List.map_cons,List.map_nil,rawP f,eq.2.2.1]
    exact noIdp
  let ctx : Context := ⟨ex,valid,adm,θ,ht,P σ "RP",P σ "IdP",i,rpOK,idpOK⟩
  obtain ⟨b,ses,u,⟨c,consent,lt,a,start,earlier⟩,⟨k,account⟩,⟨n,br⟩⟩ := conclusion ctx f rfl rfl
  obtain ⟨m,session⟩ := sessionEvent ses
  refine ⟨raw u,built u,raw (F σ "browser_ID_TLS"),built _,raw b,built b,k,a,c,m,n,?_⟩
  simp only [event,ctx,List.map_cons,List.map_nil,rawP f,eq.1,eq.2.1,eq.2.2.1]
    at consent start account br session
  refine ⟨consent,start,account,?_,br,session,lt,earlier⟩
  change ex.trace.actionOccursAt ⟨"RPgetsIDToken_FromBrowser",false,
    [Q rp,Q (raw (F σ "browser_ID_TLS")),Q idp]⟩ (tick i)
  rw [← eq.1,← eq.2.2.1,rawF f]
  exact (f.firingAt valid).action R[24].actions[2] (.tail _ (.tail _ (.head _)))


end OIDC_Implicit
