import Distribution.examples.thesis_SvenHammann_POIDC.Pairwise_POIDC_H.ReplayModel
import Distribution.examples.thesis_SvenHammann_POIDC.Pairwise_POIDC_H.PairwiseLoginInvariant

namespace Pairwise_POIDC_H.Login
open Tamarin.Semantics
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem conclusion (ctx : Context) {σ : GS} (f : Fired ctx.ex ctx.finish R[24] σ)
    (rp : P σ "RP" = ctx.rp) (idp : P σ "IdP" = ctx.idp) (cid : V) (subject : v (msg σ "pairwise_sub") = pseudonym ctx.uid cid) :
    ∃ b, Session ctx b ctx.rp (F σ "browser_ID_TLS") ∧ Done ctx b := by
  let aud := mask (P σ "client_id") (F σ "nonce") (v (msg σ "rnd"))
  let sub := V.digest (.pair (v (msg σ "pairwise_sub")) (v (msg σ "rnd_2")))
  let body := token (P σ "IdP") sub (tail aud)
  have channel : Client ctx (F σ "browser_ID_TLS") (P σ "RP")
      (response body (v (msg σ "id_token_sig")) (.pair (v (msg σ "rnd")) (.pair (v (msg σ "rnd_2")) (v (msg σ "pairwise_sub"))))) := finalPremise ctx f _ (.head _)
  have reg : Registration ctx (P σ "RP") (P σ "IdP") (P σ "client_id") (P σ "redirect_uri_RP") :=
    finalPremise ctx f _ (.tail _ (.head _))
  have key := (finalPremise ctx f _ (.tail _ (.tail _ (.head _)))).1
  have verify := (f.firingAt ctx.valid).action R[24].actions[3] (.tail _ (.tail _ (.tail _ (.head _))))
  obtain ⟨r,k,eq,origin⟩ := verified
    (deep.built_term (by intro h; contradiction) f.sorted R[24].actions[3].args[0] (by decide +kernel))
    (deep.built_term (by intro h; contradiction) f.sorted R[24].actions[3].args[3] (by decide +kernel))
    (deep.built_term (by intro h; contradiction) f.sorted R[24].actions[3].args[4] (by decide +kernel))
    key verify (a := lit "private_id_token") (by rfl)
  change v (msg σ "id_token_sig") = .signed body r k at eq
  have target : TargetToken ctx body := ⟨tail aud,aud,sub,by dsimp [body]; rw [idp],⟨cid,_,by dsimp [sub]; rw [subject]⟩,
    rfl,_,_,_,rfl,_,rp ▸ idp ▸ reg⟩
  rw [rp] at channel
  apply finalDelivery channel
  rw [eq]
  intro ok
  exact (ok.2.2 (idp ▸ origin)).2 target

end Pairwise_POIDC_H.Login

namespace Pairwise_POIDC_H
open Tamarin.Semantics Login

theorem User_Authentication_proof : User_Authentication := by
  intro tr adm θ ht rp _ uid _ cid _ idp _ finish ⟨⟨seen,noIdp,noRp⟩,noRegister⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,f,rfl,matchEvent⟩ := Execution.fired_of_action (T := deep) valid
    (time := finish) (f := ⟨"RP_gets_IDToken",false,[Q rp,Q (.app "h" [.app "pair" [uid,cid]]),Q idp]⟩) seen
  change ep ∈ [(R[24],R[24].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq : [Q (pub σ "RP"),Q (msg σ "pairwise_sub"),Q (pub σ "IdP")] = [Q rp,Q (.app "h" [.app "pair" [uid,cid]]),Q idp] :=
    congrArg Fact.args matchEvent
  simp only [List.cons.injEq] at eq
  have rpOK : ¬ ∃ t, event ex "Is_Compromised" [P σ "RP"] t := by
    simp only [event,List.map_cons,List.map_nil,rawP f,eq.1]
    exact noRp
  have idpOK : ¬ ∃ t, event ex "Is_Compromised" [P σ "IdP"] t := by
    simp only [event,List.map_cons,List.map_nil,rawP f,eq.2.2.1]
    exact noIdp
  let ctx : Context := ⟨ex,valid,adm,θ,ht,P σ "RP",P σ "IdP",uid,i,rpOK,idpOK,noRegister⟩
  have subject : v (msg σ "pairwise_sub") = pseudonym ctx.uid (v cid) := congrArg view eq.2.1
  obtain ⟨b,ses,u,⟨c,consent,lt,a,start,earlier⟩,⟨k,account⟩,⟨n,br⟩⟩ := conclusion ctx f rfl rfl (v cid) subject
  obtain ⟨m,session⟩ := sessionEvent ses
  refine ⟨raw u,built u,raw (F σ "browser_ID_TLS"),built _,raw b,built b,k,a,c,m,n,?_⟩
  simp only [event,ctx,List.map_cons,List.map_nil,rawP f,eq.1,eq.2.2.1,Context.uid,messageClass]
    at consent start account br session
  refine ⟨consent,start,account,?_,br,session,lt,earlier⟩
  change ex.trace.actionOccursAt ⟨"RPgetsIDToken_FromBrowser",false,
    [Q rp,Q (raw (F σ "browser_ID_TLS")),Q idp]⟩ (tick i)
  rw [← eq.1,← eq.2.2.1,rawF f]
  exact (f.firingAt valid).action R[24].actions[2] (.tail _ (.tail _ (.head _)))


end Pairwise_POIDC_H
