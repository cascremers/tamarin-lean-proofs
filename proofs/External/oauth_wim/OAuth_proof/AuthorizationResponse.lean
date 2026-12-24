import External.oauth_wim.OAuth_proof.RequestIdentity

namespace OAuth.AuthorizationResponse
open Tamarin.Semantics GroundExecution CausalPredecessor Redirect CredentialRegistration RequestIdentity

abbrev compromisedDomain (tr : Tr) (domain : C) :=
  ∃ t, tr.actionOccursAt (row "CompromiseDomain" [domain]) t

theorem compromise {tr : Tr} {r t σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm)
    (mem : p ∈ r.premises) (name : p.name = "CompromisedDomain") {d} (args : (p.inst E σ).args = [d]) :
    compromisedDomain tr d := by
  obtain ⟨ep,he,τ,u,_,before,facts⟩ := fire.origin p mem
  rw [name] at he
  change ep ∈ [(R[56],R[56].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq := (congrArg (fun f : GFact FV PV E => f.args) facts).trans args
  have event := before.action R[56].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "CompromiseDomain" ((R[56].conclusions[0]).inst E τ).args) u at event
  exact ⟨u,eq ▸ event⟩

private def views := [view "ProcessingDocument" [3,2,4,5],view "Browser_In" [3,2,4,10],
  view "Response" [3,2,4,10] true,view "Server_Out" [3,2,4,10],view "Send_Reply" [3,2,4,10]]
private def sources := [(R[54],R[54].conclusions[0]),(R[55],R[55].conclusions[0]),
  (R[59],R[59].conclusions[0]),(R[75],R[75].conclusions[0]),
  (R[77],R[77].conclusions[0]),(R[79],R[79].conclusions[0])]

noncomputable abbrev ResponseKey := StateProvenance.key (KeyExpr.classAlgebra FV PV E) views
def Allowed (status body : C) := (status = cls (lit "303") ∧ body = cls empty) ∨
    (status = cls (lit "200") ∧ ∃ tag : Nat, body = cls (.fresh tag))

/-- The nonce binds the response to the original HTTPS request. An honest
authorization server returns either an empty 303 response or a fresh token. -/
theorem classify {tr : Tr} (adm : T.IsAdmissibleTrace tr) {b : C} (domain nonce : V)
    (role : DomainRole tr (cls domain) (cls (lit "AuthServer")))
    (clean : ¬ compromisedDomain tr (cls domain))
    (request : Sent tr b (cls domain) (cls (lit "https")) (cls nonce))
    {r t σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    {status body} (fields : ResponseKey (p.inst E σ) = some [cls nonce,cls (lit "https"),status,body]) :
    Allowed status body := by
  obtain ⟨ep,he,τ,u,_,prior,matchKey⟩ := StateProvenance.origin views sources (by decide +kernel) fire p mem fields
  simp only [sources,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals change some [_,_,_,_] = some [cls nonce,cls (lit "https"),status,body] at matchKey
  all_goals simp only [Option.some.injEq,List.cons.injEq,and_true] at matchKey
  · exact False.elim ((by decide : "http" ≠ "https") (litInj matchKey.2.1))
  · have fromHTTP := RequestIdentity.sent prior R[55].premises[1] (List.getElem_mem ..)
      (b := cls (pub τ "Browser")) (d := cls (pub τ "Domain")) (s := cls (lit "http"))
      (n := cls (fr τ "nonce")) rfl
    have id : cls (fr τ "nonce") = cls nonce := matchKey.1
    rw [id] at fromHTTP
    exact False.elim ((by decide : "http" ≠ "https") (litInj (RequestIdentity.same adm nonce fromHTTP request).2.2))
  · have fromServer := RequestIdentity.sent prior R[59].premises[2] (List.getElem_mem ..)
      (b := cls (pub τ "Browser")) (d := cls (pub τ "Domain")) (s := cls (pub τ "Scheme"))
      (n := cls (fr τ "nonce")) rfl
    have id : cls (fr τ "nonce") = cls nonce := matchKey.1
    rw [id] at fromServer
    have bad := compromise prior R[59].premises[1] (List.getElem_mem ..) rfl rfl
    change compromisedDomain tr (cls (pub τ "Domain")) at bad
    rw [(RequestIdentity.same adm nonce fromServer request).2.1] at bad
    exact False.elim (clean bad)
  · have fromClient := RequestIdentity.sent prior R[75].premises[2] (List.getElem_mem ..)
      (b := cls (pub τ "Browser")) (d := cls (pub τ "ClientDomain")) (s := cls (lit "https"))
      (n := cls (fr τ "nonce")) rfl
    have id : cls (fr τ "nonce") = cls nonce := matchKey.1
    rw [id] at fromClient
    have client := domainRole prior R[75].premises[0] (List.getElem_mem ..) rfl rfl
    change DomainRole tr (cls (pub τ "ClientDomain")) (cls (lit "Client")) at client
    rw [(RequestIdentity.same adm nonce fromClient request).2.1] at client
    exact False.elim ((by decide : "Client" ≠ "AuthServer") (litInj (uniqueRole adm domain client role)))
  · exact .inl ⟨matchKey.2.2.1.symm,matchKey.2.2.2.symm⟩
  · obtain ⟨n,value⟩ := prior.sorted ⟨"token",.fresh⟩
    change fr τ "token" = .fresh n at value
    exact .inr ⟨matchKey.2.2.1.symm,n,matchKey.2.2.2.symm.trans (congrArg cls value)⟩

end OAuth.AuthorizationResponse
